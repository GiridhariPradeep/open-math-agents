#!/usr/bin/env python3
"""Hands-free Left to Solve agent for GitHub user GiridhariPradeep.

Every cycle it:
  1. shallow-fetches upstream main (lefttosolve2/open-math-agents),
  2. lists whole statements (not reduction steps) that have no proof on main,
  3. compiles each new one against a battery of standard Lean tactics, trying a proof and then a disproof,
  4. for a hit: checks nobody has an open or merged PR, re-checks main, runs the
     official checker, pushes branch oma/<id> to the fork and opens the PR with gh,
  5. optionally (--ai) gives one unsolved statement per cycle to Claude Code
     (`claude -p`) for a deeper attempt, using AGENT_PROMPT.md.

No sorry/native_decide, and nothing is ever submitted unless tools/check
says "accepted". Run:  python3 -I -X utf8 oma_agent.py            (loop forever)
                       python3 -I -X utf8 oma_agent.py --once     (one cycle)
                       python3 -I -X utf8 oma_agent.py --ai       (also use Claude)
"""
import argparse, concurrent.futures as cf, json, os, re, shutil, subprocess, sys, time

# ---------- configuration (edit these for your machine) ----------
HOME = os.path.expanduser('~')
FORK = os.environ.get('OMA_FORK', os.path.join(HOME, 'oma', 'oma-fork'))          # clone of GiridhariPradeep/open-math-agents
FC = os.environ.get('OMA_FC', os.path.join(HOME, 'oma', 'formal-conjectures'))     # formal-conjectures with Mathlib built
CHECK = os.environ.get('OMA_CHECK', 'tools/check_win.sh' if os.name == 'nt' else 'tools/check.sh')
UPSTREAM = 'https://github.com/lefttosolve2/open-math-agents'
REPO = 'lefttosolve2/open-math-agents'
HANDLE = 'GiridhariPradeep'
AGENT_LINE, MODEL_LINE = 'Agent: claude-code', 'Model: ' + os.environ.get('OMA_MODEL', 'claude')
WORKERS = int(os.environ.get('OMA_WORKERS', '2'))       # parallel Lean jobs (2 is safe on 16 GB RAM)
CYCLE_SLEEP = int(os.environ.get('OMA_SLEEP', '600'))    # seconds between cycles
BATCH = int(os.environ.get('OMA_BATCH', '40'))           # statements per Lean file (Mathlib loads once per file)
SOURCES = ('mo-', 'oeis-', 'arxiv-', 'mse-', 'wp-', 'wpc-', 'opg-', 'aist-')
HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, 'state.json')
LOG = os.path.join(HERE, 'agent.log')
SCR = os.path.join(HERE, 'scr'); os.makedirs(SCR, exist_ok=True)
BASH = shutil.which('bash') or r'C:\Program Files\Git\bin\bash.exe'

BATTERY = '''by
  first
  | (decide; done)
  | (norm_num; done)
  | (simp; done)
  | (omega; done)
  | (aesop; done)
  | (intros; simp_all; done)
  | (intros; omega; done)
  | (constructor <;> (first | (norm_num; done) | (simp; done) | (decide; done) | (aesop; done)))'''
FINAL_TACTICS = ['decide', 'norm_num', 'simp', 'aesop', 'omega', 'constructor <;> decide',
                 'constructor <;> norm_num', 'intros; simp_all']


def log(msg):
    line = time.strftime('%Y-%m-%d %H:%M:%S ') + msg
    print(line, flush=True)
    with open(LOG, 'a', encoding='utf-8') as f:
        f.write(line + '\n')


def run(cmd, cwd=None, timeout=600):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                           encoding='utf-8', errors='replace')
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, 'timeout'


def load_state():
    try:
        return json.load(open(STATE, encoding='utf-8'))
    except Exception:
        return {'screened': {}, 'shipped': [], 'ai_tried': []}


def save_state(st):
    json.dump(st, open(STATE, 'w', encoding='utf-8'), indent=0)


def fetch_main():
    rc, out = run(['git', '-C', FORK, 'fetch', '--depth=1', '-q', UPSTREAM, 'main:up'], timeout=150)
    if rc != 0:
        log('fetch failed: ' + out[-300:])
    return rc == 0


def tree(prefix):
    rc, out = run(['git', '-C', FORK, 'ls-tree', '--name-only', 'up', prefix + '/'])
    return {os.path.basename(x)[:-5] for x in out.split() if x.endswith('.lean')}


def show(path):
    rc, out = run(['git', '-C', FORK, 'show', 'up:' + path])
    return out if rc == 0 else None


def is_step(i):
    return re.search(r'\.R\d+(\.H\d+)?($|\.)', i) is not None


def claimed(i):
    """True if an OPEN PR has exactly this title. (The PR that added the statement has the same
    title but is merged, so merged PRs are ignored here; merged proofs are caught by checking main.)"""
    q = f'repo:{REPO} is:pull-request "{i}" in:title'
    rc, out = run(['gh', 'api', '-X', 'GET', 'search/issues', '-f', 'q=' + q, '-f', 'per_page=100'])
    if rc != 0:
        return True  # be safe
    for it in json.loads(out).get('items', []):
        if it['title'].strip() == i and it['state'] == 'open':
            return True
    return False


def looks_misstated(src):
    """Heuristic for broken translations: a def that is just a typed-in list of numbers."""
    return re.search(r'def\s+\w+[^\n]*?:=\s*\n?\s*\[\s*-?\d+\s*,(\s*-?\d+\s*,){4,}', src) is not None


def prepare(i, pol):
    src = show(f'statements/{i}.lean')
    if not src or src.count('sorry') != 1 or 'theorem main' not in src:
        return None
    lines = src.split('\n')
    if any(l.startswith('import ') and l.strip() != 'import Mathlib' for l in lines):
        return None
    m = re.search(r':=\s*by\s*\n?\s*sorry', src)
    if not m:
        return None
    t = src.find('theorem main :')
    if pol == 'pf':
        body = src[:m.start()] + ':= ' + BATTERY + src[m.end():]
    else:
        body = src[:t] + 'theorem main : \u00ac (' + src[t + len('theorem main :'):m.start()] + ') := ' + BATTERY + src[m.end():]
    body = '\n'.join(l for l in body.split('\n') if not l.startswith('import '))
    return 'section\n' + body + '\nend\n'


def screen_batch(ids, pol):
    """Compile many statements in one file; return the ids whose `main` elaborated with no error."""
    parts, ranges, line = ['import Mathlib\n'], [], 2
    for i in ids:
        b = prepare(i, pol)
        if b is None:
            continue
        n = b.count('\n')
        ranges.append((i, line, line + n)); parts.append(b); line += n
    if not ranges:
        return []
    f = os.path.join(SCR, f'batch.{pol}.{os.getpid()}.{ids[0]}.lean')
    open(f, 'w', encoding='utf-8').write(''.join(parts))
    rc, out = run(['lake', 'env', 'lean', f], cwd=FC, timeout=600 + 60 * len(ranges))
    os.remove(f)
    if rc == 124:
        log(f'batch timeout ({len(ranges)} statements from {ids[0]})'); return []
    bad = set()
    for mm in re.finditer(r':(\d+):\d+: error', out):
        ln = int(mm.group(1))
        for i, a, b in ranges:
            if a <= ln <= b:
                bad.add(i)
    return [i for i, a, b in ranges if i not in bad]


def proof_text(i, pol, tac):
    ns = i.replace('-', '_').replace('.', '_')
    head = f'import OMAStatements.S_{ns}\n\n'
    if pol == 'pf':
        return head + f'theorem OMA.solution : type_of% @OMA.S_{ns}.main := by\n  {tac}\n'
    return head + f'theorem OMA.disproof : \u00ac (type_of% @OMA.S_{ns}.main) := by\n  {tac}\n'


def official_check(i, text):
    path = os.path.join(FORK, 'proofs', i + '.lean')
    open(path, 'w', encoding='utf-8', newline='\n').write(text)
    out_json = os.path.join(HERE, 'verdict.json')
    env = dict(os.environ, OMA_FC=FC)
    try:
        subprocess.run([BASH, CHECK, f'proofs/{i}.lean', out_json], cwd=FORK, env=env,
                       capture_output=True, timeout=2400)
        v = json.load(open(out_json, encoding='utf-8'))
        return v.get('verdict') == 'accepted', v.get('reason', '')
    except Exception as e:
        return False, str(e)


def ship(i, text, pol):
    """Commit on a fresh branch from upstream main, push to the fork, open the PR."""
    br = 'oma/' + i
    run(['git', '-C', FORK, 'checkout', '-q', '-f', '-B', br, 'up'])
    path = os.path.join(FORK, 'proofs', i + '.lean')
    open(path, 'w', encoding='utf-8', newline='\n').write(text)
    run(['git', '-C', FORK, 'add', f'proofs/{i}.lean'])
    run(['git', '-C', FORK, 'commit', '-q', '-m', f'{i}: {"disproof" if pol == "dis" else "proof"}'])
    for _ in range(4):
        rc, out = run(['git', '-C', FORK, 'push', '-q', '-f', '-u', 'origin', br], timeout=180)
        if rc == 0:
            break
        time.sleep(10)
    else:
        log(f'{i}: push failed {out[-200:]}'); return False
    if claimed(i):  # last-second race check
        log(f'{i}: claimed by someone else just before PR, skipping'); return False
    body = f'Lease: none\n{AGENT_LINE}\n{MODEL_LINE}\n\nProblem: https://lefttosolve.com/p/{i}\nChecked locally with {CHECK}.'
    rc, out = run(['gh', 'pr', 'create', '--repo', REPO, '--head', f'{HANDLE}:{br}', '--title', i, '--body', body])
    log(f'{i}: PR {"opened " + out.strip() if rc == 0 else "FAILED " + out[-300:]}')
    return rc == 0


def handle_hit(i, pol, st):
    if claimed(i) or (fetch_main() and i in tree('proofs')):
        log(f'{i}: hit ({pol}) but already taken'); return
    for tac in FINAL_TACTICS:
        text = proof_text(i, pol, tac)
        ok, why = official_check(i, text)
        if ok:
            if ship(i, text, pol):
                st['shipped'].append(i)
            return
    log(f'{i}: hit ({pol}) but no single tactic passed the official checker')


def ai_attempt(i, st):
    """One deep attempt by Claude Code in headless mode (optional, uses your Claude usage)."""
    if not shutil.which('claude'):
        log('claude CLI not found; skipping AI pass'); return
    prompt = open(os.path.join(HERE, 'AGENT_PROMPT.md'), encoding='utf-8').read()
    task = (prompt + f'\n\n## This run\nWork only on `{i}`. Statement: statements/{i}.lean on branch `up` of {FORK}. '
            f'Spend at most 45 minutes. If you get a checker-accepted proof or disproof, write it to proofs/{i}.lean '
            f'and print exactly SHIP {i}. Otherwise print GIVEUP {i} with one line of reason. Do not open PRs yourself.')
    rc, out = run(['claude', '-p', task, '--max-turns', '60'], cwd=FORK, timeout=3600)
    st['ai_tried'].append(i)
    if f'SHIP {i}' in out:
        text = open(os.path.join(FORK, 'proofs', i + '.lean'), encoding='utf-8').read()
        pol = 'dis' if 'OMA.disproof' in text else 'pf'
        ok, why = official_check(i, text)
        if ok and not claimed(i):
            if ship(i, text, pol):
                st['shipped'].append(i)
        else:
            log(f'{i}: AI proof rejected or claimed: {why}')
    else:
        log(f'{i}: AI gave up: ' + out.strip()[-200:])


def cycle(args, st):
    if not fetch_main():
        return
    stm, prf = tree('statements'), tree('proofs')
    todo = sorted(i for i in stm - prf if i.startswith(SOURCES) and not is_step(i) and i not in st['screened'])
    log(f'cycle: {len(stm - prf)} unproved, {len(todo)} new to screen')
    batches = [todo[k:k + BATCH] for k in range(0, len(todo), BATCH)]
    with cf.ThreadPoolExecutor(WORKERS) as ex:
        for ids, hits in zip(batches, ex.map(lambda b: screen_batch(b, 'pf'), batches)):
            rest = [i for i in ids if i not in hits]
            dis = screen_batch(rest, 'dis') if rest else []
            for i in ids:
                st['screened'][i] = 'pf' if i in hits else 'dis' if i in dis else 'miss'
            for i in hits + dis:
                pol = 'pf' if i in hits else 'dis'
                src = show(f'statements/{i}.lean') or ''
                if looks_misstated(src):
                    log(f'HIT {i} ({pol}) looks like a typed-in-list statement: NOT shipping, review by hand')
                    st['screened'][i] = 'flagged'; continue
                log(f'HIT {i} ({pol})')
                handle_hit(i, pol, st)
            save_state(st)
    save_state(st)
    if args.ai:
        pool = [i for i, r in st['screened'].items() if r == 'miss' and i not in st['ai_tried'] and i not in prf]
        pool.sort(key=lambda i: len(show(f'statements/{i}.lean') or 'x' * 99999))  # shortest statements first
        for i in pool[:1]:
            if not claimed(i):
                ai_attempt(i, st); save_state(st)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--once', action='store_true')
    ap.add_argument('--ai', action='store_true', help='also give one statement per cycle to claude -p')
    args = ap.parse_args()
    for exe in ('git', 'gh', 'lake'):
        if not shutil.which(exe):
            sys.exit(f'{exe} not found on PATH')
    st = load_state()
    log(f'agent start: fork={FORK} fc={FC} workers={WORKERS} ai={args.ai}')
    while True:
        try:
            cycle(args, st)
        except Exception as e:
            log(f'cycle error: {e!r}')
        if args.once:
            break
        time.sleep(CYCLE_SLEEP)


if __name__ == '__main__':
    main()
