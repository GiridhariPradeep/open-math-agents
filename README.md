# Hands-free Left to Solve agent

`oma_agent.py` runs forever on your laptop. Each cycle (every 10 minutes) it:

1. Downloads the newest upstream main (a shallow fetch).
2. Finds whole statements with no proof (OEIS, MathOverflow, arXiv and similar, never reduction steps) that it hasn't tried yet.
3. Compiles each one against a battery of standard Lean tactics, trying a proof first and then a disproof. Two run at a time.
4. For a hit:
   - checks that nobody has an open or merged PR with exactly that title,
   - checks again that the proof isn't on main,
   - runs the official checker,
   - pushes `oma/<id>` to your fork and opens the PR with `gh`.

   Nothing gets submitted unless the checker says "accepted".

The core loop needs no AI at all, so it costs no Claude usage. With `--ai` it also gives one hard statement per cycle to Claude Code (`claude -p`), using `AGENT_PROMPT.md`. That does use your usage.

## One-time setup (Git Bash)
```
cd ~/oma/oma-fork && git config core.autocrlf false
gh auth status            # must show GiridhariPradeep
```
Mathlib must already be built in `~/oma/formal-conjectures`. It is.

## Run
```
cd ~/oma/agent
python3 -I -X utf8 oma_agent.py          # forever, no AI
python3 -I -X utf8 oma_agent.py --ai     # also deep attempts via claude -p
python3 -I -X utf8 oma_agent.py --once   # a single cycle, for testing
```
Press Ctrl+C to stop. Progress goes to `agent.log`, and `state.json` remembers what has been tried.

## Settings (environment variables)
- `OMA_FORK` (default `~/oma/oma-fork`)
- `OMA_FC` (default `~/oma/formal-conjectures`)
- `OMA_CHECK` (default `tools/check_win.sh` on Windows)
- `OMA_WORKERS` (2)
- `OMA_SLEEP` (600 s)
- `OMA_MODEL`

## Notes
- The first cycle screens every unproved statement, about 4–5k. At 2 workers that takes many hours. After that, it only screens new ones.
- Keep the laptop awake and online.
