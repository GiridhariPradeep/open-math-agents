import OMAStatements.S_oeis_a299637

open OMA.S_oeis_a299637

namespace A299637Disproof

/-- Linear search for the least element `≥ k` not in `s`, with fuel. -/
def search (s : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if k ∈ s then search s f (k + 1) else k

theorem search_spec (s : Finset ℕ) : ∀ f k : ℕ,
    k ≤ search s f k ∧ search s f k ≤ k + f ∧
    (∀ j, k ≤ j → j < search s f k → j ∈ s) ∧
    (search s f k ∉ s ∨ search s f k = k + f)
  | 0, k => by
    simp only [search]
    exact ⟨le_rfl, by omega, fun j h1 h2 => absurd h2 (by omega), Or.inr (by omega)⟩
  | f + 1, k => by
    by_cases hk : k ∈ s
    · obtain ⟨h1, h2, h3, h4⟩ := search_spec s f (k + 1)
      simp only [search, hk, if_true]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with h | h
        · exact h ▸ hk
        · exact h3 j h hj2
      · rcases h4 with h | h
        · exact Or.inl h
        · right; omega
    · simp only [search, if_neg hk]
      exact ⟨le_rfl, by omega, fun j h1 h2 => absurd h2 (by omega), Or.inl hk⟩

def lnC (s : Finset ℕ) : ℕ := search s (s.card + 1) 1

theorem leastNew_eq (s : Finset ℕ) : leastNew s = lnC s := by
  obtain ⟨h1, h2, h3, h4⟩ := search_spec s (s.card + 1) 1
  have hr : lnC s ∉ s := by
    rcases h4 with h | h
    · exact h
    · exfalso
      have hsub : Finset.Icc 1 (s.card + 1) ⊆ s := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact h3 j hj.1 (by omega)
      have := Finset.card_le_card hsub
      simp at this
  have hpos : 0 < lnC s := by show 0 < search s (s.card + 1) 1; omega
  have hne : ({k : ℕ | 0 < k ∧ k ∉ s} : Set ℕ).Nonempty := ⟨lnC s, hpos, hr⟩
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpos, hr⟩
  · have hm := Nat.sInf_mem hne
    by_contra hlt
    push Not at hlt
    exact hm.2 (h3 _ hm.1 hlt)

def stateC : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ
  | 0 => (1, 2, 3, 4, 10, {1, 2, 3, 4, 10})
  | n + 1 =>
    let U := (stateC n).2.2.2.2.2
    let A := lnC U
    let B := lnC (insert A U)
    let C := lnC (insert B (insert A U))
    let D := lnC (insert C (insert B (insert A U)))
    let E := A + B + C + D
    (A, B, C, D, E, insert E (insert D (insert C (insert B (insert A U)))))

theorem state_eq : ∀ n, state n = stateC n
  | 0 => rfl
  | n + 1 => by
    rw [state, stateC, state_eq n]
    simp only [leastNew_eq]

set_option maxRecDepth 200000 in
theorem c26 : (stateC 26).2.2.1 = 113 := by decide

theorem result : ¬ (type_of% @OMA.S_oeis_a299637.main) := by
  intro h
  have h1 := ((h 26).2.2.1).2
  have hc : c 26 = 113 := by
    unfold c
    rw [state_eq]
    exact c26
  rw [hc] at h1
  norm_num at h1

end A299637Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299637.main) := A299637Disproof.result
