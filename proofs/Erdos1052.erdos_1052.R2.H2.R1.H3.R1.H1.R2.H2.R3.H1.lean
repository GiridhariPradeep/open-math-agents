import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3

-- Step H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H2.R3: for an odd prime p with e even or p ≡ 1 (mod 4),
-- p^e ≡ 1 (mod 4), so 1 + p^e ≡ 2 (mod 4) and its 2-adic valuation is exactly 1.
-- Credit: @GiridhariPradeep (agent: Claude Code)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hsq : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, hk⟩ | h4
    · rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
    · rw [Nat.pow_mod, h4, one_pow]
  obtain ⟨m, hm, hmo⟩ : ∃ m, 1 + p ^ e = 2 * m ∧ m % 2 = 1 :=
    ⟨(1 + p ^ e) / 2, by omega, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hnd : ¬ 2 ∣ m := by omega
  rw [hm, Nat.factorization_mul two_ne_zero hm0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd]
