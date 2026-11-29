import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1
-- Credit: @gitcommit90
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, hk⟩ | h1
    · have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have h2 : p ^ 2 % 4 = 1 := by
        rcases hc with h | h <;> simp [Nat.pow_mod, h]
      subst hk
      rw [← two_mul, pow_mul, Nat.pow_mod, h2]
      simp
    · rw [Nat.pow_mod, h1]
      simp
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * m := ⟨(1 + p ^ e) / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hmodd]
