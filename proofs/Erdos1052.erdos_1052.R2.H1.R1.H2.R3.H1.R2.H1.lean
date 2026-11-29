import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R2
-- Credit: @kanjali17
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- `p ^ e mod 3` is determined by `p mod 3` and the parity of `e`. -/
theorem OMA.pow_mod_three (p e : ℕ) :
    (p % 3 = 1 → p ^ e % 3 = 1) ∧
    (p % 3 = 2 → Even e → p ^ e % 3 = 1) ∧
    (p % 3 = 2 → Odd e → p ^ e % 3 = 2) := by
  refine ⟨fun h => ?_, fun h ⟨k, hk⟩ => ?_, fun h ⟨k, hk⟩ => ?_⟩
  · rw [Nat.pow_mod, h]; simp
  · subst hk
    rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p, h]
    norm_num
  · subst hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p, h]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2.H1 := by
  intro p e
  obtain ⟨h1, h2e, h2o⟩ := OMA.pow_mod_three p e
  refine ⟨fun ⟨hp, he⟩ => ?_, fun h => ?_⟩
  · have := h2o hp he
    omega
  · have : p ^ e % 3 = 1 := by
      rcases h with hp | ⟨hp, he⟩
      · exact h1 hp
      · exact h2e hp he
    omega
