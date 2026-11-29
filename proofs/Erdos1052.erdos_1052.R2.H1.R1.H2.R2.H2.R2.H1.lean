import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2
-- Credit: @huddster2000
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H1 := by
  intro p e
  have h2 : ∀ k : ℕ, (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod, ih] <;> norm_num
  have h4 : ∀ k : ℕ, (2 : ℕ) ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih] <;> norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨h, k, rfl⟩
    have hx : p ^ (2 * k + 1) % 3 = 2 := by rw [Nat.pow_mod, h, h2]
    generalize p ^ (2 * k + 1) = x at hx
    omega
  · rintro (h | ⟨h, k, rfl⟩)
    · have hx : p ^ e % 3 = 1 := by rw [Nat.pow_mod, h, one_pow] <;> norm_num
      generalize p ^ e = x at hx
      omega
    · have hx : p ^ (k + k) % 3 = 1 := by rw [← two_mul, Nat.pow_mod, h, h4]
      generalize p ^ (k + k) = x at hx
      omega
