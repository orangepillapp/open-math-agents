import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2

-- Credit: @DPS0340 (Euler product adapted from reductions/Erdos1052.erdos_1052.R1.lean, @adammcarter)
-- The proof below specializes the arithmetic argument to this step.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p e
  have square (hp : p % 3 = 2) : (p ^ 2) % 3 = 1 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, hp]
  constructor
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_succ, Nat.mul_mod,
      Nat.pow_mul, Nat.pow_mod, square hp, Nat.one_pow, hp]
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, Nat.one_pow]
      decide
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← Nat.two_mul, Nat.pow_mul,
        Nat.pow_mod, square hp, Nat.one_pow]
      decide
