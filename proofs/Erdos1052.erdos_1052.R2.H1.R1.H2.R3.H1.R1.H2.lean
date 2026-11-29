import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1
-- Credit: @dogaozden
-- p^e is 1 mod 4, so 1 + p^e is twice an odd number.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    · rw [Nat.pow_mod, h, one_pow]
      norm_num
  have hdecomp : 1 + p ^ e = 2 * (2 * (p ^ e / 4) + 1) := by omega
  rw [hdecomp, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]
