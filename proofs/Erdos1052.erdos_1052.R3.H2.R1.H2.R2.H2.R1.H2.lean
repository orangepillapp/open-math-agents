import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro p e hp hp2 hor
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hmod4 : p ^ e % 4 = 1 := by
    rcases hor with ⟨k, rfl⟩ | h1
    · have hp2mod : (p * p) % 4 = 1 := by
        have hrem : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hrem with h | h <;> rw [Nat.mul_mod, h]
      rw [show k + k = 2 * k by omega, pow_mul, pow_two, Nat.pow_mod, hp2mod, one_pow]
      norm_num
    · rw [Nat.pow_mod, h1, one_pow]
      norm_num
  have h2m : (1 + p ^ e) % 4 = 2 := by omega
  have hne0 : 1 + p ^ e ≠ 0 := by positivity
  have hd2 : 2 ∣ 1 + p ^ e := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne0 hd2
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h =>
    hnd4 (dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.ordProj_dvd _ 2))
  omega
