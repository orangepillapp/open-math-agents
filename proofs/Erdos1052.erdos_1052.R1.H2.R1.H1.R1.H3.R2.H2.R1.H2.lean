import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-!
An odd prime at least 5 is 1, 5, 7, or 11 modulo 12. In the last two classes
`p + 1` is divisible by 4, and in the classes 5 and 11 it is divisible by 6.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp hp5
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h12 : p % 12 < 12 := Nat.mod_lt _ (by decide)
  have h2 : p % 2 = 1 := (Nat.odd_iff).mp hodd
  have hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    interval_cases h : p % 12
    · omega
    · exact Or.inl rfl
    · omega
    · have : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega : p % 3 = 0)
      exact absurd ((Nat.dvd_prime hp).mp this) (by omega)
    · omega
    · exact Or.inr (Or.inl rfl)
    · omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · omega
    · have : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega : p % 3 = 0)
      exact absurd ((Nat.dvd_prime hp).mp this) (by omega)
    · omega
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨hmod, ?_, ?_⟩
  · intro h
    have : (1 + p) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  · intro h
    have : (1 + p) % 6 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
