import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5.H3.R1
-- Credit: @futurum-dev

/-! The falling factorial is the product of n - i for i <= k, and a prime divides a product exactly when it
divides one of the factors. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H1 := by
  intro n k p hp hkn
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨i, hi, hd⟩
    exact ⟨i, by have := Finset.mem_range.mp hi; omega, hd⟩
  · rintro ⟨i, hi, hd⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), hd⟩
