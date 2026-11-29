import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib
-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p i r j hi
  rw [pow_succ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h3 : p * (2 * r + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hc
    nlinarith
  · intro h
    have h3 : p * p ^ j ≤ p * (2 * r) := Nat.mul_le_mul_left p h
    nlinarith
