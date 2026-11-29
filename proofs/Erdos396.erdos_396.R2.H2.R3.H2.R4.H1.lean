import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
import Mathlib
-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H1 := by
  intro n p j hp hj hjump
  have hpos : 0 < (2 * n) / p ^ j := by omega
  have hle : p ^ j ≤ 2 * n := by
    by_contra h
    push_neg at h
    rw [Nat.div_eq_of_lt h] at hpos
    exact absurd hpos (lt_irrefl 0)
  exact le_trans (Nat.pow_le_pow_right hp hj) hle
