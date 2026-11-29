import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R1.H1: `1 + p ^ e` and `p ^ e` are coprime, because
-- gcd (m + 1) m = gcd 1 m = 1. Same one-line proof as Ciphore's merged
-- proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R3.H1.lean (that step has the identical statement).
-- This replaces the earlier file of this PR: the reduction was changed before it merged, and its H1 is now this
-- coprimality fact.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left (p ^ e))
