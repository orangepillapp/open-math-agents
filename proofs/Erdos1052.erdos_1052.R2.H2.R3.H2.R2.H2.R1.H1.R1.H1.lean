import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @DPS0340
-- 1 + p^e and p^e are consecutive, hence coprime.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro p e
  have h : Nat.Coprime (p ^ e + 1) (p ^ e) := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  simpa [add_comm] using h
