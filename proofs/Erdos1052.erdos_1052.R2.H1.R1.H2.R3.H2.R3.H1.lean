import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left (p ^ e))
