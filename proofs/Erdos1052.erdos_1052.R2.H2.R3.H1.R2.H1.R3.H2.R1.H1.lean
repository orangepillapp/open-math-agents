import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R1
open scoped Classical
open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R1.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
