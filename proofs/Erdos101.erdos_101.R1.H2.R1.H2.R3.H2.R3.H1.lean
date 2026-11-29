import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3
-- Credit: @Oceanswave

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro η hη n U V W hW
  dsimp only
  set Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  intro hQgt
  let fib := fun z : ℝ² => Q.filter (fun q =>
    z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
    z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hsub : Q ⊆ W.biUnion fib := by
    intro q hq
    obtain ⟨_, _, _, z, hzW, hz1, hz2, hz3, hz4, hzL1, hzL2⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨z, hzW, Finset.mem_filter.mpr ⟨hq, hz1, hz2, hz3, hz4, hzL1, hzL2⟩⟩
  have hcard_le : Q.card ≤ ∑ z ∈ W, (fib z).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  by_contra hnone
  push Not at hnone
  have hsum_le : (∑ z ∈ W, ((fib z).card : ℝ)) ≤ (W.card : ℝ) * (η * (n : ℝ) ^ 2) := by
    calc (∑ z ∈ W, ((fib z).card : ℝ))
        ≤ ∑ _z ∈ W, (η * (n : ℝ) ^ 2) := Finset.sum_le_sum fun z hz => hnone z hz
      _ = (W.card : ℝ) * (η * (n : ℝ) ^ 2) := by simp
  have hQ_le : (Q.card : ℝ) ≤ (W.card : ℝ) * (η * (n : ℝ) ^ 2) := by
    have hcast : (Q.card : ℝ) ≤ ∑ z ∈ W, ((fib z).card : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hWn : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hW
  have hnonneg : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
  have hmul : (W.card : ℝ) * (η * (n : ℝ) ^ 2) ≤ (n : ℝ) * (η * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hWn hnonneg
  nlinarith
