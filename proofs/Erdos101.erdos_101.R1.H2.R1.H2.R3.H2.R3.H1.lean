import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H1

Covering `Q` by its center fibers over `z ∈ W` yields `Q.card ≤ W.card * max_{z ∈ W} (Q_z).card`.
When `η * n ^ 3 < Q.card` and `W.card ≤ n`, both `W` and `n` are positive, and dividing by `n`
gives `η * n ^ 2 < (Q_{z₀}).card`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H2R3H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro η hη n U V W hW
  dsimp only
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let fib : ℝ² → Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := fun z =>
    Q.filter (fun q =>
      z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  intro hgt
  have hcov : Q ⊆ W.biUnion fib := by
    intro q hq
    obtain ⟨_, _, _, _, z, hzW, hz1, hz2, hz3, hz4, hzL1, hzL2⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨z, hzW, Finset.mem_filter.mpr ⟨hq, hz1, hz2, hz3, hz4, hzL1, hzL2⟩⟩
  have hQpos : 0 < Q.card := by
    have hnn : (0 : ℝ) ≤ η * (n : ℝ) ^ 3 := by positivity
    have hposR : (0 : ℝ) < (Q.card : ℝ) := lt_of_le_of_lt hnn hgt
    exact_mod_cast hposR
  have hWne : W.Nonempty := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hQpos
    obtain ⟨_, _, _, _, z, hzW, _⟩ := Finset.mem_filter.mp hq
    exact ⟨z, hzW⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hW1 : 1 ≤ W.card := Finset.card_pos.mpr hWne
    have hn1 : 1 ≤ n := hW1.trans hW
    exact_mod_cast (by omega : 0 < n)
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image W (fun z => (fib z).card) hWne
  have hcard : Q.card ≤ (fib z₀).card * n := by
    calc Q.card ≤ (W.biUnion fib).card := Finset.card_le_card hcov
      _ ≤ ∑ z ∈ W, (fib z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ W, (fib z₀).card := Finset.sum_le_sum fun z hz => hmax z hz
      _ = (fib z₀).card * W.card := by simp [mul_comm]
      _ ≤ (fib z₀).card * n := Nat.mul_le_mul_left _ hW
  have hcardR : (Q.card : ℝ) ≤ ((fib z₀).card : ℝ) * (n : ℝ) := by exact_mod_cast hcard
  refine ⟨z₀, hz₀, ?_⟩
  nlinarith only [hgt, hcardR, hnpos]

end ProofR1H2R1H2R3H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 :=
  ProofR1H2R1H2R3H2R3H1.h1
