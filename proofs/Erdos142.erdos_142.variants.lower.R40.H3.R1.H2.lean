import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R1
import Mathlib

/-!
# Olivier's theorem for monotone sequences

Step H2 of reduction R40.H3.R1 of Erdős 142 (reduction by @bennybuoy): a nonnegative antitone
real sequence u with bounded partial sums satisfies j u_j → 0. This is Olivier's theorem (1827),
a classical result formalized here.

Proof. The series converges, so its partial sums S_n are within ε/4 of the limit for n ≥ N.
For j ≥ 2N, monotonicity gives (j - ⌊j/2⌋) u_j ≤ S_j - S_⌊j/2⌋ < ε/2, and j ≤ 2 (j - ⌊j/2⌋).
-/

namespace OMAOlivier

/-- Olivier's theorem: a nonnegative antitone sequence with bounded partial sums satisfies
j u_j → 0. -/
theorem olivier (u : ℕ → ℝ) (h0 : ∀ j, 0 ≤ u j) (ha : Antitone u)
    (hb : ∃ M : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, u j ≤ M) :
    Filter.Tendsto (fun j : ℕ => (j : ℝ) * u j) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hb
  have hsum : Summable u := summable_of_sum_range_le h0 hM
  have ht := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε / 4) (by linarith)
  refine ⟨2 * N, fun j hj => ?_⟩
  have hm : N ≤ j / 2 := by omega
  have hjN : N ≤ j := by omega
  have h1 := hN (j / 2) hm
  have h2 := hN j hjN
  rw [Real.dist_eq] at h1 h2 ⊢
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have hIco : ∑ i ∈ Finset.Ico (j / 2) j, u i
      = ∑ i ∈ Finset.range j, u i - ∑ i ∈ Finset.range (j / 2), u i :=
    Finset.sum_Ico_eq_sub _ (Nat.div_le_self j 2)
  have hlow : ((j - j / 2 : ℕ) : ℝ) * u j ≤ ∑ i ∈ Finset.Ico (j / 2) j, u i := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico (j / 2) j) u (u j)
      (fun i hi => ha (le_of_lt (Finset.mem_Ico.mp hi).2))
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  have hhalf : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    have h : j ≤ 2 * (j - j / 2) := by omega
    exact_mod_cast h
  have hu := h0 j
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hprod : (j : ℝ) * u j ≤ 2 * ((j - j / 2 : ℕ) : ℝ) * u j :=
    mul_le_mul_of_nonneg_right hhalf hu
  rw [sub_zero, abs_of_nonneg (mul_nonneg hj0 hu)]
  linarith

end OMAOlivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1.H2 :=
  fun u h0 ha hb => OMAOlivier.olivier u h0 ha hb
