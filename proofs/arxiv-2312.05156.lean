import OMAStatements.S_arxiv_2312_05156
import Mathlib

open Finset Filter OMA.S_arxiv_2312_05156

namespace MagnitudeFeedback

private def mass (x : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N+1), |x i|

private lemma mass_reflect (x : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), |x (N-i)|) = mass x N := by
  simpa [mass] using sum_range_reflect (fun i => |x i|) (N+1)

private lemma shifted_mass (x : ℕ → ℝ) (N : ℕ) (h : |x (N+1)| ≤ |x 0|) :
    (∑ i ∈ range (N+1), |x (i+1)|) ≤ mass x N := by
  have h₁ := sum_range_succ' (fun i => |x i|) (N+1)
  have h₂ := sum_range_succ (fun i => |x i|) (N+1)
  unfold mass
  linarith

private lemma interaction (x y : ℕ → ℝ) (T N : ℕ) (hN : 2*T ≤ N)
    (hx : ∀ i ≥ T, |x i| ≤ 1/4) (hy : ∀ i ≥ T, |y i| ≤ 1/4)
    (h₀ : |x (N+1)| ≤ |x 0|) :
    (∑ i ∈ range (N+1), |x (i+1)| * |y (N-i)|) ≤ (mass x N + mass y N)/4 := by
  calc
    _ ≤ ∑ i ∈ range (N+1), ((1/4 : ℝ)*|x (i+1)| + (1/4 : ℝ)*|y (N-i)|) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : T ≤ i+1
      · have := mul_le_mul_of_nonneg_right (hx _ hi) (abs_nonneg (y (N-i)))
        linarith [abs_nonneg (x (i+1))]
      · have := mul_le_mul_of_nonneg_left (hy (N-i) (by omega)) (abs_nonneg (x (i+1)))
        linarith [abs_nonneg (y (N-i))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass_reflect]
      linarith [shifted_mass x N h₀]

private lemma small_tail {x : ℕ → ℝ} {b : ℝ}
    (h : ∀ N, (∑ i ∈ range (N+1), ((x i)^2 + (x (i+1)-x i)^2)) ≤ b) :
    ∃ T, ∀ i ≥ T, |x i| ≤ 1/4 := by
  have hs : Summable (fun i => (x i)^2) := summable_of_sum_range_le (fun i => sq_nonneg _) (by
    intro n
    calc
      _ ≤ ∑ i ∈ range (n+1), (x i)^2 := by rw [sum_range_succ]; linarith [sq_nonneg (x n)]
      _ ≤ ∑ i ∈ range (n+1), ((x i)^2 + (x (i+1)-x i)^2) :=
        sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ _ := h n)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually_lt_const
      (show (0:ℝ) < 1/16 by norm_num))
  refine ⟨T, fun i hi => ?_⟩
  have hsq := hT i hi
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).1
  rw [sq_abs]
  linarith


private lemma series_eq (K : PowerSeries ℝ) (a : ℝ) (x : ℕ → ℝ)
    (h : trajectory K a (fun _ => 0) x) :
    PowerSeries.mk (fun i => x (i+1) - a) = K * magnitude x := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_mk, h.2 i]
  simp

private lemma impossible (K : PowerSeries ℝ) : ¬ finiteGain K := by
  rintro ⟨γ, _, β, H⟩
  obtain ⟨x,hx,hbx⟩ := H 1 (fun _ => 0)
  obtain ⟨y,hy,hby⟩ := H (-1) (fun _ => 0)
  obtain ⟨Tx, hTx⟩ := small_tail (x := x) (b := β 1) (by simpa using hbx)
  obtain ⟨Ty, hTy⟩ := small_tail (x := y) (b := β (-1)) (by simpa using hby)
  let T := max Tx Ty
  let N := 2*T
  have sx : ∀ i ≥ T, |x i| ≤ 1/4 := fun i hi => hTx i (le_trans (le_max_left ..) hi)
  have sy : ∀ i ≥ T, |y i| ≤ 1/4 := fun i hi => hTy i (le_trans (le_max_right ..) hi)
  have ht : T ≤ N+1 := by dsimp [N]; omega
  have ix := interaction x y T N le_rfl sx sy (by rw [hx.1]; simpa using (sx _ ht).trans (by norm_num : (1/4:ℝ) ≤ |1|))
  have iy := interaction y x T N le_rfl sy sx (by rw [hy.1]; simpa using (sy _ ht).trans (by norm_num : (1/4:ℝ) ≤ |(-1)|))
  have comm : PowerSeries.mk (fun i => x (i+1)-1) * magnitude y =
      PowerSeries.mk (fun i => y (i+1)-(-1)) * magnitude x := by
    rw [series_eq K 1 x hx, series_eq K (-1) y hy]
    ring
  have coef := congrArg (PowerSeries.coeff (R := ℝ) N) comm
  simp only [PowerSeries.coeff_mul, magnitude, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_neg_eq_add, sub_mul, add_mul,
    one_mul, sum_sub_distrib, sum_add_distrib] at coef
  rw [mass_reflect, mass_reflect] at coef
  have ub := sum_le_sum (s := range (N+1)) (fun i _ =>
    mul_le_mul_of_nonneg_right (le_abs_self (x (i+1))) (abs_nonneg (y (N-i))))
  have lb := sum_le_sum (s := range (N+1)) (fun i _ =>
    mul_le_mul_of_nonneg_right (neg_abs_le (y (i+1))) (abs_nonneg (x (N-i))))
  simp only [neg_mul, sum_neg_distrib] at lb
  have pos : 0 < mass x N := sum_pos' (fun i _ => abs_nonneg _) ⟨0, by simp, by rw [hx.1]; norm_num⟩
  have nonneg : 0 ≤ mass y N := sum_nonneg (fun i _ => abs_nonneg _)
  linarith

end MagnitudeFeedback

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05156.main := by
  intro d A B C D
  exact MagnitudeFeedback.impossible _
