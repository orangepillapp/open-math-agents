import OMAStatements.S_mo_470366
import Mathlib

open InnerProductSpace Set Metric MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_470366.main := by
  let inner := ball (0 : ℂ) 1
  let region := ball (0 : ℂ) 10
  let outer := ball (0 : ℂ) 11
  let h (z : ℂ) := -(2 : ℝ) * Real.log ‖z‖
  let γ := circleMap (0 : ℂ) 10
  have hinner : closure inner = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hclosed : closure (outer \ inner) ⊆ innerᶜ :=
    closure_minimal (fun _ hz => hz.2) isOpen_ball.isClosed_compl
  have hnonzero {z : ℂ} (hz : z ∈ innerᶜ) : z ≠ 0 := by
    rintro rfl
    exact hz (mem_ball_self one_pos)
  have hpos (r : ℝ) (hr : 0 < r) :
      Real.exp (-(2 : ℝ) * Real.log r) = (r ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hr, pow_two]
  have hlength : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (h (γ θ)) * ‖deriv γ θ‖) = 2 * Real.pi / 10 := by
    have hvalue (θ : ℝ) : Real.exp (h (γ θ)) * ‖deriv γ θ‖ = 1 / 10 := by
      have hγ : ‖γ θ‖ = 10 := by norm_num [γ, norm_circleMap_zero]
      simp only [h, hγ, hpos 10 (by norm_num : (0 : ℝ) < 10)]
      rw [show deriv γ θ = γ θ * Complex.I from deriv_circleMap _ _ _,
        norm_mul, hγ, Complex.norm_I]
      norm_num
    simp_rw [hvalue]
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul, div_eq_mul_inv]
  let K := closedBall (0 : ℂ) 10 ∩ innerᶜ
  let f (z : ℂ) := Real.exp (2 * h z)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hLog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) K :=
    continuous_norm.continuousOn.log (fun _ hz => norm_ne_zero_iff.mpr (hnonzero hz.2))
  have hf : IntegrableOn f (region \ inner) := by
    have hc : ContinuousOn f K := by
      exact Real.continuous_exp.comp_continuousOn ((hLog.const_mul _).const_mul _)
    exact (hc.integrableOn_compact hK).mono_set
      (fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩)
  let S := ball (2 : ℂ) 1
  have hS (z : ℂ) (hz : z ∈ S) : 1 < ‖z‖ ∧ ‖z‖ < 3 := by
    have hd : ‖z - 2‖ < 1 := by simpa [S, dist_eq_norm] using hz
    have hleft : ‖(2 : ℂ)‖ ≤ ‖z‖ + ‖z - 2‖ := by
      simpa [norm_sub_rev] using norm_sub_le z (z - (2 : ℂ))
    have hright : ‖z‖ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := by
      simpa using norm_add_le (z - (2 : ℂ)) (2 : ℂ)
    have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm] at hleft hright
    constructor <;> linarith
  have hsubset : S ⊆ region \ inner := by
    intro z hz
    obtain ⟨hl, hu⟩ := hS z hz
    exact ⟨by simpa [region, mem_ball, dist_zero_right] using hu.trans (by norm_num : (3 : ℝ) < 10),
      by simpa [inner, mem_ball, dist_zero_right] using hl.le⟩
  have harea : Real.pi / 81 ≤ ∫ z in region \ inner, f z := by
    have hc : IntegrableOn (fun _ : ℂ => (1 / 81 : ℝ)) S :=
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (2 : ℂ) 1)).mono_set
        ball_subset_closedBall
    calc
      _ = ∫ _ in S, (1 / 81 : ℝ) := by
        rw [setIntegral_const, measureReal_def, Complex.volume_ball]
        simp [smul_eq_mul, div_eq_mul_inv]
      _ ≤ ∫ z in S, f z := by
        apply setIntegral_mono_on hc (hf.mono_set hsubset) measurableSet_ball
        intro z hz
        obtain ⟨hl, hu⟩ := hS z hz
        have he : Real.exp (-(4 : ℝ) * Real.log 3) = 1 / 81 := by
          have he' := Real.exp_nat_mul (Real.log 3) 4
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at he'
          rw [neg_mul, Real.exp_neg]
          norm_num at he' ⊢
          rw [he']
          norm_num
        rw [← he]
        apply Real.exp_le_exp.mpr
        dsimp [f, h]
        linarith [Real.log_le_log (by linarith : 0 < ‖z‖) hu.le]
      _ ≤ _ := setIntegral_mono_set hf (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
        (Filter.Eventually.of_forall hsubset)
  have hsc (r : ℝ) (hr : 0 < r) : IsSimplyConnected (ball (0 : ℂ) r) := by
    let : ContractibleSpace (ball (0 : ℂ) r) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
    exact SimplyConnectedSpace.ofContractible _
  have hball_sub {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
      ball (0 : ℂ) r ⊂ ball 0 s := by
    refine ⟨ball_subset_ball hrs.le, ?_⟩
    intro hc
    have hs : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) s := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, abs_of_nonneg hr] using hrs
    have hbad := hc hs
    simp [mem_ball, dist_zero_right, Complex.norm_real, abs_of_nonneg hr] at hbad
  refine ⟨inner, region, outer, h, γ, isOpen_ball, isOpen_ball, isOpen_ball,
    hsc 1 one_pos, hsc 11 (by norm_num), hinner ▸ isCompact_closedBall _ _,
    ?_, hball_sub (by norm_num) (by norm_num), hball_sub (by norm_num) (by norm_num),
    ?_, contDiff_circleMap _ _, ?_, ?_, ?_, ?_⟩
  · rw [hinner]
    exact closedBall_subset_ball (by norm_num)
  · intro z hz
    have hl : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm (hnonzero (hclosed hz))
    exact (hl.const_smul : HarmonicAt ((-(2 : ℝ)) • (fun w : ℂ => Real.log ‖w‖)) z)
  · simpa [γ] using ((periodic_circleMap 0 10) 0).symm
  · have hinj := injOn_circleMap_of_abs_sub_le (c := 0) (R := 10) (a := 0)
      (b := 2 * Real.pi) (by norm_num) (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
    simpa [γ, uIoc_of_le Real.two_pi_pos.le] using hinj
  · change circleMap 0 10 '' Ioc 0 (2 * Real.pi) = frontier (ball 0 10 : Set ℂ)
    rw [image_circleMap_Ioc, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      frontier_ball _ (by norm_num)]
  · rw [hlength]
    change (2 * Real.pi / 10) ^ 2 < 4 * Real.pi * ∫ z in region \ inner, f z
    calc
      _ < 4 * Real.pi * (Real.pi / 81) := by nlinarith [sq_pos_of_ne_zero Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left harea (by positivity)
