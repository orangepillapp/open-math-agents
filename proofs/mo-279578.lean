import OMAStatements.S_mo_279578
import Mathlib

open MeasureTheory OMA.S_mo_279578
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_279578.main := by
  let w (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  let ν : Measure (ℝ × ℝ) :=
    Measure.sum fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (0, (k : ℝ))
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hws : Summable w := by
    simpa only [w, pow_succ] using
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  have hmass : (∑' k, ENNReal.ofReal (w k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hw k).le) hws]
    simp only [w, pow_succ, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  have hν : IsProbabilityMeasure ν := by
    constructor
    simpa [ν, Measure.sum_apply _ MeasurableSet.univ] using hmass
  have hline : ν {x | x.1 = 0} = 1 := by
    have hmeas : MeasurableSet {x : ℝ × ℝ | x.1 = 0} :=
      measurableSet_eq_fun measurable_fst measurable_const
    change (Measure.sum fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (0, (k : ℝ)))
      {x : ℝ × ℝ | x.1 = 0} = 1
    rw [Measure.sum_apply _ hmeas]
    simpa [Measure.dirac_apply] using hmass
  have hcost (f : ℝ → ℝ) :
      cost ν f = ∑' k : ℕ, ENNReal.ofReal (w k) *
        ⨆ y : ℝ, ENNReal.ofReal ((k : ℝ) * y - y * f y) := by
    simp [cost, ν, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  let v (k : ℕ) : ℝ := w k * ((k : ℝ) ^ 2 / 4)
  let C : ℝ := ∑' k, v k
  have hv (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  have hvs : Summable v := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 8)
    refine hs.congr fun k => ?_
    simp only [v, w, pow_succ]
    ring
  have hupper (a : ℝ) (ha : 0 < a) :
      cost ν (fun y => a * y) ≤ ENNReal.ofReal (C / a) := by
    rw [hcost, show C / a = ∑' k, v k / a by simp [C, div_eq_mul_inv, tsum_mul_right],
      ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (hv k) ha.le)
        (by simpa [div_eq_mul_inv] using hvs.mul_right a⁻¹)]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [show v k / a = w k * ((k : ℝ) ^ 2 / (4 * a)) by dsimp [v]; ring,
      ENNReal.ofReal_mul (hw k).le]
    gcongr
    apply iSup_le
    intro y
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : 0 < 4 * a)).2
    nlinarith only [sq_nonneg (2 * a * y - (k : ℝ))]
  refine ⟨ν, hν, hline, ?_⟩
  rintro ⟨f, _, hmin⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (f 1)
  let d : ℝ := w k * ((k : ℝ) - f 1)
  have hd : 0 < d := mul_pos (hw k) (sub_pos.mpr hk)
  have hlower : ENNReal.ofReal d ≤ cost ν f := by
    dsimp only [d]
    rw [hcost, ENNReal.ofReal_mul (hw k).le]
    refine le_trans ?_ (ENNReal.le_tsum k)
    gcongr
    simpa using (le_iSup (fun y : ℝ => ENNReal.ofReal ((k : ℝ) * y - y * f y)) 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / d)
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hda : C / a < d := by
    apply (div_lt_iff₀ ha).2
    have h := (div_lt_iff₀ hd).1 hn
    have h' := mul_pos hd (show (0 : ℝ) < 1 by norm_num)
    dsimp [a]
    nlinarith only [h, h']
  have hle := hlower.trans ((hmin (fun y => a * y) (by fun_prop)).trans (hupper a ha))
  exact ((ENNReal.ofReal_lt_ofReal_iff hd).2 hda).not_ge hle
