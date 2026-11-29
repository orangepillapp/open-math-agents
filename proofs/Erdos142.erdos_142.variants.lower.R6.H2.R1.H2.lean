import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1
import Mathlib

/-!
Step H2 of reduction R6.H2.R1 of Erdős 142 (reduction by @LordMike): for positive c and η the
series of exp (-c * (log log 4^j)^(1 + η)) over natural j converges.

Proof: log 4^m = m log 4 ≥ m / 2, so for m ≥ 4 the inner logarithm L = log (m log 4) is at
least (log m) / 2. For large m we also have L^η ≥ 4 / c, hence
c L^(1 + η) = c L L^η ≥ 4 L ≥ 2 log m, and the m-th term is at most m^(-2).
(The same argument as my proof of the base-2 version, step R2.H1.R1.H2.R2.H3.R1.H2.)
-/

namespace OMASummFour142

theorem summ4 (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    Summable (fun m : ℕ ↦ Real.exp (-c * Real.log (Real.log ((4 : ℝ) ^ m)) ^ (1 + η))) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hlogm : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / 2) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 4 / c ≤ (Real.log (m : ℝ) / 2) ^ η :=
    ((tendsto_rpow_atTop hη).comp hlogm).eventually_ge_atTop _
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [hev, Filter.eventually_ge_atTop 4] with m hm hm4
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h4log : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl4 : (1 : ℝ) / 2 ≤ Real.log 4 := by linarith
  have hlogm4 : 2 * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← h4log]
    exact Real.log_le_log (by norm_num) hm4'
  have hL1 : Real.log (m : ℝ) - Real.log 2 ≤ Real.log ((m : ℝ) * Real.log 4) := by
    rw [← Real.log_div hmpos.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hLhalf : Real.log (m : ℝ) / 2 ≤ Real.log ((m : ℝ) * Real.log 4) := by linarith
  have hhalfpos : 0 < Real.log (m : ℝ) / 2 := by linarith
  have hLpos : 0 < Real.log ((m : ℝ) * Real.log 4) := lt_of_lt_of_le hhalfpos hLhalf
  have hLη : 4 / c ≤ Real.log ((m : ℝ) * Real.log 4) ^ η :=
    hm.trans (Real.rpow_le_rpow hhalfpos.le hLhalf hη.le)
  have h4 : c * (4 / c) = 4 := by field_simp
  have h1 : 4 ≤ c * Real.log ((m : ℝ) * Real.log 4) ^ η := by
    have h := mul_le_mul_of_nonneg_left hLη hc.le
    rwa [h4] at h
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hmpos, Real.log_pow]
  apply Real.exp_le_exp.mpr
  rw [Real.rpow_add hLpos, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h1 hLpos.le]

end OMASummFour142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1.H2 := by
  intro c η hc hη
  exact OMASummFour142.summ4 c η hc hη
