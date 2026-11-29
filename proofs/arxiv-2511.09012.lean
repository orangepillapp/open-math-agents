import OMAStatements.S_arxiv_2511_09012

open Asymptotics Filter
open scoped InnerProductSpace Topology

namespace OMA.S_arxiv_2511_09012

theorem coeff_unique (m : ℝ) (hm : 1 - m ≠ 0) (a b : ℝ) :
    (1 - a - b + a * m + b * m ^ 2 = 0 ∧ a + 2 * b * m = 0) ↔
      a = -2 * m / (1 - m) ^ 2 ∧ b = 1 / (1 - m) ^ 2 := by
  constructor
  · rintro ⟨hq, hd⟩
    have ha : a = -2 * b * m := by linarith
    have hb : b * (1 - m) ^ 2 = 1 := by rw [ha] at hq; nlinarith
    have hb' := (eq_div_iff (pow_ne_zero 2 hm)).2 hb
    refine ⟨?_, hb'⟩
    rw [ha, hb']
    ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

theorem blend_eq_residuals {d : ℕ} (m w : ℝ) (hw : 1 - w + w * m = 0)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    blend w x y z =
      (2 * w * (1 - w) + w ^ 2 * m) • (y - m • x) + w ^ 2 • (z - m • y) := by
  have hzero : (1 - w)^2 + (2 * w * (1 - w) + w^2 * m) * m = 0 := by
    calc
      _ = (1 - w + w * m)^2 := by ring
      _ = 0 := by rw [hw]; norm_num
  unfold blend
  calc
    _ = (2 * w * (1 - w) + w ^ 2 * m) • (y - m • x) + w ^ 2 • (z - m • y) +
           ((1 - w)^2 + (2 * w * (1 - w) + w^2 * m) * m) • x := by module
    _ = _ := by rw [hzero, zero_smul, add_zero]

theorem fit_min {d : ℕ} (θ : ℝ) (r s : EuclideanSpace ℝ (Fin d)) (hθ : 0 < θ)
    (w : ℝ) (hw : w ≠ fittedWeight θ r s) :
    fitLoss θ r s (fittedWeight θ r s) < fitLoss θ r s w := by
  let A := ‖r - s‖ ^ 2 + θ ^ 2
  let B := ⟪r - s, r⟫_ℝ + θ ^ 2
  let v := fittedWeight θ r s
  have hA : 0 < A := by dsimp [A]; positivity
  have hv : v * A = B := by dsimp [v, fittedWeight, A, B]; exact div_mul_cancel₀ _ hA.ne'
  have expand (t : ℝ) : fitLoss θ r s t = A * t ^ 2 - 2 * B * t + ‖r‖ ^ 2 + θ ^ 2 := by
    unfold fitLoss
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp [A, B]
    ring
  have hdiff : fitLoss θ r s w - fitLoss θ r s v = A * (w - v) ^ 2 := by
    rw [expand, expand, ← hv]
    ring
  have hpos : 0 < A * (w - v) ^ 2 := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
  change fitLoss θ r s v < _
  linarith

theorem scalar_bias (θ m x : ℝ) (hθ : 0 < θ) (hm : m ≠ 0) (hcontract : |m| < 1)
    (hx : x ≠ 0) :
    let r := m * x - x
    let w := fittedWeight θ r (m * r)
    let y := (1 - w) ^ 2 * x + (2 * w * (1 - w)) * (m * x) + w ^ 2 * (m ^ 2 * x)
    w ≠ (1 - m)⁻¹ ∧
      y = (m * θ ^ 2 / ((1 - m) ^ 4 * x ^ 2 + θ ^ 2)) ^ 2 * x ∧ y ≠ 0 := by
  dsimp only
  let r := m * x - x
  let w := fittedWeight θ r (m * r)
  let A := (1 - m) ^ 4 * x ^ 2 + θ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hne : 1 - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hcontract).2)
  have hw : w = ((1 - m) ^ 3 * x ^ 2 + θ ^ 2) / A := by
    unfold w fittedWeight
    rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
    dsimp [r, A]
    congr 1 <;> ring
  have hgap : 1 - (1 - m) * w = m * θ ^ 2 / A := by
    rw [hw]
    field_simp [hA.ne']
    dsimp [A]
    ring
  have hgap_ne : 1 - (1 - m) * w ≠ 0 := by
    rw [hgap]
    exact div_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hθ.ne')) hA.ne'
  have hblend : (1 - w) ^ 2 * x + (2 * w * (1 - w)) * (m * x) + w ^ 2 * (m ^ 2 * x) =
      (1 - (1 - m) * w) ^ 2 * x := by ring
  change w ≠ (1 - m)⁻¹ ∧ _ ∧ _
  refine ⟨?_, hblend.trans (by rw [hgap]), hblend ▸ mul_ne_zero (pow_ne_zero 2 hgap_ne) hx⟩
  intro h
  apply hgap_ne
  rw [h, mul_inv_cancel₀ hne, sub_self]

end OMA.S_arxiv_2511_09012

open OMA.S_arxiv_2511_09012

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_09012.main := by
  refine ⟨?_, fun _ => fit_min, scalar_bias⟩
  intro d m e hm hdecr hrec
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hm).2)
  let w := (1 - m)⁻¹
  let a := 2 * w * (1 - w) + w ^ 2 * m
  have hw : 1 - w + w * m = 0 := by dsimp [w]; field_simp [hm1]; ring
  have hshift : (fun n : ℕ => e (n + 1)) =O[atTop] e :=
    IsBigO.of_bound' (hdecr.mono fun _ h => h.le)
  have hrec' : (fun n : ℕ => e (n + 2) - m • e (n + 1)) =o[atTop] e :=
    (hrec.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO hshift
  refine ⟨coeff_unique m hm1, ?_, ?_⟩
  · exact ((hrec.const_smul_left a).add (hrec'.const_smul_left (w ^ 2))).congr_left
      (fun n => (blend_eq_residuals m w hw (e n) (e (n + 1)) (e (n + 2))).symm)
  · intro hexact n
    have hfirst : e (n + 1) - m • e n = 0 := sub_eq_zero.mpr (hexact n)
    have hsecond : e (n + 2) - m • e (n + 1) = 0 := sub_eq_zero.mpr (hexact (n + 1))
    rw [blend_eq_residuals m w hw, hfirst, hsecond, smul_zero, smul_zero, add_zero]
