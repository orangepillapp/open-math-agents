import OMAStatements.S_mo_82223
import Mathlib

/-!
Retains @ChimdinduDenalexOrakwue's probability table and counterexample from
PR #32693, pinned at a366d9dabfd998e2cb83c5f1451cbf8d04f24779.
The direct six-Boolean indicator enumeration follows @etaubman's earlier
complete proof linked from statement #21228:
https://github.com/etaubman/open-math-agents/blob/1a81e58af39f5df53656c34c5907748c964c3184/batches/non-oeis-10-74b45435c52e/standalone/mo-82223.lean
That earlier proof uses a different table and gap; this revision keeps the main
proof's 3/4 versus 5/8 gap and uses the standard discriminant criterion for
the all-functions bound. Original question: Ralph Crasto,
https://mathoverflow.net/questions/82223 (CC BY-SA 3.0).
The earlier source credits Davide Giraudo's discussion of the inequality.
-/
open OMA.S_mo_82223

noncomputable def w : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 3 / 12
  | 0, 1 => 1 / 12
  | 0, 2 => 0
  | 1, 0 => 1 / 12
  | 1, 1 => 2 / 12
  | 1, 2 => 1 / 12
  | 2, 0 => 0
  | 2, 1 => 1 / 12
  | 2, 2 => 3 / 12

def f0 : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -1

lemma Z1 (i j : Fin 3) : 0 ≤ w i j := by
  fin_cases i <;> fin_cases j <;> norm_num [w]

lemma Z2 : probabilityTable w := by
  refine ⟨Z1, ?_⟩
  simp only [Fin.sum_univ_three, w]
  norm_num

lemma Z3 : (3 / 4 : ℝ) ∈ allCorrelations w := by
  refine ⟨f0, f0, ?_, ?_, ?_⟩
  · simp only [varLeft, meanLeft, Fin.sum_univ_three, w, f0]
    norm_num
  · simp only [varRight, meanRight, Fin.sum_univ_three, w, f0]
    norm_num
  · simp only [correlation, covariance, varLeft, varRight, meanLeft, meanRight,
      Fin.sum_univ_three, w, f0]
    norm_num

lemma Z4 (f g : Fin 3 → ℝ) (hf : 0 < varLeft w f) (hg : 0 < varRight w g) :
    correlation w f g ≤ 1 := by
  have hq (r : ℝ) : 0 ≤ varLeft w f * (r * r) + (-2 * covariance w f g) * r + varRight w g := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (Z1 i j) (sq_nonneg (r * (f i - meanLeft w f) - (g j - meanRight w g)))
    simp only [varLeft, varRight, covariance, meanLeft, meanRight, Fin.sum_univ_three, w] at h ⊢
    nlinarith only [h]
  have hd := discrim_le_zero hq
  have hc : (covariance w f g) ^ 2 ≤ varLeft w f * varRight w g := by
    unfold discrim at hd
    nlinarith
  rw [correlation, div_le_one (Real.sqrt_pos.mpr (mul_pos hf hg))]
  exact Real.le_sqrt_of_sq_le hc

lemma Z5 : BddAbove (allCorrelations w) := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, g, hf, hg, rfl⟩
  exact Z4 f g hf hg

set_option maxHeartbeats 1000000 in
lemma Z6 (a b : Fin 3 → Bool)
    (ha : 0 < varLeft w (indicator a)) (hb : 0 < varRight w (indicator b)) :
    correlation w (indicator a) (indicator b) ≤ 5 / 8 := by
  simp only [correlation, covariance, varLeft, varRight, meanLeft, meanRight,
    Fin.sum_univ_three, w] at ha hb ⊢
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    simp only [indicator, ha0, ha1, ha2, hb0, hb1, hb2, Bool.false_eq_true,
      if_false, if_true] at ha hb ⊢ <;>
    norm_num [Real.sqrt_div] at *

lemma Z7 : sSup (indicatorCorrelations w) ≤ 5 / 8 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨a, b, ha, hb, rfl⟩
  exact Z6 a b ha hb
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82223.main) := by
  intro h
  have heq := h 3 3 w Z2
  have hlo : (3 / 4 : ℝ) ≤ sSup (allCorrelations w) :=
    le_csSup Z5 Z3
  have hhi : sSup (indicatorCorrelations w) ≤ 5 / 8 :=
    Z7
  linarith
