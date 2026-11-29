import OMAStatements.S_arxiv_2611_30430
import Mathlib

/-!
The median identities and the factorization are polynomial identities. Signed admissibility:
`Q(a, b, c)` depends only on `a², b², c²`, and for `a, b, c ≥ 0` it is positive exactly for
non-degenerate triangles (if one of the three last factors were `≤ 0`, the other two would be
`≥ 0`). Direct admissibility says that the three triangle factors
`2 φ(θ + 1)(φ + 2θ - 1)`, `2 θ(1 - φ)(θ + 2φ + 1)` and `2 (θ - 1)(φ + 1)(φ - θ - 1)` are positive;
a sign analysis on `θ` and `φ` gives the three quadrilaterals.
-/

open OMA.S_arxiv_2611_30430

private lemma heronQ_sq (a b c : ℝ) :
    heronQ a b c = 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 + 2 * b ^ 2 * c ^ 2
      - (a ^ 2) ^ 2 - (b ^ 2) ^ 2 - (c ^ 2) ^ 2 := by
  unfold heronQ; ring

private lemma heronQ_abs (a b c : ℝ) : heronQ |a| |b| |c| = heronQ a b c := by
  rw [heronQ_sq, heronQ_sq, sq_abs, sq_abs, sq_abs]

private lemma nondeg_iff_of_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IsNondegTriangle x y z ↔ 0 < heronQ x y z := by
  unfold IsNondegTriangle heronQ
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have a1 : 0 < x + y + z := by linarith
    have a2 : 0 < -x + y + z := by linarith
    have a3 : 0 < x - y + z := by linarith
    have a4 : 0 < x + y - z := by linarith
    exact mul_pos (mul_pos (mul_pos a1 a2) a3) a4
  · intro h
    have hs : 0 ≤ x + y + z := by linarith
    have hu : 0 < -x + y + z := by
      by_contra hu; push Not at hu
      have hv : 0 ≤ x - y + z := by linarith
      have hw : 0 ≤ x + y - z := by linarith
      have : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) ≤ 0 := by
        have h1 : (x + y + z) * (-x + y + z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hu
        have h2 : (x + y + z) * (-x + y + z) * (x - y + z) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 hv
        exact mul_nonpos_of_nonpos_of_nonneg h2 hw
      linarith
    have hv : 0 < x - y + z := by
      by_contra hv; push Not at hv
      have hw : 0 ≤ x + y - z := by linarith
      have : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) ≤ 0 := by
        have h1 : 0 ≤ (x + y + z) * (-x + y + z) := mul_nonneg hs hu.le
        have h2 : (x + y + z) * (-x + y + z) * (x - y + z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1 hv
        exact mul_nonpos_of_nonpos_of_nonneg h2 hw
      linarith
    have hw : 0 < x + y - z := by
      by_contra hw; push Not at hw
      have : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) ≤ 0 := by
        have h1 : 0 ≤ (x + y + z) * (-x + y + z) * (x - y + z) :=
          mul_nonneg (mul_nonneg hs hu.le) hv.le
        exact mul_nonpos_of_nonneg_of_nonpos h1 hw
      linarith
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma T2_eq (θ φ : ℝ) :
    -A₀ θ φ + B₀ θ φ + C₀ θ φ = 2 * (φ * (θ + 1) * (φ + 2 * θ - 1)) := by
  unfold A₀ B₀ C₀; ring

private lemma T3_eq (θ φ : ℝ) :
    A₀ θ φ - B₀ θ φ + C₀ θ φ = 2 * (θ * (1 - φ) * (θ + 2 * φ + 1)) := by
  unfold A₀ B₀ C₀; ring

private lemma T4_eq (θ φ : ℝ) :
    A₀ θ φ + B₀ θ φ - C₀ θ φ = 2 * ((θ - 1) * (φ + 1) * (φ - θ - 1)) := by
  unfold A₀ B₀ C₀; ring

private lemma direct_iff (θ φ : ℝ) :
    DirectlyAdmissible θ φ ↔ 0 < φ * (θ + 1) * (φ + 2 * θ - 1) ∧
      0 < θ * (1 - φ) * (θ + 2 * φ + 1) ∧ 0 < (θ - 1) * (φ + 1) * (φ - θ - 1) := by
  unfold DirectlyAdmissible
  have e2 := T2_eq θ φ
  have e3 := T3_eq θ φ
  have e4 := T4_eq θ φ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- From `0 < a * b * c` and the signs of `a` and `b`, the sign of `c`. -/
private lemma s3_pp {a b c : ℝ} (h : 0 < a * b * c) (ha : 0 < a) (hb : 0 < b) :
    0 < c := pos_of_mul_pos_right h (mul_pos ha hb).le

private lemma s3_pn {a b c : ℝ} (h : 0 < a * b * c) (ha : 0 < a) (hb : b < 0) :
    c < 0 := neg_of_mul_pos_right h (mul_neg_of_pos_of_neg ha hb).le

private lemma s3_np {a b c : ℝ} (h : 0 < a * b * c) (ha : a < 0) (hb : 0 < b) :
    c < 0 := neg_of_mul_pos_right h (mul_neg_of_neg_of_pos ha hb).le

private lemma s3_nn {a b c : ℝ} (h : 0 < a * b * c) (ha : a < 0) (hb : b < 0) :
    0 < c := pos_of_mul_pos_right h (mul_pos_of_neg_of_neg ha hb).le

private lemma regions (θ φ : ℝ) :
    (0 < φ * (θ + 1) * (φ + 2 * θ - 1) ∧ 0 < θ * (1 - φ) * (θ + 2 * φ + 1) ∧
      0 < (θ - 1) * (φ + 1) * (φ - θ - 1)) ↔ InF θ φ ∨ InD₂ θ φ ∨ InD₃ θ φ := by
  unfold InF InD₂ InD₃
  constructor
  · rintro ⟨h2, h3, h4⟩
    rcases lt_trichotomy φ 0 with hφ | hφ | hφ
    · -- φ < 0
      rcases lt_trichotomy θ 0 with hθ | hθ | hθ
      · -- θ < 0: the quadrilateral D₂
        have h1φ : 0 < 1 - φ := by linarith
        have hA : θ + 2 * φ + 1 < 0 := s3_np h3 hθ h1φ
        have hB : φ + 2 * θ - 1 < 0 := by linarith
        have hC : 0 < θ + 1 := by
          by_contra hC; push Not at hC
          have : 0 ≤ φ * (θ + 1) := mul_nonneg_of_nonpos_of_nonpos hφ.le hC
          have : φ * (θ + 1) * (φ + 2 * θ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this hB.le
          linarith
        have hD : φ - θ - 1 < 0 := by linarith
        have hE : 0 < φ + 1 := by
          by_contra hE; push Not at hE
          have : 0 ≤ (θ - 1) * (φ + 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hE
          have : (θ - 1) * (φ + 1) * (φ - θ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this hD.le
          linarith
        right; left
        exact ⟨by linarith, hθ, by linarith, by linarith⟩
      · subst hθ; simp at h3
      · -- θ > 0: the quadrilateral D₃
        have h1φ : 0 < 1 - φ := by linarith
        have hA : 0 < θ + 2 * φ + 1 := s3_pp h3 hθ h1φ
        have hB : φ + 2 * θ - 1 < 0 := s3_np h2 hφ (by linarith)
        right; right
        exact ⟨hφ, by linarith, by linarith, hθ⟩
    · subst hφ; simp at h2
    · -- φ > 0
      rcases lt_trichotomy θ 0 with hθ | hθ | hθ
      · exfalso
        have hD : φ - θ - 1 < 0 := s3_np h4 (by linarith) (by linarith)
        have h1φ : 0 < 1 - φ := by linarith
        have hA : θ + 2 * φ + 1 < 0 := s3_np h3 hθ h1φ
        linarith
      · subst hθ; simp at h3
      · have hA : 0 < θ + 2 * φ + 1 := by linarith
        have h1φ : 0 < 1 - φ := by
          by_contra h1φ; push Not at h1φ
          have : θ * (1 - φ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le h1φ
          have : θ * (1 - φ) * (θ + 2 * φ + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hA.le
          linarith
        have hθ1 : θ < 1 := by
          by_contra hθ1; push Not at hθ1
          have : 0 ≤ (θ - 1) * (φ + 1) := mul_nonneg (by linarith) (by linarith)
          have : (θ - 1) * (φ + 1) * (φ - θ - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos this (by linarith)
          linarith
        have hB : 0 < φ + 2 * θ - 1 := s3_pp h2 hφ (by linarith)
        left
        exact ⟨by linarith, hφ, hθ1, by linarith⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · have hθ : 0 < θ := by linarith
      refine ⟨?_, ?_, ?_⟩
      · have b1 : 0 < φ + 2 * θ - 1 := by linarith
        have b2 : 0 < θ + 1 := by linarith
        exact mul_pos (mul_pos h2 b2) b1
      · have b1 : 0 < 1 - φ := by linarith
        have b2 : 0 < θ + 2 * φ + 1 := by linarith
        exact mul_pos (mul_pos hθ b1) b2
      · have a : 0 < (1 - θ) * (φ + 1) * (θ + 1 - φ) := by
          have b1 : 0 < 1 - θ := by linarith
          have b2 : 0 < φ + 1 := by linarith
          have b3 : 0 < θ + 1 - φ := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]
    · refine ⟨?_, ?_, ?_⟩
      · have a : 0 < (-φ) * (θ + 1) * (1 - φ - 2 * θ) := by
          have b1 : 0 < -φ := by linarith
          have b2 : 0 < θ + 1 := by linarith
          have b3 : 0 < 1 - φ - 2 * θ := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]
      · have a : 0 < (-θ) * (1 - φ) * (-(θ + 2 * φ + 1)) := by
          have b1 : 0 < -θ := by linarith
          have b2 : 0 < 1 - φ := by linarith
          have b3 : 0 < -(θ + 2 * φ + 1) := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]
      · have a : 0 < (1 - θ) * (φ + 1) * (θ + 1 - φ) := by
          have b1 : 0 < 1 - θ := by linarith
          have b2 : 0 < φ + 1 := by linarith
          have b3 : 0 < θ + 1 - φ := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]
    · refine ⟨?_, ?_, ?_⟩
      · have a : 0 < (-φ) * (θ + 1) * (1 - φ - 2 * θ) := by
          have b1 : 0 < -φ := by linarith
          have b2 : 0 < θ + 1 := by linarith
          have b3 : 0 < 1 - φ - 2 * θ := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]
      · have b1 : 0 < 1 - φ := by linarith
        have b2 : 0 < θ + 2 * φ + 1 := by linarith
        exact mul_pos (mul_pos h4 b1) b2
      · have a : 0 < (1 - θ) * (φ + 1) * (θ + 1 - φ) := by
          have b1 : 0 < 1 - θ := by linarith
          have b2 : 0 < φ + 1 := by linarith
          have b3 : 0 < θ + 1 - φ := by linarith
          exact mul_pos (mul_pos b1 b2) b3
        nlinarith [a]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30430.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ φ
    unfold A₀ B₀ C₀ K₀ L₀
    constructor <;> ring
  · intro θ φ
    unfold H heronQ A₀ B₀ C₀ G
    ring
  · intro θ φ
    unfold SignedAdmissible H
    rw [nondeg_iff_of_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _), heronQ_abs]
  · intro θ φ
    rw [direct_iff, regions]
  · intro θ φ
    rw [direct_iff]
    constructor
    · rintro ⟨⟨h2, -, -⟩, hθ0, hθ1, hφ0, hφ1⟩
      have : 0 < φ + 2 * θ - 1 := s3_pp h2 hφ0 (by linarith)
      exact ⟨hθ0, hθ1, hφ0, hφ1, by linarith⟩
    · rintro ⟨hθ0, hθ1, hφ0, hφ1, h⟩
      have hF : InF θ φ := ⟨h, hφ0, hθ1, hφ1⟩
      exact ⟨(regions θ φ).2 (Or.inl hF), hθ0, hθ1, hφ0, hφ1⟩
