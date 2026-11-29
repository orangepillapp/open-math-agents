import OMAStatements.S_mo_459359
import Mathlib

open OMA.S_mo_459359

namespace SphereQuadratics

/- Hopf construction for scalar multiplication of a complex vector.
See Eells and Yiu, Polynomial harmonic morphisms between Euclidean spheres. -/
private noncomputable def pairMap {k : ℕ} (x y : Src k) : Dst k :=
  (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i), fun i => 2 * x.1 * y.2 i)

private lemma bilinear (k : ℕ) : IsBilinearMap ℝ (@pairMap k) := by
  constructor <;> intros <;> apply Prod.ext
  case smul_left.fst c x y =>
    change inner ℝ (c • x.1) y.1 - (∑ i, inner ℝ (c • x.2 i) (y.2 i)) =
      c * (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i))
    simp only [real_inner_smul_left, mul_sub, Finset.mul_sum]
  case smul_right.fst c x y =>
    change inner ℝ x.1 (c • y.1) - (∑ i, inner ℝ (x.2 i) (c • y.2 i)) =
      c * (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i))
    simp only [real_inner_smul_right, mul_sub, Finset.mul_sum]
  all_goals first
    | solve | simp [pairMap, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, smul_eq_mul] <;> ring
    | solve | funext i; simp [pairMap, Complex.real_smul]; ring

private def squareSum {k : ℕ} (v : Fin k → ℂ) := ∑ i, Complex.normSq (v i)

private lemma diagMap {k : ℕ} (z : ℂ) (v : Fin k → ℂ) :
    pairMap (z,v) (z,v) = (Complex.normSq z - squareSum v, fun i => 2*z*v i) := by
  simp [pairMap, squareSum, real_inner_self_eq_norm_sq, Complex.sq_norm]

private lemma onto (k : ℕ) (hk : 0 < k) :
    (fun x : Src k => pairMap x x) '' sourceSphere k = targetSphere k := by
  have htwo : Complex.normSq 2 = 2 * 2 := by norm_num [Complex.normSq_apply]
  ext ⟨t,v⟩
  constructor
  · rintro ⟨⟨z,w⟩, hx, he⟩
    change Complex.normSq z + squareSum w = 1 at hx
    change pairMap (z,w) (z,w) = _ at he
    rw [diagMap] at he
    cases he
    change (_ - _) ^ 2 + (∑ i, Complex.normSq (2*z*w i)) = 1
    simp only [map_mul, htwo, ← Finset.mul_sum]
    change (_ - _) ^ 2 + (2*2*Complex.normSq z) * squareSum w = 1
    nlinarith [congrArg (fun s : ℝ => s^2) hx]
  · intro hy
    change t^2 + squareSum v = 1 at hy
    have hn : 0 ≤ squareSum v := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))
    by_cases ht : t = -1
    · subst t
      have hz : squareSum v = 0 := by linarith
      have hv : v = 0 := by
        funext i
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Complex.normSq_nonneg (v j))).mp hz i (Finset.mem_univ i))
      subst v
      let w : Fin k → ℂ := Pi.single ⟨0,hk⟩ 1
      have hw : squareSum w = 1 := by classical simp [squareSum, w, Pi.single_apply]
      refine ⟨(0,w), ?_, ?_⟩
      · change Complex.normSq 0 + squareSum w = 1
        simp [hw]
      · simp [diagMap, hw] <;> rfl
    · let a : ℝ := Real.sqrt ((1+t)/2)
      have htlo : -1 ≤ t := by nlinarith [sq_nonneg (t+1)]
      have ht' : 0 < (1+t)/2 := by rcases htlo.eq_or_lt with e | e <;> first | exact (ht e.symm).elim | linarith
      have ha : 0 < a := Real.sqrt_pos.2 ht'
      have ha2 : a^2 = (1+t)/2 := Real.sq_sqrt ht'.le
      let w : Fin k → ℂ := fun i => v i / (2*(a : ℂ))
      have hw : squareSum w = (1-t)/2 := by
        simp only [w,squareSum,Complex.normSq_div,map_mul, htwo,
          Complex.normSq_ofReal, ← Finset.sum_div]
        change squareSum v / (2*2*(a*a)) = _
        apply (div_eq_iff (by positivity)).2
        nlinarith [congrArg (fun s : ℝ => (1-t)*s) ha2]
      refine ⟨((a : ℂ),w), ?_, ?_⟩
      · change Complex.normSq (a : ℂ) + squareSum w = 1
        rw [Complex.normSq_ofReal, hw]
        nlinarith
      · change pairMap ((a : ℂ),w) ((a : ℂ),w) = _
        rw [diagMap]
        apply Prod.ext
        · simp [Complex.normSq_ofReal, hw]; nlinarith
        · funext i
          change 2*(a : ℂ)*(v i/(2*(a : ℂ))) = _
          have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
          field_simp

private lemma impossible (B : Src 0 →ₗ[ℝ] Src 0 →ₗ[ℝ] Dst 0)
    (h : (fun x => B x x) '' sourceSphere 0 = targetSphere 0) : False := by
  let g := fun z : ℂ => (B (z,0) (z,0)).1
  have hg : Continuous g := by
    change Continuous (fun z : ℂ => (B.toContinuousBilinearMap (z,0) (z,0)).1)
    fun_prop
  have hit (t : ℝ) (ht : t^2 = 1) :
      ∃ z ∈ Metric.sphere (0 : ℂ) 1, g z = t := by
    have hm : (t,0) ∈ targetSphere 0 := by simpa [targetSphere] using ht
    rw [← h] at hm
    obtain ⟨⟨z,v⟩, hz, hb⟩ := hm
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    have hz' : ‖z‖ ^ 2 = 1 := by simpa [sourceSphere, Complex.normSq_eq_norm_sq] using hz
    refine ⟨z, ?_, congrArg Prod.fst hb⟩
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg z]
  obtain ⟨a,ha,hga⟩ := hit (-1) (by norm_num)
  obtain ⟨b,hb,hgb⟩ := hit 1 (by norm_num)
  have hc := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 1
  obtain ⟨z,hz,hgz⟩ := hc.intermediate_value ha hb hg.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g a) (g b) by simp [hga,hgb])
  have hz' : (z,0) ∈ sourceSphere 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    simp [sourceSphere, Complex.normSq_eq_norm_sq, hz]
  have hm : B (z,0) (z,0) ∈ targetSphere 0 := h ▸ Set.mem_image_of_mem _ hz'
  change (B (z,0) (z,0)).1 = 0 at hgz
  change (B (z,0) (z,0)).1 ^ 2 + _ = 1 at hm
  rw [hgz] at hm
  simpa using hm

end SphereQuadratics

theorem OMA.solution : type_of% @OMA.S_mo_459359.main := by
  intro k
  constructor
  · rintro ⟨B,h⟩
    by_contra! hz
    obtain rfl : k = 0 := by omega
    exact SphereQuadratics.impossible B h
  · intro hk
    exact ⟨(SphereQuadratics.bilinear k).toLinearMap, SphereQuadratics.onto k hk⟩
