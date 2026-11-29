import OMAStatements.S_arxiv_2103_04577
import Mathlib

-- Problem: nonnegative matrices that are not similar to a nonnegative upper Hessenberg matrix,
-- in every dimension n ≥ 3 (arXiv 2103.04577, theorem of the abstract).
-- Upstream: statements/arxiv-2103.04577.lean (declaration OMA.S_arxiv_2103_04577.main)
-- Credit: @marcusbuffett
-- Proof: A = J - I (zero diagonal, ones elsewhere) has trace 0 and A^2 = (n-2) A + (n-1) I.
-- If A P = P H with P invertible, H nonnegative upper Hessenberg, then trace H = 0 forces a
-- zero diagonal, and H^2 = (n-2) H + (n-1) I. The (2,1) entry of H^2 vanishes, so H 1 0 = 0;
-- then the (1,1) entry of H^2 vanishes too, contradicting n - 1 > 0.

namespace OMA.P_arxiv_2103_04577

open Matrix OMA.S_arxiv_2103_04577

/-- The all-ones matrix minus the identity. -/
noncomputable def offOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

lemma offOnes_eq (n : ℕ) : offOnes n = Matrix.of (fun _ _ => (1 : ℝ)) - 1 := by
  ext i j
  by_cases h : i = j <;> simp [offOnes, Matrix.one_apply, h]

lemma ones_sq (n : ℕ) : (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.of (fun _ _ => (1 : ℝ)) = (n : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply]

lemma offOnes_sq (n : ℕ) :
    offOnes n * offOnes n = ((n : ℝ) - 2) • offOnes n + ((n : ℝ) - 1) • (1 : Matrix _ _ ℝ) := by
  rw [offOnes_eq]
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hJ : J * J = (n : ℝ) • J := ones_sq n
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hJ, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul]
  module

theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsNonneg A ∧ ¬ SimilarToNonnegHessenberg A := by
  intro n hn
  refine ⟨offOnes n, fun i j => by simp only [offOnes, Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
  rintro ⟨P, H, hP, hAP, hHn, hHh⟩
  have hH : H = P⁻¹ * offOnes n * P := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have htr : H.trace = 0 := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    rw [hH, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    simp [Matrix.trace, offOnes]
  have hdiag : ∀ i, H i i = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hHn j j)).mp htr i (Finset.mem_univ _)
    exact this
  have hsq : H * H = ((n : ℝ) - 2) • H + ((n : ℝ) - 1) • (1 : Matrix _ _ ℝ) := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have : H * H = P⁻¹ * (offOnes n * offOnes n) * P := by
      rw [hH]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [this, offOnes_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet, ← hH]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hk : ∀ k : Fin n, k = i0 ∨ k = i1 ∨ 2 ≤ (k : ℕ) := by
    intro k
    rcases k with ⟨k, hk⟩
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simp))
  have hlow : ∀ k : Fin n, 2 ≤ (k : ℕ) → H k i0 = 0 := fun k hk2 => hHh k i0 (by simp [i0]; omega)
  have h10 : H i1 i0 = 0 := by
    have e := congrFun (congrFun hsq i1) i0
    have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    have lhs : (H * H) i1 i0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases hk k with rfl | rfl | h2
      · simp [hdiag]
      · simp [hdiag]
      · simp [hlow k h2]
    rw [lhs] at e
    simp [hne] at e
    rcases e with h | h
    · exfalso
      have : (n : ℝ) = 2 := by linarith
      have : n = 2 := by exact_mod_cast this
      omega
    · exact h
  have e := congrFun (congrFun hsq i0) i0
  have lhs : (H * H) i0 i0 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hk k with rfl | rfl | h2
    · simp [hdiag]
    · simp [h10]
    · simp [hlow k h2]
  rw [lhs] at e
  simp [hdiag] at e
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end OMA.P_arxiv_2103_04577

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04577.main := by
  exact OMA.P_arxiv_2103_04577.main_proof
