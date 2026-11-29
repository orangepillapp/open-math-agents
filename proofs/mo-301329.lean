import OMAStatements.S_mo_301329
import Mathlib

open OMA.S_mo_301329

theorem OMA.solution : type_of% @OMA.S_mo_301329.main := by
  intro n A t _ _ _ _ _ hdet x
  let M := realMatrix A
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hh : M.mulVecLin '' stdSimplex ℝ (Fin (n+1)) = convexHull ℝ (Set.range M.col) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    simp only [Function.comp_def, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  change x ∈ convexHull ℝ (Set.range M.col) ↔ M⁻¹.mulVec x ∈ stdSimplex ℝ (Fin (n+1))
  rw [← hh]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit,
      Matrix.one_mulVec] using hw
  · intro hw
    refine ⟨_, hw, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
      Matrix.one_mulVec]
