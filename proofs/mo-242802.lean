import OMAStatements.S_mo_242802
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_242802.main := by
  intro n hn ⟨c, hc, h⟩
  have hA : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) *ᵥ v) ≤ 0 := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm : ∀ v : Fin 2 → ℝ, c ^ 2 * (((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) ⬝ᵥ ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) ≤
      c ^ 2 * (v ⬝ᵥ v) := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have key := h 2 (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) hA c hc.le hnorm ![1, 0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · simp [OMA.S_mo_242802.truncExp, Finset.sum_range_succ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at key
    nlinarith [sq_nonneg c, sq_pos_of_pos hc]
  · simp [OMA.S_mo_242802.truncExp, Finset.sum_range_succ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sq] at key
    nlinarith [sq_nonneg c, sq_pos_of_pos hc, pow_pos hc 4]
