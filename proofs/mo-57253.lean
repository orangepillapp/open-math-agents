import OMAStatements.S_mo_57253

open Polynomial Matrix
theorem OMA.solution : type_of% @OMA.S_mo_57253.main := by
  intro t d
  refine ⟨!![(-t-1-d)^2+d^2+1, -t-1, -t-1-d; -t-1, 2, 1; -t-1-d, 1, 1],
    .of_dotProduct_mulVec_pos ?_ fun x hx => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have key : star x ⬝ᵥ !![(-t-1-d)^2+d^2+1, -t-1, -t-1-d; -t-1, 2, 1; -t-1-d, 1, 1] *ᵥ x
        = (x 2 + (-t-1-d) * x 0 + x 1)^2 + (x 1 + d * x 0)^2 + x 0 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [key]
    by_contra h
    have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 2 + (-t-1-d) * x 0 + x 1), sq_nonneg (x 1 + d * x 0)]
    have a1 : x 1 = 0 := by rw [a0] at h; nlinarith [sq_nonneg (x 2 + (-t-1-d) * 0 + x 1)]
    have a2 : x 2 = 0 := by rw [a0, a1] at h; nlinarith
    exact hx (by ext i; fin_cases i <;> simp [a0, a1, a2])
  · rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, Fin.succAbove]
