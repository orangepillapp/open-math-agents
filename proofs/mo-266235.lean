import OMAStatements.S_mo_266235
import Mathlib

-- Problem mo-266235: the stated inequality (the mean minimises the integral of ||f - y||^2 for functions with
-- values in an arbitrary complete normed space) is false.
-- Upstream: statements/mo-266235.lean (declaration OMA.S_mo_266235.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: X = {0, 1, 2} with the counting measure, Y = R x R with the maximum norm, and
-- f = (1, 0), (0, 1), (0, 0). The mean is (1/3, 1/3) and the three distances to it are 2/3, 2/3, 1/3, so the
-- left side is 4/9 + 4/9 + 1/9 = 1. For y = (1/2, 1/2) all three distances are 1/2, so the right side is 3/4.

open MeasureTheory

private def f0 : Fin 3 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1), (0, 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266235.main) := by
  intro h
  have h1 := h (Fin 3) (ℝ × ℝ) (Measure.count : Measure (Fin 3)) f0 Integrable.of_finite
    MemLp.of_discrete (((1 : ℝ) / 2), ((1 : ℝ) / 2))
  have hu : (Measure.count : Measure (Fin 3)).real Set.univ = 3 := by
    simp [measureReal_def, Measure.count_univ]
  rw [hu] at h1
  simp only [integral_count, Fin.sum_univ_three] at h1
  have e0 : f0 0 = ((1 : ℝ), (0 : ℝ)) := rfl
  have e1 : f0 1 = ((0 : ℝ), (1 : ℝ)) := rfl
  have e2 : f0 2 = ((0 : ℝ), (0 : ℝ)) := rfl
  rw [e0, e1, e2] at h1
  norm_num [Prod.norm_def, max_def] at h1
