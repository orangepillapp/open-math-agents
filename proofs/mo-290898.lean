import OMAStatements.S_mo_290898
import Mathlib

open OMA.S_mo_290898

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290898.main) := by
  intro h
  have hentry : ∀ i j : Fin 1, |(0 : Mat 1) i j| ≤ bound 1 := by
    intro i j
    norm_num [bound]
  have heigen : eigenvalueBound (0 : Mat 1) 0 := by
    intro x
    simp
  obtain ⟨σ, _, u, v, hrank, _⟩ :=
    h 1 1 0 0 (by decide) (by decide) 0 (by simp [Matrix.IsSymm]) (by simp) hentry heigen
  have hdet : (select (0 : Mat 1) hentry σ u v).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change (σ ⟨0, hentry 0 0⟩).val u v ≠ 0
    rcases (σ ⟨0, hentry 0 0⟩).property u v with heq | heq <;> rw [heq] <;> decide
  have hfull := Matrix.rank_of_det_ne_zero hdet
  simp at hfull
  omega
