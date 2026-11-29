import OMAStatements.S_mo_172292
import Mathlib

open OMA.S_mo_172292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172292.main) := by
  rintro ⟨a, ⟨h00, hrec⟩, hcong⟩
  have ha10 : a 1 0 = -(1 : ℚ) / 5 := by
    have he := hrec 1 0
    norm_num [h00] at he
    linarith
  have ha01 : a 0 1 = -(1 : ℚ) / 35 := by
    have he := hrec 0 1
    norm_num [ha10] at he
    linarith
  have ha20 : a 2 0 = -(1 : ℚ) / 35 := by
    have he := hrec 2 0
    norm_num [ha10, ha01] at he
    linarith
  have ha11 : a 1 1 = -(1 : ℚ) / 1925 := by
    have he := hrec 1 1
    norm_num [ha20, ha01] at he
    linarith
  have ha02 : a 0 2 = -(1 : ℚ) / 25025 := by
    have he := hrec 0 2
    norm_num [ha11] at he
    linarith
  have he := hcong 1 2 0 0 2 (by decide) (by decide) (by decide) (by decide)
  rw [ha20, ha02] at he
  have hfalse : ¬ ratCongruent 4 (-(1 : ℚ) / 35) (-(1 : ℚ) / 25025) := by
    unfold ratCongruent
    decide +kernel
  exact hfalse he
