import OMAStatements.S_mo_210236
import Mathlib

open OMA.S_mo_210236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210236.main) := by
  intro h
  let v (i : Fin 3) : ℝ := if i = 1 then 1 / 10 else 2 / 5
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hn (i : Fin 3) : 0 ≤ v i := by fin_cases i <;> norm_num [v]
  have hs : (∑ i, v i) ≤ 1 := by norm_num [v, Fin.sum_univ_three, h01, h12.symm]
  have hp (i j : Fin 3) : pairDenom v v i j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [pairDenom, v]
  have ht (i j k : Fin 3) : tripleDenom v v v i j k ≠ 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [tripleDenom, v]
  have hbad := h v v v (fun i => ⟨hn i, hn i, hn i⟩) hs hs hs
    (fun i j _ => ⟨hp i j, hp i j, hp i j⟩) (fun i j k _ _ _ => ht i j k)
  norm_num [pairSum, tripleSum, pairDenom, tripleDenom, v, Fin.sum_univ_three,
    h01, h02, h12, h01.symm, h02.symm, h12.symm] at hbad
