import OMAStatements.S_mo_144709
import Mathlib

open scoped BigOperators
open OMA.S_mo_144709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144709.main) := by
  intro h
  let G : SimpleGraph (Fin 4) :=
    ⟨fun u v => u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v,
      ⟨fun _ _ hu => ⟨hu.2.1, hu.1, hu.2.2.symm⟩⟩,
      ⟨fun _ hu => hu.2.2 rfl⟩⟩
  let f (i : Fin 4) : ℝ := if i = 0 then 2 else 1
  let w (_ : Fin 4) : ℝ := 1 / 4
  have hcard : ∀ s : Finset (Fin 4),
      (∀ i ∈ s, ∀ j ∈ s, ¬ (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)) → s.card ≤ 2 := by
    decide +kernel
  have hw : admissible G w := by
    refine ⟨fun _ => by norm_num [w], ?_, ?_⟩
    · norm_num [w, Fin.sum_univ_succ]
    · intro s hs
      have hcs : (s.card : ℝ) ≤ 2 := by exact_mod_cast hcard s hs
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      linarith
  have hval : (∑ i, f i * w i) = 5 / 4 := by
    norm_num [f, w, Fin.sum_univ_succ]
  have hpos (i : Fin 4) : 0 < f i := by
    dsimp [f]
    split <;> norm_num
  rcases h 4 (by decide) G f hpos with ⟨i, hi⟩ | ⟨i, j, hij, hj⟩
  · have hfi : f i ≤ 2 := by
      dsimp [f]
      split <;> norm_num
    have hle := hi w hw
    rw [hval] at hle
    linarith
  · change i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j at hij
    have hle := hj w hw
    rw [hval] at hle
    norm_num [f, hij.1, hij.2.1] at hle
