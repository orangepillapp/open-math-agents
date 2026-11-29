import OMAStatements.S_mo_238846
import Mathlib

open OMA.S_mo_238846

theorem OMA.solution : type_of% @OMA.S_mo_238846.main := by
  intro n k
  constructor
  · rintro ⟨f, hf⟩
    by_cases hn : n = 0
    · simp [hn]
    let r : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨h, _⟩ := hf (SimpleGraph.starGraph r) (SimpleGraph.isTree_starGraph r)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective h h.injective
  · intro hnk
    refine ⟨fun _ y => y, ?_⟩
    intro T hT
    let h : Fin n ↪ Fin k := Fin.castLEEmb hnk
    refine ⟨h, fun x y => ⟨?_, ?_⟩⟩
    · intro m
      cases m with
      | zero => exact ⟨x, rfl⟩
      | succ m => exact ⟨y, by rw [Function.iterate_succ_apply']⟩
    · refine ⟨1, fun m hm => ?_⟩
      cases m with
      | zero => omega
      | succ m => rw [Function.iterate_succ_apply']
