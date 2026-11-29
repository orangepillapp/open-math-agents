import OMAStatements.S_mo_307576
import Mathlib

open Finset OMA.S_mo_307576

theorem OMA.solution : type_of% @OMA.S_mo_307576.main := by
  constructor
  · intro n m b S hb
    let candidates : Finset (Finset (Fin n)) := univ.powerset.filter (·.card < b)
    have hn : candidates.Nonempty := ⟨∅, by simp [candidates, hb]⟩
    obtain ⟨u, hu, huMax⟩ := candidates.exists_max_image
      (fun v => (containedIndices S v).card) hn
    have huSmall : u.card < b := (mem_filter.mp hu).2
    have hus : (containedIndices S u).biUnion S ⊆ u := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    refine ⟨u, huSmall, (card_le_card hus).trans_lt huSmall, ?_⟩
    intro T hT
    have hTc : T.biUnion S ∈ candidates := by simp [candidates, hT]
    have hSub : T ⊆ containedIndices S (T.biUnion S) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    exact (card_le_card hSub).trans (huMax _ hTc)
  · intro n k E hn hE
    constructor
    · rintro ⟨C, hC, hCE⟩
      let F := C.powersetCard 2
      refine ⟨F, hCE, ?_, ?_⟩
      · simp [F, hC]
      · have hSub : F.biUnion id ⊆ C := by
          intro x hx
          obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
          exact (mem_powersetCard.mp he).1 hxe
        have h := card_le_card hSub
        omega
    · rintro ⟨F, hFE, hF, hU⟩
      obtain ⟨C, hUC, _, hC⟩ :=
        exists_subsuperset_card_eq (n := k) (t := (univ : Finset (Fin n)))
          (subset_univ (F.biUnion id)) (by omega) (by simpa using hn)
      refine ⟨C, hC, ?_⟩
      have hSub : F ⊆ C.powersetCard 2 := by
        intro e he
        refine mem_powersetCard.mpr ⟨?_, hE e (hFE he)⟩
        intro x hx
        exact hUC (mem_biUnion.mpr ⟨e, he, hx⟩)
      have hEq : F = C.powersetCard 2 := by
        exact eq_of_subset_of_card_le hSub (by simpa [card_powersetCard, hC] using hF)
      exact hEq ▸ hFE
