import OMAStatements.S_mo_427267
import Mathlib

open Finset OMA.S_mo_427267

private lemma coverage {α : Type*} [DecidableEq α] (B U : Finset α) :
    (∑ D ∈ B.powerset, if Disjoint D U then (-1 : ℤ)^D.card else 0) =
      if B ⊆ U then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h : B.powerset.filter (fun D => Disjoint D U) = (B \ U).powerset := by
    ext
    simp [Finset.subset_sdiff]
  rw [h, Finset.sum_powerset_neg_one_pow_card]
  simp

private lemma avoiding {α : Type*} [DecidableEq α] (T : Finset (Finset α)) (D : Finset α) (r : ℕ) :
    (∑ C ∈ T.powersetCard r, if Disjoint D (C.biUnion id) then (-1 : ℤ)^D.card else 0) =
    (-1 : ℤ)^D.card * ((T.filter (fun R => Disjoint D R)).card.choose r : ℤ) := by
  rw [← Finset.sum_filter]
  have h : (T.powersetCard r).filter (fun C => Disjoint D (C.biUnion id)) =
      (T.filter (fun R => Disjoint D R)).powersetCard r := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.disjoint_biUnion_right, id_eq]
    simp only [Finset.subset_iff, Finset.mem_filter]
    aesop
  simp [h, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_427267.main := by
  intro m n k _
  let B := board m n
  let T := bars m n k
  let r := m*n/k
  change (((T.powersetCard r).filter (fun C => B ⊆ C.biUnion id)).card : ℤ) = _
  calc
    _ = ∑ C ∈ T.powersetCard r, (if B ⊆ C.biUnion id then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]; simp
    _ = ∑ C ∈ T.powersetCard r, ∑ D ∈ B.powerset,
          if Disjoint D (C.biUnion id) then (-1 : ℤ)^D.card else 0 := by
      simp_rw [coverage]
    _ = ∑ D ∈ B.powerset, ∑ C ∈ T.powersetCard r,
          if Disjoint D (C.biUnion id) then (-1 : ℤ)^D.card else 0 := Finset.sum_comm
    _ = _ := by simp_rw [avoiding]; rfl
