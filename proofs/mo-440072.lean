import OMAStatements.S_mo_440072
import Mathlib

open Finset Matrix OMA.S_mo_440072

private lemma mulVec_eq_column_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    A *ᵥ x = ∑ j, x j • A.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_440072.main := by
  classical
  intro n m A
  constructor
  · intro h x hx hne
    by_contra! hle
    obtain ⟨s, hsub, _, hs⟩ :=
      exists_subsuperset_card_eq (subset_univ (columnSupport x)) hle (by simpa using A.rank_le_width)
    have hInd := linearIndepOn_finset_iff.mp (h s hs)
    have hout (j) (hj : j ∉ s) : x j = 0 := by
      by_contra hnon
      exact hj (hsub (by simpa [columnSupport] using hnon))
    have hz : ∑ j ∈ s, x j • A.col j = 0 := by
      rw [← hx, mulVec_eq_column_sum]
      exact sum_subset (subset_univ _) (fun j _ hj => by simp [hout j hj])
    apply hne
    funext j
    by_cases hj : j ∈ s
    · exact hInd x hz j hj
    · exact hout j hj
  · intro h s hs
    apply linearIndepOn_finset_iff.mpr
    intro f hf j hj
    let x : Fin m → ℝ := fun i => if i ∈ s then f i else 0
    have hx : A *ᵥ x = 0 := by
      rw [mulVec_eq_column_sum, ← hf]
      symm
      calc
        (∑ i ∈ s, f i • A.col i) = ∑ i ∈ s, x i • A.col i := by
          exact sum_congr rfl (fun i hi => by simp [x, hi])
        _ = ∑ i, x i • A.col i := sum_subset (subset_univ _)
          (fun i _ hi => by simp [x, hi])
    have hsub : columnSupport x ⊆ s := by
      intro i hi
      by_contra hnot
      simp [columnSupport, x, hnot] at hi
    have hzero : x = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hs ▸ card_le_card hsub)) (h x hx hn)
    have hentry := congrFun hzero j
    simpa [x, hj] using hentry
