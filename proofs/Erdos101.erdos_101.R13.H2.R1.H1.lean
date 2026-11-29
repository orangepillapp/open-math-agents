import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R13.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R13.H2.R1
-- Credit: @futurum-dev
-- Source credit: the lemma polar_unique_of_two_pts is taken from the merged reduction file
-- Erdos101.erdos_101.R13 (imported transitively), by that file's author.

/-! Double counting gives the incidence sum 4 |Q|. For a fixed p, the stars (points of P other than p
on the polar line of q) over the q incident to p are pairwise disjoint 3-sets inside P minus p
(two points determine the polar point), which gives the degree cap; summing the cap gives pair
packing, and Cauchy-Schwarz gives the energy bound. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := by
  classical
  intro P Q h
  have h3 : ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 * Q.card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q)
      (fun p q => p 0 * q 0 + p 1 * q 1 = 1)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    rw [e, Finset.sum_congr rfl h]
    simp [mul_comm]
  have h2 : ∀ p ∈ P, 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card - 1 := by
    intro p hp
    have hd : ∀ q ∈ Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1),
        ((P.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p).card = 3 := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hq.2⟩), h q hq.1]
    have hdisj : ∀ q ∈ Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1),
        ∀ q' ∈ Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1), q ≠ q' →
        Disjoint ((P.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p)
          ((P.filter (fun x => x 0 * q' 0 + x 1 * q' 1 = 1)).erase p) := by
      intro q hq q' hq' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_erase, Finset.mem_filter] at hx hx'
      rw [Finset.mem_filter] at hq hq'
      exact hne (OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts (Ne.symm hx.1) hq.2 hx.2.2
        hq'.2 hx'.2.2)
    have hsub : (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).biUnion
        (fun q => (P.filter (fun x => x 0 * q 0 + x 1 * q 1 = 1)).erase p) ⊆ P.erase p := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨q, _, hx⟩ := hx
      rw [Finset.mem_erase, Finset.mem_filter] at hx
      exact Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hd, Finset.card_erase_of_mem hp] at hc
    simpa [mul_comm] using hc
  refine ⟨?_, h2, h3, ?_⟩
  · calc 12 * Q.card = ∑ p ∈ P, 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card := by
          rw [← Finset.mul_sum, h3]; ring
      _ ≤ ∑ _p ∈ P, (P.card - 1) := Finset.sum_le_sum h2
      _ = P.card * (P.card - 1) := by simp
  · have hcs := sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun p => (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card)
    rw [h3] at hcs
    calc 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
      _ ≤ _ := hcs
