import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4
import Mathlib
namespace OMA.Blocks
open Finset
theorem free_shift {S U : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l)
    (hU : (fun x => x + c) '' U ⊆ S) : U.IsAPOfLengthFree l := by
  intro V hV hAP
  obtain ⟨a, d, hcard, hVeq⟩ := hAP
  apply hS ((fun x => x + c) '' V) ((Set.image_mono hV).trans hU)
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [ENat.card_image_of_injective _ _ (add_left_injective c)]
    exact hcard
  · rw [hVeq]
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩
theorem empty_free (l : ℕ∞) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree l := by
  intro T hT hAP
  obtain ⟨a, d, hcard, -⟩ := hAP
  have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
  rw [he] at hcard
  have h0 : (0 : ℕ∞) = l := by simpa using hcard
  rw [← h0]
  exact zero_le_one
theorem subadd (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k M ≤ Set.IsAPOfLengthFree.maxCard k (M + N) ∧
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  have hbdd : ∀ n : ℕ, BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 n)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    intro n
    refine ⟨n, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  constructor
  · unfold Set.IsAPOfLengthFree.maxCard
    apply csSup_le_csSup (hbdd _)
    · exact ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩
    · rintro _ ⟨U, hU, hfree, rfl⟩
      exact ⟨U, hU.trans (Finset.Icc_subset_Icc_right (by omega)), hfree, rfl⟩
  · obtain ⟨S, hSsub, hSfree, hScard⟩ := Nat.sSup_mem
      (s := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 (M + N))
        (_ : (S : Set ℕ).IsAPOfLengthFree k)})
      ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ (hbdd (M + N))
    have hr : Set.IsAPOfLengthFree.maxCard k (M + N) = S.card := hScard.symm
    rw [hr]
    set A := S.filter (fun x => x ≤ M) with hA
    set B := S.filter (fun x => ¬ x ≤ M) with hB
    have hsplit : A.card + B.card = S.card := card_filter_add_card_filter_not _
    have hAle : A.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
      unfold Set.IsAPOfLengthFree.maxCard
      refine le_csSup (hbdd M) ⟨A, ?_, ?_, rfl⟩
      · intro x hx
        obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
        have := mem_Icc.mp (hSsub hxS)
        exact mem_Icc.mpr ⟨this.1, hxM⟩
      · apply free_shift 0 hSfree
        rintro _ ⟨y, hy, rfl⟩
        exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hy)).1
    have hBle : B.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
      set B' := B.image (fun x => x - M) with hB'
      have hBprop : ∀ x ∈ B, x ∈ S ∧ M + 1 ≤ x ∧ x ≤ M + N := by
        intro x hx
        obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
        have := mem_Icc.mp (hSsub hxS)
        exact ⟨hxS, by omega, this.2⟩
      have hcard : B'.card = B.card := by
        refine card_image_of_injOn ?_
        intro x hx y hy hxy
        have := (hBprop x hx).2.1
        have := (hBprop y hy).2.1
        simp only at hxy
        omega
      rw [← hcard]
      unfold Set.IsAPOfLengthFree.maxCard
      refine le_csSup (hbdd N) ⟨B', ?_, ?_, rfl⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have := hBprop x hx
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · apply free_shift M hSfree
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hy)
        have := hBprop x hx
        have e : x - M + M = x := by omega
        simp only [e]
        exact mem_coe.mpr this.1
    omega
end OMA.Blocks
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4.H2 := by
  intro M
  change Set.IsAPOfLengthFree.maxCard 4 (3 * M) ≤ 3 * Set.IsAPOfLengthFree.maxCard 4 M
  have h1 := (OMA.Blocks.subadd 4 (M + M) M).2
  have h2 := (OMA.Blocks.subadd 4 M M).2
  have e : 3 * M = M + M + M := by ring
  rw [e]
  omega
