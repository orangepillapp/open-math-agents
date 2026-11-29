import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R2
open Nat



namespace A

open Erdos142 Finset

lemma za {k : ℕ} {S : Set ℕ} (hS : S.IsAPOfLengthFree k) (M : ℕ) :
    {x | M + x ∈ S}.IsAPOfLengthFree k := by
  rintro T hT ⟨a, d, hc, ht⟩
  apply hS ((fun x : ℕ => M + x) '' T)
  · rintro _ ⟨x, hx, rfl⟩
    exact hT hx
  · refine ⟨M + a, d, ?_, ?_⟩
    · rw [ENat.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)]
      exact hc
    · rw [ht]
      ext x
      constructor
      · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp [add_assoc]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [add_assoc]⟩

lemma zb {k M : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 M)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k M := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨T, hT, _, rfl⟩
  simpa using card_le_card hT

lemma zc (k M q : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 (q * M))
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ q * r k M := by
  classical
  induction q generalizing S with
  | zero => simpa using card_le_card hS
  | succ q ih =>
    let L := S.filter (· ≤ q * M)
    let R := S.filter (fun x => ¬ x ≤ q * M)
    let U := (Icc 1 M).filter (fun x => q * M + x ∈ S)
    have hL : L.card ≤ q * r k M := by
      apply ih
      · intro x hx
        exact mem_Icc.2 ⟨(mem_Icc.1 (hS (mem_filter.1 hx).1)).1,
          (mem_filter.1 hx).2⟩
      · exact fun T hT => hf T (hT.trans (filter_subset _ _))
    have hU : U.card ≤ r k M := zb (filter_subset _ _)
      (fun T hT => za hf (q * M) T
        (fun x hx => (mem_filter.1 (hT hx)).2))
    have hRU : R.card ≤ U.card := by
      apply card_le_card_of_injOn (fun x => x - q * M)
      · intro x hx
        obtain ⟨hxS, hxM⟩ := mem_filter.1 hx
        have hxI := mem_Icc.1 (hS hxS)
        rw [succ_mul] at hxI
        change x - q * M ∈ U
        refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        simpa [add_sub_of_le (by omega : q * M ≤ x)] using hxS
      · intro x hx y hy hxy
        dsimp only at hxy
        have := (mem_filter.1 hx).2
        have := (mem_filter.1 hy).2
        omega
    have hcard : S.card = L.card + R.card :=
      (card_filter_add_card_filter_not (· ≤ q * M)).symm
    rw [succ_mul]
    omega

end A

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R2.H1 := by
  intro q M N hN
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact A.zc 4 M q S (hS.trans (Finset.Icc_subset_Icc_right hN)) hf
