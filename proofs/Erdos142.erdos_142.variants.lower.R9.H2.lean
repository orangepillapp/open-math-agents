import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  intro k hk a b hab
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨b, ?_⟩
    rintro m ⟨S, hS, -, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    have hk0 : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 0 < k)
    exact (Set.not_isAPOfLength_empty hk0 hAP).elim
  · rintro m ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hab), hfree, rfl⟩
