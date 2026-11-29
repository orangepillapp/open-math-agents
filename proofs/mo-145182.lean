import OMAStatements.S_mo_145182

open OMA.S_mo_145182

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_145182.main := by
  classical
  intro R instRing instTop instRingTop h I x
  obtain ⟨U, hU, detects⟩ := h
  constructor
  · intro hsum
    have witnesses (i : I) : ∃ a : R, a * x i ∈ U → x i = 0 := by
      by_cases hi : x i = 0
      · exact ⟨0, fun _ => hi⟩
      · have h := mt (detects (x i)) hi
        push Not at h
        obtain ⟨a, ha⟩ := h
        exact ⟨a, fun hmem => (ha hmem).elim⟩
    choose a ha using witnesses
    have he : ∀ᶠ i in cofinite, a i * x i ∈ U := (hsum a).tendsto_cofinite_zero hU
    exact (he.mono ha : ∀ᶠ i in cofinite, x i = 0)
  · intro h a
    apply summable_of_hasFiniteSupport
    apply h.subset
    intro i hi hx
    exact hi (by simp [hx])
