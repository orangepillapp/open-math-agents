import OMAStatements.S_mo_365781
import Mathlib

open OMA.S_mo_365781 PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_365781.main := by
  intro R _
  classical
  constructor
  · intro h t ht
    by_contra hinf
    have hfin := h t hinf
    apply hinf
    apply hfin.subset
    intro p hp
    obtain ⟨U, hU, hu⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp ht p hp
    have hpU : p ∈ U := (show p ∈ U ∩ t by rw [hu]; rfl).1
    obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
      isTopologicalBasis_basic_opens.isOpen_iff.mp hU p hpU
    refine ⟨hp, f, (mem_basicOpen f p).mp hpf, ?_⟩
    intro q hqt hqp
    by_contra hqf
    have hq : q ∈ U ∩ t := ⟨hfU ((mem_basicOpen f q).mpr hqf), hqt⟩
    rw [hu] at hq
    exact hqp hq
  · intro h s _
    apply h
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro p ⟨hp, f, hfp, hf⟩
    refine ⟨basicOpen f, isOpen_basicOpen, Set.ext fun q => ?_⟩
    constructor
    · rintro ⟨hqf, hq⟩
      by_contra hqp
      exact (mem_basicOpen f q).mp hqf (hf q hq.1 hqp)
    · rintro rfl
      exact ⟨(mem_basicOpen f _).mpr hfp, hp, f, hfp, hf⟩
