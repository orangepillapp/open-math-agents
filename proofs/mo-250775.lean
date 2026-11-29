import OMAStatements.S_mo_250775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250775.main := by
  classical
  intro R _ hj
  have detect (x : R) (hx : ∀ m : MaximalSpectrum R, x ∈ m.asIdeal) : x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hj, ← Ideal.jacobson_bot]
    exact Submodule.mem_sInf.mpr (fun J hJ => hx ⟨J, hJ.2⟩)
  constructor
  · intro compact
    -- A nonzero element in all principal ideals generated outside m must vanish
    -- at every other maximal ideal. Finite intersections contain the product.
    have separate (m : MaximalSpectrum R) :
        ∃ y : R, y ∉ m.asIdeal ∧ ∀ j : MaximalSpectrum R, j ≠ m → y ∈ j.asIdeal := by
      let T := m.asIdeal.primeCompl
      let I : T → Ideal R := fun z => Ideal.span {(z : R)}
      have hn : iInf I ≠ ⊥ := by
        intro h
        obtain ⟨s, hs⟩ := compact T I (fun z => Submodule.fg_span_singleton _) h
        let u : T := ∏ z ∈ s, z
        have hu : (u : R) ∈ s.inf I := by
          apply Submodule.mem_finsetInf.mpr
          intro i hi
          apply Ideal.mem_span_singleton.mpr
          change (i : R) ∣ T.subtype (∏ z ∈ s, z)
          rw [map_prod]
          exact Finset.dvd_prod_of_mem _ hi
        have hz := Ideal.mem_bot.mp (hs ▸ hu)
        exact u.property (hz ▸ m.asIdeal.zero_mem)
      obtain ⟨y, hy, hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      have hother (j : MaximalSpectrum R) (hjm : j ≠ m) : y ∈ j.asIdeal := by
        have hle : ¬ j.asIdeal ≤ m.asIdeal := fun hh =>
          hjm (MaximalSpectrum.ext (j.isMaximal.eq_of_le m.isMaximal.ne_top hh))
        obtain ⟨x, hxj, hxm⟩ := Set.not_subset.mp hle
        have hyx := ((Submodule.mem_iInf I).mp hy) (⟨x,hxm⟩ : T)
        exact (Ideal.span_singleton_le_iff_mem j.asIdeal).mpr hxj hyx
      refine ⟨y, fun hym => hny (detect y (fun j => ?_)), hother⟩
      by_cases h : j = m
      · simpa [h] using hym
      · exact hother j h
    choose y hy hother using separate
    have hg : Ideal.span (Set.range y) = ⊤ := by
      by_contra hn
      obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hn
      let m : MaximalSpectrum R := ⟨J,hJ⟩
      exact hy m (hle (Ideal.subset_span (Set.mem_range_self m)))
    have h1 : (1 : R) ∈ Submodule.span R (Set.range y) := (Ideal.eq_top_iff_one _).mp hg
    obtain ⟨s, hs, h1s⟩ := Submodule.mem_span_finite_of_mem_span h1
    choose index hindex using fun z : s => hs z.property
    have finiteMax : Function.Surjective index := by
      intro m
      by_contra! hm
      have hle : Submodule.span R (s : Set R) ≤ m.asIdeal := by
        apply Submodule.span_le.mpr
        intro z hz
        let v : s := ⟨z,hz⟩
        change (v : R) ∈ m.asIdeal
        rw [← hindex v]
        exact hother (index v) m (Ne.symm (hm v))
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (hle h1s))
    let _ : Finite (MaximalSpectrum R) := Finite.of_surjective index finiteMax
    let φ : R →+* (∀ m : MaximalSpectrum R, R ⧸ m.asIdeal) :=
      RingHom.pi fun m => Ideal.Quotient.mk m.asIdeal
    have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun x hx =>
      detect x fun m => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx m)
    have sur : Function.Surjective φ := by
      intro x
      obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := MaximalSpectrum.asIdeal)
        (fun _ _ h => MaximalSpectrum.isCoprime_of_ne h) x
      exact ⟨r, funext hr⟩
    letI (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := @Ideal.Quotient.field _ _ _ m.isMaximal
    exact (RingEquiv.ofBijective φ ⟨inj,sur⟩).symm.isArtinianRing
  · intro h ι I _ hi
    let _ : IsArtinianRing R := h
    obtain ⟨s, hs⟩ := Finset.exists_inf_le I
    exact ⟨s, le_bot_iff.mp (hi ▸ le_iInf hs)⟩
