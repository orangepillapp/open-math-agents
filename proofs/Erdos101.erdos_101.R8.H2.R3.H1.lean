import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3

-- Credit: @Oceanswave
/-! Unit-circle inversion polar duality (`Erdos101.erdos_101.R8.H2.R3.H1`). -/

open EuclideanGeometry
open scoped Classical

private lemma sq_norm_pos_of_ne_zero {q : ℝ²} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  simpa using OMA.R_Erdos101_erdos_101_R8.sq_dist_pos (o := (0 : ℝ²)) hq

private lemma inv_involutive_origin {q : ℝ²} (hq : q ≠ 0) :
    let ι : ℝ² → ℝ² := fun x => ((x 0 ^ 2 + x 1 ^ 2)⁻¹) • x
    ι (ι q) = q := by
  intro ι
  have h := (OMA.R_Erdos101_erdos_101_R8.inversion_involutive (o := (0 : ℝ²)) hq).2
  simpa [ι] using h

private lemma inv_polar_iff {q u : ℝ²} (hq : q ≠ 0) :
    let p : ℝ² := ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q
    p 0 * u 0 + p 1 * u 1 = 1 ↔ q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
  intro p
  have hrne : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := (sq_norm_pos_of_ne_zero hq).ne'
  have hp0 : p 0 = q 0 / (q 0 ^ 2 + q 1 ^ 2) := by simp [p, div_eq_inv_mul]
  have hp1 : p 1 = q 1 / (q 0 ^ 2 + q 1 ^ 2) := by simp [p, div_eq_inv_mul]
  rw [hp0, hp1]
  constructor
  · intro h
    field_simp [hrne] at h
    linarith
  · intro h
    field_simp [hrne]
    linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H1 := by
  intro Sstar U h0 hle4 hU4
  let ι : ℝ² → ℝ² := fun q => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q
  have hinj : Set.InjOn ι (Sstar : Set ℝ²) := by
    intro q1 hq1 q2 hq2 heq
    have hq1ne : q1 ≠ 0 := fun h => h0 (h ▸ hq1)
    have hq2ne : q2 ≠ 0 := fun h => h0 (h ▸ hq2)
    have h1 : ι (ι q1) = q1 := inv_involutive_origin hq1ne
    have h2 : ι (ι q2) = q2 := inv_involutive_origin hq2ne
    rw [← h1, ← h2, heq]
  let P : Finset ℝ² := Sstar.image ι
  have hfilter_eq : ∀ u : ℝ²,
      P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) =
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image ι := by
    intro u
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hqS, rfl⟩, hp⟩
      have hqne : q ≠ 0 := fun h => h0 (h ▸ hqS)
      exact ⟨q, ⟨hqS, (inv_polar_iff hqne).mp hp⟩, rfl⟩
    · rintro ⟨q, ⟨hqS, hqC⟩, rfl⟩
      have hqne : q ≠ 0 := fun h => h0 (h ▸ hqS)
      exact ⟨⟨q, hqS, rfl⟩, (inv_polar_iff hqne).mpr hqC⟩
  have hfilter_card : ∀ u : ℝ²,
      (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    intro u
    rw [hfilter_eq u,
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ Sstar)))]
  refine ⟨P, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro u
    by_cases hu : u = 0
    · subst hu
      have hemp : P.filter (fun p => p 0 * (0 : ℝ²) 0 + p 1 * (0 : ℝ²) 1 = 1) = ∅ := by
        ext p; simp
      rw [hemp]; simp
    · rw [hfilter_card u]
      exact hle4 u hu
  · intro u hu
    rw [hfilter_card u]
    exact (hU4 u hu).2
