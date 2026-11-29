import OMAStatements.S_mse_4325531

namespace RooNull

open MeasureTheory

/-- In a Lebesgue null subset of the real line every component is a single point. -/
private theorem comp_eq (A : Set ℝ) (hA : volume A = 0) (x : ℝ) (hx : x ∈ A) :
    connectedComponentIn A x = {x} := by
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨mem_connectedComponentIn hx, ?_⟩
  intro y hy
  by_contra hne
  have hpre : IsPreconnected (connectedComponentIn A x) := isPreconnected_connectedComponentIn
  have hxm : x ∈ connectedComponentIn A x := mem_connectedComponentIn hx
  have hsub : Set.Icc (min x y) (max x y) ⊆ A := by
    have h1 : Set.Icc (min x y) (max x y) ⊆ connectedComponentIn A x := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact hpre.Icc_subset hxm hy
      · rw [min_eq_right h, max_eq_left h]
        exact hpre.Icc_subset hy hxm
    exact h1.trans (connectedComponentIn_subset A x)
  have hlt : min x y < max x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact h
  have hvol : 0 < volume (Set.Icc (min x y) (max x y)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hle : volume (Set.Icc (min x y) (max x y)) ≤ volume A := measure_mono hsub
  rw [hA] at hle
  exact absurd hvol (not_lt.mpr hle)

end RooNull

theorem OMA.solution : type_of% @OMA.S_mse_4325531.main := by
  intro A hA
  have himg : connectedComponentIn A '' A = (fun x : ℝ => ({x} : Set ℝ)) '' A :=
    Set.image_congr (fun x hx => RooNull.comp_eq A hA x hx)
  rw [himg]
  constructor
  · intro h
    exact Set.countable_of_injective_of_countable_image (Set.singleton_injective.injOn) h
  · intro h
    exact h.image _
