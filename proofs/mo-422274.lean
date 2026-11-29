import OMAStatements.S_mo_422274
import Mathlib

open OMA.S_mo_422274 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_422274.main := by
  intro X inst sep A hc hn C d _ _
  have lub (P : Set X → Prop) (single : ∀ x ∈ A, P {x}) :
      IsLUB (distances A P) (diam A) := by
    constructor
    · rintro v ⟨B, hs, hb, _, _, rfl⟩
      simpa [union_eq_self_of_subset_right hs] using
        hausdorffDist_le_diam hn hc.isBounded hb (hc.isBounded.subset hs)
    · intro u hu
      apply diam_le_of_forall_dist_le_of_nonempty hn
      intro x hx y hy
      have doub : Doubling ({y} : Set X) := by
        refine ⟨1, ?_⟩
        intro p hp r hr
        have hpy : p = y := hp
        subst p
        have hmem : y ∈ closedBall y (2 * (r : ℝ)) := mem_closedBall_self (by positivity)
        simp [singleton_inter_of_mem hmem]
      have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hn
        (singleton_nonempty y) hc.isBounded (isCompact_singleton (x := y)).isBounded
      have hlo := infDist_le_hausdorffDist_of_mem hx hfin
      rw [infDist_singleton] at hlo
      exact hlo.trans (hu ⟨{y}, singleton_subset_iff.mpr hy, singleton_nonempty _,
        doub, single y hy, rfl⟩)
  refine ⟨lub _ (fun _ _ => trivial), lub _ ?_⟩
  intro x _ r hr hdiam
  simp only [diam_singleton] at hdiam
  exact False.elim (not_le_of_gt (show (0 : ℝ) < r from hr) hdiam)
