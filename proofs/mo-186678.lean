import OMAStatements.S_mo_186678
import Mathlib

open OMA.S_mo_186678

theorem OMA.solution : type_of% @OMA.S_mo_186678.main := by
  intro m n C _ d
  apply Convex.quasiconvexOn_of_convex_le convex_univ
  intro t y hy z hz a b ha hb hab
  change value C d (a • y + b • z) ≤ t
  unfold value
  apply sSup_le
  rintro _ ⟨x, ⟨hx, hxsum, hcost⟩, rfl⟩
  have hrow (i : Fin m) :
      a * rowMin C y i + b * rowMin C z i ≤ rowMin C (a • y + b • z) i := by
    apply Finset.le_inf'
    intro j hj
    have h₁ := Finset.inf'_le (fun j => C i j - y j) hj
    have h₂ := Finset.inf'_le (fun j => C i j - z j) hj
    change a * rowMin C y i + b * rowMin C z i ≤ C i j - (a * y j + b * z j)
    change rowMin C y i ≤ C i j - y j at h₁
    change rowMin C z i ≤ C i j - z j at h₂
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
      congrArg (fun r : ℝ => r * C i j) hab]
  have weighted :
      a * (∑ i, x i * rowMin C y i) + b * (∑ i, x i * rowMin C z i) ≤ d := by
    apply le_trans _ hcost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = x i * (a * rowMin C y i + b * rowMin C z i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow i) (hx i)
  by_cases h : (∑ i, x i * rowMin C y i) ≤ d
  · exact (le_sSup ⟨x, ⟨hx, hxsum, h⟩, rfl⟩ : _ ≤ value C d y).trans hy
  · have h' : (∑ i, x i * rowMin C z i) ≤ d := by
      by_contra! hz'
      have hy' := lt_of_not_ge h
      by_cases ha' : a = 0
      · subst a
        have hb1 : b = 1 := by linarith
        exact (not_le.mpr hz') (by simpa [hb1] using weighted)
      · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) (sub_pos.mpr hy'),
          mul_nonneg hb (sub_nonneg.mpr hz'.le), congrArg (fun r : ℝ => r * d) hab]
    exact (le_sSup ⟨x, ⟨hx, hxsum, h'⟩, rfl⟩ : _ ≤ value C d z).trans hz
