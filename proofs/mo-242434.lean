import OMAStatements.S_mo_242434

open OMA.S_mo_242434 MeasureTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_242434.main := by
  classical
  intro Ω _ μ A k l d X Y hA hpos _ _ hi hspan i
  let a (j : Fin k) : Ω → ℝ := A.indicator fun _ => if j = i then 1 else 0
  have ha : Supported μ A a := by
    refine ⟨fun j => measurable_const.indicator hA, Filter.Eventually.of_forall ?_⟩
    intro x hx j
    simp [a, hx]
  have hxi (x : Ω) (hx : x ∈ A) : combination a X x = X i x := by
    simp [combination, a, hx, ite_smul]
  obtain ⟨b, hb, hab⟩ := hspan a ha
  have hrep : ∀ᵐ x ∂μ, x ∈ A → X i x = combination b Y x := by
    filter_upwards [hab] with x he hx
    simpa only [hxi x hx] using he hx
  refine ⟨b, hb, hrep, ?_⟩
  by_contra hn
  push_neg at hn
  have hcoeff (j : Fin l) : ∀ᵐ x ∂μ, x ∈ A → b j x = 0 := by
    rw [ae_iff]
    convert le_antisymm (hn j) bot_le using 2
    ext x
    simp
  have hcoeff' : ∀ᵐ x ∂μ, ∀ j, x ∈ A → b j x = 0 := ae_all_iff.mpr hcoeff
  have hzero : ∀ᵐ x ∂μ, x ∈ A → combination a X x = 0 := by
    filter_upwards [hab, hcoeff'] with x he hz hx
    rw [he hx]
    simp [combination, fun j => hz j hx]
  have hcontradiction : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [hi a ha hzero] with x hz hx
    have h := hz i
    simp [a, hx] at h
  have hnull : μ A = 0 := by simpa [ae_iff] using hcontradiction
  exact hpos.ne' hnull
