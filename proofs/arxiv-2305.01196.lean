import OMAStatements.S_arxiv_2305_01196

namespace OMA.P_arxiv_2305_01196
open OMA.S_arxiv_2305_01196

private theorem intertwine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ}
    {A B : Tuple m X} (S : X ≃L[ℂ] X)
    (h : ∀ i x, S (A (MvPolynomial.X i) x) = B (MvPolynomial.X i) (S x))
    (p : Poly m) : ∀ x, S (A p x) = B p (S x) := by
  induction p using MvPolynomial.induction_on with
  | C c => intro x; simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => intro x; simp [hp,hq]
  | mul_X p i hp => intro x; simp [ContinuousLinearMap.mul_apply,h,hp]

private theorem orbit_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m k : ℕ}
    (A : Tuple m X) (u : Fin k → X) (p : Fin k → Poly m) (q : Poly m) :
    A q (orbit A u p) = orbit A u (fun j => q * p j) := by
  simp [orbit,ContinuousLinearMap.mul_apply]

private theorem similar_of_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {m k : ℕ}
    {A B : Tuple m X} {u v : Fin k → X} (hu : DenseRange (orbit A u))
    (S : X ≃L[ℂ] X) (he : ∀ p, S (orbit A u p) = orbit B v p) : SimultaneouslySimilar A B := by
  refine ⟨S,fun i x => hu.induction_on x ?_ ?_⟩
  · exact isClosed_eq (S.continuous.comp (A _).continuous) ((B _).continuous.comp S.continuous)
  · intro p
    simp only [orbit_left,he]

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (m k : ℕ) (A B : Tuple m X) (u : Fin k → X), DenseRange (orbit A u) →
      (SimultaneouslySimilar A B ↔ ∃ v : Fin k → X, DenseRange (orbit B v) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p, ‖orbit A u p‖ ≤ c * ‖orbit B v p‖ ∧
          ‖orbit B v p‖ ≤ c * ‖orbit A u p‖) ∧
      (FiniteDimensional ℂ X → (SimultaneouslySimilar A B ↔ ∃ v : Fin k → X,
        DenseRange (orbit B v) ∧ (orbit A u).ker = (orbit B v).ker)) := by
  intro X _ _ _ m k A B u hu
  have forward {S : X ≃L[ℂ] X} (hs : ∀ i x, S (A (MvPolynomial.X i) x) = B (MvPolynomial.X i) (S x)) :
      ∀ p, S (orbit A u p) = orbit B (S ∘ u) p := by
    intro p
    simp [orbit,intertwine S hs, Function.comp_def]
  have hd {v : Fin k → X} (S : X ≃L[ℂ] X) (h : ∀ p, S (orbit A u p) = orbit B v p) :
      DenseRange (orbit B v) := by
    have he : S ∘ (orbit A u) = orbit B v := funext h
    rw [← he]
    exact S.surjective.denseRange.comp hu S.continuous
  constructor
  · constructor
    · rintro ⟨S,hs⟩
      let c := max 1 (max ‖S.toContinuousLinearMap‖ ‖S.symm.toContinuousLinearMap‖)
      have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hS : ‖S.toContinuousLinearMap‖ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
      have hT : ‖S.symm.toContinuousLinearMap‖ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨_,hd S (forward hs),c,hc,fun p => ?_⟩
      rw [← forward hs p]
      constructor
      · simpa using (S.symm.toContinuousLinearMap.le_opNorm (S (orbit A u p))).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      · exact (S.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    · rintro ⟨v,hv,c,_,h⟩
      let I := LinearEquiv.refl ℂ (Fin k → Poly m)
      let S := I.extend (orbit A u) (orbit B v) hu ⟨c,fun p => (h p).2⟩ hv ⟨c,fun p => (h p).1⟩
      apply similar_of_lift (v := v) hu S
      intro p
      exact I.extend_eq _ _ _ _ _ _ p
  · intro hfin
    letI := hfin
    constructor
    · rintro ⟨S,hs⟩
      refine ⟨_,hd S (forward hs),?_⟩
      ext p
      change orbit A u p = 0 ↔ orbit B (S ∘ u) p = 0
      rw [← forward hs p]
      simp
    · rintro ⟨v,hv,hk⟩
      have surj (L : (Fin k → Poly m) →ₗ[ℂ] X) (hl : DenseRange L) : Function.Surjective L := by
        intro x
        have h := hl x
        rw [show Set.range L = (L.range : Set X) from rfl, L.range.closed_of_finiteDimensional.closure_eq] at h
        exact h
      let LA := (orbit A u).quotKerEquivOfSurjective (surj _ hu)
      let LB := (orbit B v).quotKerEquivOfSurjective (surj _ hv)
      let Q := Submodule.quotEquivOfEq _ _ hk
      let S := (LA.symm.trans (Q.trans LB)).toContinuousLinearEquiv
      apply similar_of_lift (v := v) hu S
      intro p
      change LB (Q (LA.symm (orbit A u p))) = _
      simp [LA,LB,Q,LinearMap.quotKerEquivOfSurjective_symm_apply,LinearMap.quotKerEquivOfSurjective_apply_mk]

end OMA.P_arxiv_2305_01196

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01196.main := OMA.P_arxiv_2305_01196.main
