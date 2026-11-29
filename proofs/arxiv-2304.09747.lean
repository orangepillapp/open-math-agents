import OMAStatements.S_arxiv_2304_09747

/-!
Proof of Theorem 3.7 (1)–(3) of arXiv:2304.09747, following the paper.

All three conditions are equivalent to `S` being closed under every inner automorphism
(`Closed`). For (1): if `Q \ S` is a subquandle and `z ∉ S`, `q ∈ S`, then `z ◃ q ∉ S` would give
`q = z ◃⁻¹ (z ◃ q) ∉ S`, so each generator of `Inn(Q)` and its inverse map `S` into `S`; this
passes to the generated subgroup by closure induction. Conversely, if `S` is closed and
`x, y ∉ S`, then `x ◃ y ∈ S` would give `y = (act x)⁻¹ (x ◃ y) ∈ S`, and similarly for `◃⁻¹`.
-/
namespace OMA.P_arxiv_2304_09747

open OMA.S_arxiv_2304_09747

universe u

variable {Q : Type u} [Quandle Q]

/-- `S` is mapped into itself by every inner automorphism. -/
def Closed (S : Set Q) : Prop := ∀ σ ∈ Inn Q, ∀ q ∈ S, σ q ∈ S

theorem act'_mem_inn (z : Q) : Rack.act' z ∈ Inn Q :=
  Subgroup.subset_closure ⟨z, rfl⟩

theorem inv_apply_act' (z q : Q) : (Rack.act' z)⁻¹ q = Rack.invAct z q := rfl

theorem closed_iff_orbits (S : Set Q) :
    Closed S ↔ S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x} := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, 1, (Inn Q).one_mem, rfl⟩
    · rintro ⟨q, hq, σ, hσ, rfl⟩
      exact h σ hσ q hq
  · intro h σ hσ q hq
    rw [h]
    exact ⟨q, hq, σ, hσ, rfl⟩

theorem closed_iff_fixed (S : Set Q) : Closed S ↔ ∀ σ ∈ Inn Q, σ '' S = S := by
  constructor
  · intro h σ hσ
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact h σ hσ q hq
    · intro q hq
      refine ⟨σ⁻¹ q, h σ⁻¹ ((Inn Q).inv_mem hσ) q hq, ?_⟩
      simp
  · intro h σ hσ q hq
    rw [← h σ hσ]
    exact ⟨q, hq, rfl⟩

theorem closed_of_compl (S : Set Q) (hS : IsSubquandle S) (hc : IsSubquandle Sᶜ) : Closed S := by
  intro σ hσ
  suffices H : ∀ q ∈ S, σ q ∈ S ∧ σ⁻¹ q ∈ S from fun q hq => (H q hq).1
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    intro q hq
    rw [inv_apply_act', Rack.act'_apply]
    by_cases hz : z ∈ S
    · exact hS z hz q hq
    · constructor
      · by_contra h1
        have := (hc z hz _ h1).2
        rw [Rack.left_inv] at this
        exact this hq
      · by_contra h1
        have := (hc z hz _ h1).1
        rw [Rack.right_inv] at this
        exact this hq
  | one => intro q hq; simpa using hq
  | mul x y _ _ hx hy =>
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mul_apply]
      exact (hx _ (hy q hq).1).1
    · rw [mul_inv_rev, Equiv.Perm.mul_apply]
      exact (hy _ (hx q hq).2).2
  | inv x _ hx =>
    intro q hq
    rw [inv_inv]
    exact ⟨(hx q hq).2, (hx q hq).1⟩

theorem compl_of_closed (S : Set Q) (h : Closed S) : IsSubquandle Sᶜ := by
  intro x _ y hy
  constructor
  · intro h1
    apply hy
    have := h _ ((Inn Q).inv_mem (act'_mem_inn x)) _ h1
    rwa [inv_apply_act', Rack.left_inv] at this
  · intro h1
    apply hy
    have := h _ (act'_mem_inn x) _ h1
    rwa [Rack.act'_apply, Rack.right_inv] at this

theorem final :
    ∀ (Q : Type u) [Quandle Q] (S : Set Q), IsSubquandle S →
      (IsSubquandle Sᶜ ↔ S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x}) ∧
      (S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x} ↔ ∀ σ ∈ Inn Q, σ '' S = S) := by
  intro Q _ S hS
  rw [← closed_iff_orbits, ← closed_iff_fixed]
  exact ⟨⟨closed_of_compl S hS, compl_of_closed S⟩, Iff.rfl⟩

end OMA.P_arxiv_2304_09747

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_09747.main := OMA.P_arxiv_2304_09747.final
