import OMAStatements.S_mo_513601
import Mathlib

-- Problem: MO 513601, the smallest symmetric group containing every group of order p^n.
-- Upstream: formal-conjectures statements/mo-513601.lean:0 (declaration OMA.S_mo_513601.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! In fact `f (p^n) = p^n` for every prime power `p^n ≥ 2`, so `N = 2` works.
* Upper bound (Cayley): the left regular action embeds `G` into `Perm G ≃* Perm (Fin (p^n))`.
* Lower bound: the cyclic group `Multiplicative (ZMod (p^n))` has an element of order `p^n`. If it
  embedded into `Perm (Fin m)` with `m < p^n`, the image `σ` would have order `p^n`; every cycle
  length of `σ` divides `p^n` and is at most `m < p^n`, so it divides `p^(n-1)`, and then
  `orderOf σ = lcm (cycle type)` divides `p^(n-1)`, a contradiction. -/

namespace MO513601Aux

open OMA.S_mo_513601

theorem mem_set (q : ℕ) (hq : 0 < q) (G : Type) [Group G] (hG : Nat.card G = q) :
    ∃ φ : G →* Equiv.Perm (Fin q), Function.Injective φ := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let e : G ≃ Fin q := Finite.equivFinOfCardEq hG
  refine ⟨(e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G G), ?_⟩
  intro g h hgh
  have h1 : (MulAction.toPermHom G G) g = (MulAction.toPermHom G G) h :=
    e.permCongrHom.injective hgh
  have h2 := congrArg (fun σ : Equiv.Perm G => σ 1) h1
  simpa using h2

theorem not_mem (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (m : ℕ) (hm : m < p ^ n) :
    ¬ (∀ (G : Type) [Group G], Nat.card G = p ^ n →
      ∃ φ : G →* Equiv.Perm (Fin m), Function.Injective φ) := by
  intro h
  haveI : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_congr (Multiplicative.toAdd), Nat.card_zmod]
  obtain ⟨φ, hφ⟩ := h (Multiplicative (ZMod (p ^ n))) hcard
  have hg : orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ n))) = p ^ n := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hσ : orderOf (φ (Multiplicative.ofAdd (1 : ZMod (p ^ n)))) = p ^ n := by
    rw [orderOf_injective φ hφ, hg]
  have hdvd : ∀ k ∈ (φ (Multiplicative.ofAdd (1 : ZMod (p ^ n)))).cycleType,
      k ∣ p ^ (n - 1) := by
    intro k hk
    have h1 : k ∣ p ^ n := hσ ▸ Equiv.Perm.dvd_of_mem_cycleType hk
    have h2 : k ≤ m := (Equiv.Perm.le_card_support_of_mem_cycleType hk).trans
      ((Finset.card_le_univ _).trans (by simp))
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
    have hjn : j < n := by
      by_contra hjn
      have hjn' : j = n := le_antisymm hj (not_lt.1 hjn)
      rw [hjn'] at h2
      omega
    exact pow_dvd_pow p (by omega)
  have hpd : p ^ n ∣ p ^ (n - 1) := by
    rw [← hσ, ← Equiv.Perm.lcm_cycleType]
    exact Multiset.lcm_dvd.2 hdvd
  have h4 := Nat.le_of_dvd (pow_pos hp.pos _) hpd
  have h3 : p ^ (n - 1) < p ^ n := pow_lt_pow_right₀ hp.one_lt (by omega)
  omega

theorem solve : ∃ N : ℕ, ∀ p n : ℕ, p.Prime → N ≤ p ^ n → f (p ^ n) = p ^ n := by
  refine ⟨2, fun p n hp hN => ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hN
    · exact h
  have hq : 0 < p ^ n := pow_pos hp.pos n
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le (fun G _ hG => by exact mem_set _ hq G hG)
  · refine le_csInf ⟨p ^ n, ?_⟩ ?_
    · simp only [Set.mem_setOf_eq]
      intro G _ hG
      exact mem_set _ hq G hG
    intro m hm
    by_contra hlt
    exact not_mem p n hp hn m (not_le.1 hlt) hm

end MO513601Aux

theorem OMA.solution : type_of% @OMA.S_mo_513601.main := MO513601Aux.solve
