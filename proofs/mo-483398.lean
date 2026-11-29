import OMAStatements.S_mo_483398
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-!
Proof. Take `G = S₃ × (ℤ/2)^N`. It is nonabelian because `S₃` is, `|G| = 6 · 2^N ≥ N`, and
`g^6 = 1` for every `g` (since `|S₃| = 6` and `x^2 = 1` in `ℤ/2`), so `ord(g) ≤ 6`. As
`|G| ≥ 2`, `10 log₂ |G| ≥ 10 > 6`.
-/

namespace OMA.P_mo_483398

/-- `S₃ × (ℤ/2)^N`: nonabelian, every element has order dividing 6. -/
abbrev Fam (N : ℕ) : Type := Equiv.Perm (Fin 3) × (Fin N → Multiplicative (ZMod 2))

theorem perm_pow_six (σ : Equiv.Perm (Fin 3)) : σ ^ 6 = 1 := by
  have h : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    simp [Fintype.card_perm, Nat.factorial]
  rw [← h]
  exact pow_card_eq_one

theorem z2_pow_six : ∀ x : Multiplicative (ZMod 2), x ^ 6 = 1 := by decide

theorem pow_six (N : ℕ) (g : Fam N) : g ^ 6 = 1 := by
  obtain ⟨σ, f⟩ := g
  refine Prod.ext ?_ ?_
  · simpa using perm_pow_six σ
  · funext i
    simpa using z2_pow_six (f i)

theorem card_fam (N : ℕ) : Fintype.card (Fam N) = 6 * 2 ^ N := by
  simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, ZMod.card, Nat.factorial]

theorem solve (N : ℕ) : ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      N ≤ Fintype.card G ∧ (∃ a b : G, a * b ≠ b * a) ∧
        ∀ g : G, (orderOf g : ℝ) ≤ 10 * Real.logb 2 (Fintype.card G) := by
  refine ⟨Fam N, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [card_fam]
    have := Nat.lt_two_pow_self (n := N)
    omega
  · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), ?_⟩
    intro h
    have := congrArg Prod.fst h
    simp only [Prod.mk_mul_mk] at this
    exact absurd this (by decide)
  · intro g
    have h6 : orderOf g ≤ 6 := orderOf_le_of_pow_eq_one (by norm_num) (pow_six N g)
    have hcard : (2 : ℝ) ≤ (Fintype.card (Fam N) : ℝ) := by
      rw [card_fam]
      have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      exact_mod_cast (by omega : 2 ≤ 6 * 2 ^ N)
    have hlog : (1 : ℝ) ≤ Real.logb 2 (Fintype.card (Fam N)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using hcard
    have : (orderOf g : ℝ) ≤ 6 := by exact_mod_cast h6
    linarith

end OMA.P_mo_483398

theorem OMA.solution : type_of% @OMA.S_mo_483398.main := by
  intro N
  exact OMA.P_mo_483398.solve N
