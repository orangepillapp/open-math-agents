import OMAStatements.S_mo_490545
import Mathlib

/-!
# At most `(n)_k / n` circular permutations without a common window of size `k`

A window of size `k ≤ n` of a permutation is an injective map `Fin k → ZMod n`, and there are
`n.descFactorial k` such maps. The `n * |F|` windows `window k σ i` with `σ ∈ F` are pairwise
different: for different permutations by the hypothesis, and for one permutation because the
first entry `σ i` determines `i` (here `k ≥ 1` is used).
-/

open OMA.S_mo_490545

theorem OMA.solution : type_of% @OMA.S_mo_490545.main := by
  intro n k hk hkn F hF
  have hn0 : NeZero n := ⟨by omega⟩
  have hwin : ∀ (σ : Equiv.Perm (ZMod n)) (i : ZMod n), Function.Injective (window k σ i) := by
    intro σ i a b hab
    have h1 : i + (((a : ℕ) : ℕ) : ZMod n) = i + (((b : ℕ) : ℕ) : ZMod n) := σ.injective hab
    have h2 : (((a : ℕ) : ℕ) : ZMod n) = (((b : ℕ) : ℕ) : ZMod n) := add_left_cancel h1
    have h3 := (ZMod.natCast_eq_natCast_iff' (a : ℕ) (b : ℕ) n).mp h2
    have ha := a.isLt
    have hb := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact Fin.ext h3
  have hcard : (F ×ˢ (Finset.univ : Finset (ZMod n))).card ≤ Fintype.card (Fin k ↪ ZMod n) := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn
      (fun p => (⟨window k p.1 p.2, hwin p.1 p.2⟩ : Fin k ↪ ZMod n))
    · intro p _
      exact Finset.mem_univ _
    · rintro ⟨σ, i⟩ hp ⟨τ, j⟩ hq heq
      have hσ := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
      have hτ := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
      have hw : window k σ i = window k τ j :=
        congrArg (fun e : Fin k ↪ ZMod n => (e : Fin k → ZMod n)) heq
      by_cases hστ : σ = τ
      · subst hστ
        have h0 : σ (i + (((0 : ℕ) : ℕ) : ZMod n)) = σ (j + (((0 : ℕ) : ℕ) : ZMod n)) :=
          congrFun hw ⟨0, by omega⟩
        have h1 := σ.injective h0
        simp at h1
        rw [h1]
      · exact absurd hw (hF σ hσ τ hτ hστ i j)
  rw [Finset.card_product, Finset.card_univ, ZMod.card, Fintype.card_embedding_eq,
    Fintype.card_fin, ZMod.card] at hcard
  rw [mul_comm]
  exact hcard
