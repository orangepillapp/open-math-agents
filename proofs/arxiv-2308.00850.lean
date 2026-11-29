import OMAStatements.S_arxiv_2308_00850
import Mathlib

-- Disproof of the conjecture of arXiv 2308.00850 (Dvořáková, Hendrychová, Pelantová):
-- pseudopalindromic prefixes of binary generalized pseudostandard sequences need not have a
-- string attractor of size at most four.
--
-- Counterexample: the directive bi-sequence starting with
--   Δ = 0 0 1 1 1 0 …,  Θ = R R R E E R …
-- gives w_1 = 0, w_2 = 00, w_3 = 00100, w_4 = 0010011011, w_5 = 0010011011100010011011 and
--   w_6 = 001001101110001001101100100011101100100   (39 letters).
-- The five factors 10111, 00010, 0110110, 01000, 11101 each occur exactly once in w_6, at
-- positions 6..10, 11..15, 16..22, 23..27, 28..32. These ranges are pairwise disjoint, so every
-- string attractor of w_6 has at least five elements.
--
-- The closure step is computed as w^θ = v x θ(v) where w = v x and x is the longest
-- θ-palindromic suffix of w; the lemma closure_spec proves this word is the shortest
-- θ-palindrome with prefix w, for every w.

namespace OMA.Disproof_arxiv_2308_00850

open OMA.S_arxiv_2308_00850

theorem anti_append (θ : Bool) (a b : List Bool) :
    anti θ (a ++ b) = anti θ b ++ anti θ a := by
  cases θ <;> simp [anti]

theorem anti_anti (θ : Bool) (a : List Bool) : anti θ (anti θ a) = a := by
  cases θ <;> simp [anti, List.map_reverse, Function.comp_def]

theorem length_anti (θ : Bool) (a : List Bool) : (anti θ a).length = a.length := by
  cases θ <;> simp [anti]

/-- If a `θ`-palindrome is `u ++ s` with `s` no longer than `u`, then the suffix of `u` after
its first `|s|` letters is a `θ`-palindrome. -/
theorem drop_fixed (θ : Bool) (u s : List Bool) (hs : s.length ≤ u.length)
    (h : anti θ (u ++ s) = u ++ s) : anti θ (u.drop s.length) = u.drop s.length := by
  have hu : u = u.take s.length ++ u.drop s.length := (List.take_append_drop _ _).symm
  rw [hu, anti_append, anti_append] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_inj h (by simp [length_anti]; omega)
  have h2 := List.append_inj h1.2 (by simp [length_anti])
  exact h2.1

/-- Index of the longest `θ`-palindromic suffix of `u`. -/
def cut (θ : Bool) (u : List Bool) : ℕ :=
  ((List.range (u.length + 1)).find? (fun i => anti θ (u.drop i) == u.drop i)).getD u.length

theorem cut_spec (θ : Bool) (u : List Bool) :
    cut θ u ≤ u.length ∧ anti θ (u.drop (cut θ u)) = u.drop (cut θ u) ∧
      ∀ j, j < cut θ u → anti θ (u.drop j) ≠ u.drop j := by
  unfold cut
  cases hf : (List.range (u.length + 1)).find? (fun i => anti θ (u.drop i) == u.drop i) with
  | none =>
    rw [List.find?_range_eq_none] at hf
    have := hf u.length (by omega)
    simp [anti] at this
  | some i =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [Option.getD_some]
    refine ⟨by simp at h2; omega, by simpa using h1, fun j hj => ?_⟩
    have := h3 j hj
    simpa using this

/-- The closure step `v x θ(v)`. -/
def clos (θ : Bool) (u : List Bool) : List Bool := u ++ anti θ (u.take (cut θ u))

theorem closure_spec (θ : Bool) (u : List Bool) : IsClosure θ u (clos θ u) := by
  obtain ⟨hc, hfix, hmin⟩ := cut_spec θ u
  refine ⟨List.prefix_append _ _, ?_, ?_⟩
  · have hu : anti θ u = u.drop (cut θ u) ++ anti θ (u.take (cut θ u)) := by
      conv_lhs => rw [← List.take_append_drop (cut θ u) u]
      rw [anti_append, hfix]
    unfold clos
    rw [anti_append, anti_anti, hu, ← List.append_assoc, List.take_append_drop]
  · intro q hq hqf
    obtain ⟨s, rfl⟩ := hq
    have hlen : (clos θ u).length = u.length + cut θ u := by
      simp [clos, length_anti]; omega
    rw [hlen, List.length_append]
    by_contra hlt
    have hs : s.length < cut θ u := by omega
    exact hmin s.length hs (drop_fixed θ u s (by omega) hqf)

def Δ0 (n : ℕ) : Bool := [false, false, true, true, true, false].getD n false

def Θ0 (n : ℕ) : Bool := [true, true, true, false, false, true].getD n true

def ws : ℕ → List Bool
  | 0 => []
  | n + 1 => clos (Θ0 n) (ws n ++ [Δ0 n])

theorem ws_prefixes : IsPseudostandardPrefixes Δ0 Θ0 ws :=
  ⟨rfl, fun n => closure_spec (Θ0 n) (ws n ++ [Δ0 n])⟩

def W : List Bool :=
  [false, false, true, false, false, true, true, false, true, true, true, false, false, false,
    true, false, false, true, true, false, true, true, false, false, true, false, false, false,
    true, true, true, false, true, true, false, false, true, false, false]

theorem ws_six : ws 6 = W := by decide +kernel

theorem W_length : W.length = 39 := by decide

/-- Each listed factor occurs in `W` only at the listed position. -/
theorem uniq (k : Fin 5) : ∀ i' : Fin 40,
    i'.val + (![5, 5, 7, 5, 5] k) ≤ 39 →
      (W.drop i'.val).take (![5, 5, 7, 5, 5] k) =
        (W.drop (![6, 11, 16, 23, 28] k)).take (![5, 5, 7, 5, 5] k) →
      i'.val = ![6, 11, 16, 23, 28] k := by
  revert k
  decide +kernel

theorem hit (Γ : Finset ℕ) (hA : IsStringAttractor W Γ) (k : Fin 5) :
    ∃ γ ∈ Γ, ![6, 11, 16, 23, 28] k ≤ γ ∧ γ < ![6, 11, 16, 23, 28] k + ![5, 5, 7, 5, 5] k := by
  set i := ![6, 11, 16, 23, 28] k with hi
  set len := ![5, 5, 7, 5, 5] k with hlen
  have hpos : 0 < len ∧ i + len ≤ 39 := by
    rw [hi, hlen]; fin_cases k <;> simp
  obtain ⟨i', γ, hγ, h1, h2, h3, h4⟩ := hA.2 i (i + len) (by omega) (by rw [W_length]; omega)
  simp only [Nat.add_sub_cancel_left] at h1 h2 h4
  rw [W_length] at h1
  have := uniq k ⟨i', by omega⟩ h1 h2
  simp only at this
  subst this
  exact ⟨γ, hγ, h3, h4⟩

end OMA.Disproof_arxiv_2308_00850

open OMA.Disproof_arxiv_2308_00850 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_00850.main) := by
  intro h
  obtain ⟨Γ, hcard, hA⟩ := h Δ0 Θ0 ws ws_prefixes 6
  rw [ws_six] at hA
  choose f hfΓ hlo hhi using hit Γ hA
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 5)) := by
    intro a _ b _ hab
    have ha1 := hlo a
    have ha2 := hhi a
    have hb1 := hlo b
    have hb2 := hhi b
    rw [hab] at ha1 ha2
    fin_cases a <;> fin_cases b <;> simp at ha1 ha2 hb1 hb2 ⊢ <;> omega
  have := Finset.card_le_card_of_injOn f (fun a _ => hfΓ a) hinj
  simp at this
  omega
