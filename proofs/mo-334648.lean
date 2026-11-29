import OMAStatements.S_mo_334648
import Mathlib.Data.Fin.VecNotation

/-!
Disproof. The Wagner graph (Möbius ladder on 8 vertices) is prismatic: its two 4-circuits
`0-1-5-4` and `2-3-7-6` are joined by the matching `1-2, 4-3, 5-6, 0-7`. In the normal form of
the statement this is `prism 4 σ` with `σ = (0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1)`. It has no triangle,
and ten of its twelve edges pairwise share a vertex or touch a common edge, so a strong edge
colouring needs at least 10 > 8 colours (in fact its strong chromatic index is 10).
-/

namespace OMA.P_mo_334648

open OMA.S_mo_334648

abbrev V : Type := Fin 4 ⊕ Fin 4

/-- The matching `σ = (0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1)`; `prism 4 σW` is the Wagner graph. -/
def σW : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

/-- Boolean adjacency of the Wagner graph. -/
def wadj : V → V → Bool
  | Sum.inl i, Sum.inl j => decide (i ≠ j ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))
  | Sum.inr i, Sum.inr j => decide (i ≠ j ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))
  | Sum.inl i, Sum.inr j => decide (![2, 0, 3, 1] i = j)
  | Sum.inr i, Sum.inl j => decide (![2, 0, 3, 1] j = i)

theorem adj_iff (a b : V) : (prism 4 σW).Adj a b ↔ wadj a b = true := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [prism, wadj, CycAdj, σW]

theorem cliqueFree : (prism 4 σW).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  rw [adj_iff] at hab hac hbc
  revert a b c
  decide

/-- Ten edges of the Wagner graph, pairwise in conflict. -/
def E : Fin 10 → V × V :=
  ![(Sum.inl 0, Sum.inl 1), (Sum.inl 2, Sum.inl 3), (Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inr 2),
    (Sum.inr 2, Sum.inr 3), (Sum.inr 3, Sum.inr 0), (Sum.inl 0, Sum.inr 2), (Sum.inl 1, Sum.inr 0),
    (Sum.inl 2, Sum.inr 3), (Sum.inl 3, Sum.inr 1)]

def btouch (p q : V × V) : Bool :=
  decide (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2)

def bconf (p q : V × V) : Bool :=
  btouch p q || decide (∃ u : V, ∃ v : V, wadj u v = true ∧ btouch p (u, v) = true ∧ btouch (u, v) q = true)

theorem E_facts : ∀ i j : Fin 10, wadj (E i).1 (E i).2 = true ∧
    (i ≠ j → bconf (E i) (E j) = true ∧ ¬ ((E i).1 = (E j).1 ∧ (E i).2 = (E j).2) ∧
      ¬ ((E i).1 = (E j).2 ∧ (E i).2 = (E j).1)) := by
  decide

theorem touch_of (p q : V × V) (h : btouch p q = true) : Touch s(p.1, p.2) s(q.1, q.2) := by
  simp only [btouch, decide_eq_true_eq] at h
  rcases h with h | h | h | h
  · exact ⟨p.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  · exact ⟨p.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
  · exact ⟨p.2, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
  · exact ⟨p.2, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩

theorem conf_of (p q : V × V) (h : bconf p q = true) :
    Touch s(p.1, p.2) s(q.1, q.2) ∨
      ∃ g ∈ (prism 4 σW).edgeSet, Touch s(p.1, p.2) g ∧ Touch g s(q.1, q.2) := by
  simp only [bconf, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨u, v, huv, h1, h2⟩
  · exact Or.inl (touch_of p q h)
  · refine Or.inr ⟨s(u, v), ?_, touch_of p (u, v) h1, touch_of (u, v) q h2⟩
    rw [SimpleGraph.mem_edgeSet, adj_iff]
    exact huv

theorem no_coloring (c : Sym2 V → Fin 8) : ¬ IsStrongEdgeColoring (prism 4 σW) c := by
  intro hc
  have hinj : Function.Injective (fun i : Fin 10 => c s((E i).1, (E i).2)) := by
    intro i j hij
    by_contra hne
    obtain ⟨hi, hrest⟩ := E_facts i j
    obtain ⟨hj, -⟩ := E_facts j i
    obtain ⟨hconf, hd1, hd2⟩ := hrest hne
    refine hc s((E i).1, (E i).2) ?_ s((E j).1, (E j).2) ?_ ?_ (conf_of _ _ hconf) hij
    · rw [SimpleGraph.mem_edgeSet, adj_iff]; exact hi
    · rw [SimpleGraph.mem_edgeSet, adj_iff]; exact hj
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with h | h
      · exact hd1 h
      · exact hd2 h
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem disproved : ¬ (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 3 ≤ n → (prism n σ).CliqueFree 3 →
      ∃ c : Sym2 (Fin n ⊕ Fin n) → Fin 8, IsStrongEdgeColoring (prism n σ) c) := by
  intro H
  obtain ⟨c, hc⟩ := H 4 σW (by decide) cliqueFree
  exact no_coloring c hc

end OMA.P_mo_334648

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334648.main) := by
  exact OMA.P_mo_334648.disproved
