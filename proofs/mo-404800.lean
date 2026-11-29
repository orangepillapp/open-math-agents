import OMAStatements.S_mo_404800
import Mathlib

/-!
Counterexample: the complete tripartite graph K(m, m, m) on Fin 3 x ZMod m, decomposed into the
m^2 Latin-square triangles {(0, i), (1, j), (2, i + j)}. Every edge lies in exactly one of them,
and the triples ((1, j), (0, i), (2, k)) already give m^3 cherries, while n = 3m. Taking
m = 9C + 1 beats C n^2 = 9C m^2.
-/

namespace Mo404800Proof

open OMA.S_mo_404800

variable (k : ℕ)

abbrev Vx := Fin 3 × ZMod (k + 1)

def G : SimpleGraph (Vx k) := SimpleGraph.comap Prod.fst ⊤

instance : DecidableRel (G k).Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))

theorem adj_iff (x y : Vx k) : (G k).Adj x y ↔ x.1 ≠ y.1 := by
  simp [G]

def tri (i j : ZMod (k + 1)) : Finset (Vx k) := {(0, i), (1, j), (2, i + j)}

def recover (u v : Vx k) : ZMod (k + 1) × ZMod (k + 1) :=
  if u.1 = 0 ∧ v.1 = 1 then (u.2, v.2)
  else if u.1 = 1 ∧ v.1 = 0 then (v.2, u.2)
  else if u.1 = 0 ∧ v.1 = 2 then (u.2, v.2 - u.2)
  else if u.1 = 2 ∧ v.1 = 0 then (v.2, u.2 - v.2)
  else if u.1 = 1 ∧ v.1 = 2 then (v.2 - u.2, u.2)
  else (u.2 - v.2, v.2)

theorem recover_spec (i j : ZMod (k + 1)) (u v : Vx k) (hu : u ∈ tri k i j) (hv : v ∈ tri k i j)
    (hne : u ≠ v) : recover k u v = (i, j) := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | simp [recover]

theorem mem_recover (u v : Vx k) (h : (G k).Adj u v) :
    u ∈ tri k (recover k u v).1 (recover k u v).2 ∧ v ∈ tri k (recover k u v).1 (recover k u v).2 := by
  obtain ⟨a, x⟩ := u
  obtain ⟨b, y⟩ := v
  rw [adj_iff] at h
  simp only at h
  fin_cases a <;> fin_cases b <;> simp_all [recover, tri]

theorem decomp : IsTriangleDecomposition (G k) (Set.range fun ij : ZMod (k + 1) × ZMod (k + 1) =>
    tri k ij.1 ij.2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨⟨i, j⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [tri]
    · intro x hx y hy hxy
      rw [adj_iff]
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · intro u v h
    exact ⟨_, ⟨recover k u v, rfl⟩, mem_recover k u v h⟩
  · rintro t₁ ⟨⟨i, j⟩, rfl⟩ t₂ ⟨⟨i', j'⟩, rfl⟩ u v hne hu1 hv1 hu2 hv2
    have e1 := recover_spec k i j u v hu1 hv1 hne
    have e2 := recover_spec k i' j' u v hu2 hv2 hne
    rw [e1] at e2
    simp only [Prod.mk.injEq] at e2
    simp only [e2.1, e2.2]

theorem cherries_ge : (k + 1) ^ 3 ≤ cherries (G k) := by
  unfold cherries
  let f : ZMod (k + 1) × ZMod (k + 1) × ZMod (k + 1) → Vx k × Vx k × Vx k :=
    fun p => ((1, p.2.1), (0, p.1), (2, p.2.2))
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [f, Prod.mk.injEq, true_and] at h
    simp [h.1, h.2.1, h.2.2]
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter fun p : Vx k × Vx k × Vx k =>
        (G k).Adj p.2.1 p.1 ∧ (G k).Adj p.2.1 p.2.2 ∧ p.1 ≠ p.2.2 := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨q, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_iff, f]
    refine ⟨by decide, by decide, ?_⟩
    simp
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf] at this
  simpa [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using this

theorem solution_main :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
      (∃ T : Set (Finset V), IsTriangleDecomposition G T) →
      cherries G ≤ C * Fintype.card V ^ 2 := by
  rintro ⟨C, hC⟩
  set k := 9 * C
  have h := hC (Vx k) (G k) ⟨Prod.fst, fun u v huv => (adj_iff k u v).1 huv⟩ ⟨_, decomp k⟩
  have hcard : Fintype.card (Vx k) = 3 * (k + 1) := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard] at h
  have h2 := le_trans (cherries_ge k) h
  have hpos : 0 < (k + 1) ^ 2 := by positivity
  have h3 : (k + 1) ^ 2 * (k + 1) ≤ (k + 1) ^ 2 * (9 * C) := by
    calc (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 := by ring
      _ ≤ C * (3 * (k + 1)) ^ 2 := h2
      _ = (k + 1) ^ 2 * (9 * C) := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 hpos
  omega

end Mo404800Proof

theorem OMA.solution : type_of% @OMA.S_mo_404800.main :=
  Mo404800Proof.solution_main
