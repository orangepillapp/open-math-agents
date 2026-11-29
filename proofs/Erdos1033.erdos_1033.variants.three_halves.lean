import FormalConjectures.ErdosProblems.«1033»

-- Problem: Erdős Problem 1033 — three halves
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1033.lean:70 (declaration Erdos1033.erdos_1033.variants.three_halves)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

def G : SimpleGraph (Fin 23) where
  Adj u v := (u.1 < 9) ≠ (v.1 < 9) ∨ 9 ≤ u.1 ∧ u.1 + 7 = v.1 ∨ 9 ≤ v.1 ∧ v.1 + 7 = u.1
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun u v => by unfold G; infer_instance

theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.three_halves := by
  intro h
  obtain ⟨t, ht, hs⟩ := h 23 G (by decide +kernel)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2
  have k : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → 2 * (G.degree a + G.degree b + G.degree c) < 69 := by
    decide +kernel
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs
  have := k a b c (ht.1 (by simp) (by simp) hab) (ht.1 (by simp) (by simp) hac) (ht.1 (by simp) (by simp) hbc)
  omega
