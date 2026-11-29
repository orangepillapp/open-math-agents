import OMAStatements.S_oeis_a319227

open OMA.S_oeis_a319227

set_option maxRecDepth 4096 in
private theorem trajectory171_all (P : ℕ → Prop)
    (h : ∀ k : Fin 125, P ((collatzStep^[k.val]) 171)) :
    ∀ x ∈ trajectory 171, P x := by
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  by_cases hk : k < 125
  · exact h ⟨k, hk⟩
  · have hLast : (collatzStep^[124]) 171 = 1 := by decide
    have hFixed : collatzStep 1 = 1 := by decide
    have hOne : P 1 := by
      rw [← hLast]
      exact h ⟨124, by decide⟩
    have hIndex : k - 124 + 124 = k := Nat.sub_add_cancel (by omega)
    rw [← hIndex, Function.iterate_add_apply, hLast, Function.iterate_fixed hFixed]
    exact hOne

private theorem pair171 (p i j : ℕ)
    (hp : p.Prime ∧ p % 2 = 1)
    (hq : (p + 6).Prime ∧ (p + 6) % 2 = 1)
    (hi : (collatzStep^[i]) 171 = p)
    (hj : (collatzStep^[j]) 171 = p + 6)
    (hNoBetween : ∀ k : Fin 125,
      let x := (collatzStep^[k.val]) 171
      x % 2 = 1 → ¬ (p < x ∧ x < p + 6)) :
    p ∈ pairStarts 171 3 := by
  refine ⟨hp.1, hq.1, ⟨⟨i, hi⟩, hp.2⟩, ⟨⟨j, hj⟩, hq.2⟩, ?_⟩
  intro r hr
  exact trajectory171_all (fun x => x % 2 = 1 → ¬ (p < x ∧ x < p + 6))
    hNoBetween r hr.1 hr.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fourPairs :
    (({41, 47, 251, 257} : Finset ℕ) : Set ℕ) ⊆ pairStarts 171 3 := by
  intro p hp
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact pair171 41 15 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair171 47 20 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair171 251 59 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair171 257 2 46 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a319227.main) := by
  intro h
  have hCard : (4 : ENat) ≤ a 171 3 := by
    calc
      4 = (({41, 47, 251, 257} : Finset ℕ) : Set ℕ).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (show ({41, 47, 251, 257} : Finset ℕ).card = 4 by decide).symm
      _ ≤ _ := Set.encard_mono fourPairs
  exact (by decide : ¬ ((4 : ENat) ≤ 2))
    (hCard.trans (h 171 (by decide) 3 (by decide)))
