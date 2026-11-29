import FormalConjectures.ErdosProblems.«533»

/-! Averaging the degrees finds a vertex with a large, triangle-free neighborhood. -/

open Filter SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos533.erdos_533.variants.delta_four_eq_zero := by
  intro δ hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn G hG he
  classical
  obtain ⟨v, -, hv⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin n => δ * n) (g := fun v => (G.degree v : ℝ)) (by
    simp [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    nlinarith [mul_pos hδ (pow_pos (Nat.cast_pos.2 hn : (0:ℝ) < n) 2)])
  exact ⟨G.neighborFinset v, by simpa [G.card_neighborFinset_eq_degree] using hv.le, by
    simpa using CliqueFreeOn.of_succ G (n := 3) (hG.cliqueFreeOn (s := Set.univ)) (Set.mem_univ v)⟩
