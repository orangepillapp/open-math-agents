import FormalConjectures.ErdosProblems.«133»

/-! Cover the graph by the root and the closed neighbourhoods of its neighbours. -/

open Filter SimpleGraph Erdos133

theorem OMA.solution : type_of% @Erdos133.erdos_133.variants.lower_bound := by
  classical
  intro ε he
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε)] with n hn hl
  let r : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  let S := starGraph r
  have ha : r ≠ a := by simp [Fin.ext_iff, r, a]
  have hb : r ≠ b := by simp [Fin.ext_iff, r, b]
  have hd : S.diam = 2 := by
    have : S.ediam = 2 := le_antisymm ((ediam_le_two_mul_eccent r).trans (show 2 * S.eccent r ≤ 2 * 1 by
      gcongr; exact (eccent_le_one_iff r).mpr fun _ h => starGraph_center_adj h)) (by
      refine le_trans (le_of_eq (edist_eq_two_iff.mpr ⟨by simp [Fin.ext_iff, a, b],
        by simp [S, ha.symm, hb.symm], ⟨r, S.mem_commonNeighbors.mpr
        ⟨(starGraph_center_adj ha).symm, (starGraph_center_adj hb).symm⟩⟩⟩).symm) edist_le_ediam)
    rw [SimpleGraph.diam, this]; rfl
  obtain ⟨G, _, hG, hdeg⟩ := Nat.sInf_mem (s := {d : ℕ | ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}) ⟨n, S, (isAcyclic_starGraph r).cliqueFree
    (by decide), hd, fun v => by
      let : DecidableRel S.Adj := fun u w => Classical.propDecidable (S.Adj u w)
      exact Nat.le_of_lt (by simpa using S.degree_lt_card_verts v)⟩
  replace hdeg : ∀ v, G.degree v ≤ f n := hdeg
  have hed : G.ediam = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hG
  have cover : (Finset.univ : Finset (Fin n)) ⊆ insert r ((G.neighborFinset r).biUnion
      fun u => insert u (G.neighborFinset u)) := by
    intro v _
    by_cases hr : v = r
    · simp [hr]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    by_cases ha : G.Adj r v
    · exact ⟨v, by simpa using ha, Finset.mem_insert_self _ _⟩
    obtain ⟨u, hu, hv⟩ : (G.commonNeighbors r v).Nonempty := by
      by_contra hempty
      exact (not_lt_of_ge (hed ▸ edist_le_ediam : G.edist r v ≤ 2))
        (two_lt_edist_iff.mpr ⟨Ne.symm hr, ha, Set.not_nonempty_iff_eq_empty.mp hempty⟩)
    exact ⟨u, by simpa using hu, Finset.mem_insert_of_mem (by simpa using hv.symm)⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have b := Finset.card_biUnion_le_card_mul (G.neighborFinset r) (fun u => insert u (G.neighborFinset u)) (f n + 1) fun u _ =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hdeg u))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hc : n ≤ (f n + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_right (f n + 1) (show (G.neighborFinset r).card ≤ _ from hdeg r)]
  have hmul : 1 ≤ √(n : ℝ) * ε := (div_le_iff₀ he).mp hl
  have : √(n : ℝ) ≤ f n + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hc⟩
  linarith
