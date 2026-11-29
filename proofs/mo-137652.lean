import OMAStatements.S_mo_137652

open OMA.S_mo_137652

/-- Disjoint neighbor sets occupy at least twice the minimum degree.
A stronger sufficient degree-sum bound is noted in comment 355028. -/
private theorem sufficient (c : ℝ) (hc : c ≤ 2) {V : Type} [Fintype V]
    (G : SimpleGraph V) (delta : ℕ) (hDegree : DegreeAtLeast G delta)
    (hOrder : (Fintype.card V : ℝ) < c * delta) : CommonNeighbors G := by
  classical
  intro u v _ _
  by_contra hNo
  let A := Finset.univ.filter (G.Adj u)
  let B := Finset.univ.filter (G.Adj v)
  have hA : delta ≤ A.card := by
    have hu := hDegree u
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hu
  have hB : delta ≤ B.card := by
    have hv := hDegree v
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hv
  have hDisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun w ha hb => hNo ⟨w, ?_, ?_⟩
    · simpa [A] using ha
    · simpa [B] using hb
  have hUnion := Finset.card_le_card (Finset.subset_univ (A ∪ B))
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_univ] at hUnion
  have hNat : delta + delta ≤ Fintype.card V := (Nat.add_le_add hA hB).trans hUnion
  have hReal : (delta : ℝ) + delta ≤ (Fintype.card V : ℝ) := by exact_mod_cast hNat
  have hMul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (delta : ℝ) by positivity)
  linarith

private abbrev Vertex (d : ℕ) := Fin (d + 1) ⊕ Fin (d + 1)

/-- The complete balanced bipartite graph with the edge between the two
zero vertices deleted. -/
private def missingEdge (d : ℕ) : SimpleGraph (Vertex d) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => i ≠ 0 ∨ j ≠ 0
    | .inr j, .inl i => i ≠ 0 ∨ j ≠ 0
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro v h; cases v <;> exact h⟩

private theorem degree_missing (d : ℕ) : DegreeAtLeast (missingEdge d) d := by
  intro v
  cases v with
  | inl x =>
    let e (i : Fin d) : {w // (missingEdge d).Adj (.inl x) w} :=
      ⟨.inr i.succ, Or.inr (Fin.succ_ne_zero _)⟩
    have inj : Function.Injective e := by
      intro i j h
      exact Fin.succ_inj.mp (Sum.inr.inj (congrArg Subtype.val h))
    simpa using Nat.card_le_card_of_injective e inj
  | inr x =>
    let e (i : Fin d) : {w // (missingEdge d).Adj (.inr x) w} :=
      ⟨.inl i.succ, Or.inl (Fin.succ_ne_zero _)⟩
    have inj : Function.Injective e := by
      intro i j h
      exact Fin.succ_inj.mp (Sum.inl.inj (congrArg Subtype.val h))
    simpa using Nat.card_le_card_of_injective e inj

private theorem no_common (d : ℕ) : ¬ CommonNeighbors (missingEdge d) := by
  intro h
  obtain ⟨w, hw₁, hw₂⟩ := h (.inl 0) (.inr 0) (by simp) (by simp [missingEdge])
  cases w <;> simp [missingEdge] at *

private def side {d : ℕ} : Vertex d → Bool
  | .inl _ => false
  | .inr _ => true

private theorem cross_edge {d : ℕ} {u v : Vertex d} (h : (missingEdge d).Adj u v) :
    side u ≠ side v := by
  cases u <;> cases v <;> simp_all [missingEdge, side]

private theorem walk_parity {d : ℕ} {u v : Vertex d} (p : (missingEdge d).Walk u v) :
    p.length % 2 = 0 ↔ side u = side v := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have h := cross_edge e
    cases hu : side u <;> cases hv : side v <;> cases hw : side w <;>
      simp_all [SimpleGraph.Walk.length_cons] <;> omega

private theorem no_odd_cycle (d k : ℕ) (hk : k % 2 = 1) :
    NoCycleOfLength (missingEdge d) k := by
  intro u p _ hp
  have he := (walk_parity p).mpr rfl
  rw [hp, hk] at he
  omega

private theorem sharp_for (c : ℝ) (family : (V : Type) → SimpleGraph V → Prop)
    (hFamily : ∀ d, family (Vertex d) (missingEdge d)) :
    ForcesCommonNeighbors c family ↔ c ≤ 2 := by
  constructor
  · intro hForce
    by_contra! hc
    obtain ⟨d, hd⟩ := exists_nat_gt (2 / (c - 2))
    have hLarge : 2 < (d : ℝ) * (c - 2) := (div_lt_iff₀ (sub_pos.mpr hc)).mp hd
    have hCount : (Fintype.card (Vertex d) : ℝ) = 2 * ((d : ℝ) + 1) := by
      simp [Vertex, Fintype.card_sum, two_mul]
    have hOrder : (Fintype.card (Vertex d) : ℝ) < c * d := by
      rw [hCount]
      nlinarith
    exact no_common d (hForce (Vertex d) (missingEdge d) d (hFamily d) (degree_missing d) hOrder)
  · intro hc V _ G delta _ hDegree hOrder
    exact sufficient c hc G delta hDegree hOrder

theorem OMA.solution : type_of% @OMA.S_mo_137652.main := by
  intro c
  exact ⟨sharp_for c _ (fun _ => trivial),
    sharp_for c _ (fun d => no_odd_cycle d 3 (by decide)),
    sharp_for c _ (fun d => no_odd_cycle d 5 (by decide))⟩
