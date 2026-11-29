import OMAStatements.S_arxiv_2308_11587

open OMA.S_arxiv_2308_11587

/-- A failing assignment is determined by one bit per part and the
bits at vertices outside the clause's support. -/
private theorem count_failing {V : Type} [Fintype V] {k ell : ℕ} (C : Clause V k ell) :
    Nat.card {color : V → Bool // Fails C color} ≤
      2 ^ (Fintype.card V - k + ell) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let outside := {v : V // v ∉ Set.range C.position}
  let rep (j : Fin ell) : Fin k := (C.covers j).choose
  have hRep (j : Fin ell) : C.part (rep j) = j := (C.covers j).choose_spec
  let encode (c : {color : V → Bool // Fails C color}) : (Fin ell ⊕ outside) → Bool :=
    Sum.elim (fun j => c.1 (C.position (rep j))) (fun v => c.1 v.1)
  have inj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ Set.range C.position
    · obtain ⟨i, rfl⟩ := hv
      calc
        f.1 (C.position i) = f.1 (C.position (rep (C.part i))) := f.2 _ _ (hRep _).symm
        _ = g.1 (C.position (rep (C.part i))) := congrFun h (.inl (C.part i))
        _ = g.1 (C.position i) := g.2 _ _ (hRep _)
    · exact congrFun h (.inr ⟨v, hv⟩)
  have hRange : Fintype.card (Set.range C.position) = k := by
    simpa using (Fintype.card_congr (Equiv.ofInjective C.position C.position.injective)).symm
  have hOutside : Fintype.card outside = Fintype.card V - k := by
    dsimp [outside]
    rw [Fintype.card_subtype_compl, hRange]
  calc
    Fintype.card {color : V → Bool // Fails C color} ≤
        Fintype.card ((Fin ell ⊕ outside) → Bool) := Fintype.card_le_of_injective encode inj
    _ = 2 ^ (Fintype.card V - k + ell) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, hOutside,
        Nat.add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11587.main := by
  classical
  intro V inst k ell m sizes _ _ _ _ C _ hsmall
  by_cases hm : m = 0
  · subst m
    exact ⟨fun _ => false, fun i => Fin.elim0 i⟩
  let first : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hk : k ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective (C first).position (C first).position.injective
  have hell : ell ≤ k := by
    simpa using Fintype.card_le_of_surjective (C first).part (C first).covers
  by_contra hNo
  have bad (f : V → Bool) : ∃ i, Fails (C i) f := by
    by_contra! h
    exact hNo ⟨f, h⟩
  let encode (f : V → Bool) : Σ i : Fin m, {g : V → Bool // Fails (C i) g} :=
    ⟨(bad f).choose, ⟨f, (bad f).choose_spec⟩⟩
  have hinj : Function.Injective encode :=
    fun _ _ h => congrArg (fun x => x.2.1) h
  have count := Fintype.card_le_of_injective encode hinj
  have hExponent : k - ell + (Fintype.card V - k + ell) = Fintype.card V := by omega
  have impossible : 2 ^ Fintype.card V < 2 ^ Fintype.card V := calc
    2 ^ Fintype.card V ≤ ∑ i : Fin m, Fintype.card {g : V → Bool // Fails (C i) g} := by
      simpa [Fintype.card_fun] using count
    _ ≤ ∑ _ : Fin m, 2 ^ (Fintype.card V - k + ell) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [Nat.card_eq_fintype_card] using count_failing (C i)
    _ = m * 2 ^ (Fintype.card V - k + ell) := by simp
    _ < 2 ^ (k - ell) * 2 ^ (Fintype.card V - k + ell) :=
      Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = 2 ^ Fintype.card V := by rw [← pow_add, hExponent]
  exact (lt_irrefl _ impossible)
