import OMAStatements.S_arxiv_2303_08771

/-!
# Strong arboricity of graphs (arXiv 2303.08771), Theorem 1

Source: Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk, Zofia Miechowicz,
*Strong arboricity of graphs*, arXiv:2303.08771, Theorem 1.

Given an acyclic coloring `f` with colors in the group `Fin k`, color each edge `uv` by
`f u + f v`. Along a monochromatic path of color `κ` the colors alternate between `f u` and
`κ - f u`, so a monochromatic broken cycle would close up into a 2-colored cycle.
An injective vertex coloring is acyclic, which makes `χ_a(G)` attained.
-/

namespace OMA.P_arxiv_2303_08771

open SimpleGraph OMA.S_arxiv_2303_08771

variable {V : Type} {G : SimpleGraph V}

/-- The derived edge coloring `uv ↦ f u + f v`. -/
def sumColor {n : ℕ} (f : V → Fin (n + 1)) : Sym2 V → Fin (n + 1) :=
  Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩

theorem two_colors {n : ℕ} (f : V → Fin (n + 1)) (κ : Fin (n + 1)) :
    ∀ {u v : V} (p : G.Walk u v), (∀ e ∈ p.edges, sumColor f e = κ) →
      ∀ x ∈ p.support, f x = f u ∨ f x = κ - f u := by
  intro u v p
  induction p with
  | nil =>
    intro _ x hx
    simp at hx
    exact Or.inl (by rw [hx])
  | @cons a w b h q ih =>
    intro hc x hx
    have hab : f a + f w = κ := by
      have := hc s(a, w) (by simp)
      simpa [sumColor] using this
    have hq : ∀ e ∈ q.edges, sumColor f e = κ := fun e he => hc e (by simp [he])
    have hw : f w = κ - f a := by rw [← hab]; abel
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rcases ih hq x hx with h1 | h1
      · exact Or.inr (h1.trans hw)
      · left; rw [h1, hw]; abel

theorem not_mem_edges {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | @cons _ w _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with he | he
    · rw [Sym2.congr_right] at he
      subst he
      have h0 : q.length = 0 := (Walk.isPath_iff_nil.mp hp.1).length_eq_zero
      rw [Walk.length_cons, h0] at hl
      omega
    · exact hp.2 (Walk.fst_mem_support_of_mem_edges q he)

theorem woody_of_acyclic {n : ℕ} (f : V → Fin (n + 1)) (hf : IsAcyclicColoring G f) :
    IsStronglyWoody G (sumColor f) := by
  intro u v p hp hl hadj ⟨κ, hκ⟩
  have hC : (Walk.cons hadj.symm p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, ?_⟩
    rw [Sym2.eq_swap]
    exact not_mem_edges p hp hl
  apply hf.2 v _ hC
  refine ⟨f u, κ - f u, ?_⟩
  intro x hx
  rw [Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact two_colors f κ p hκ _ (Walk.end_mem_support p)
  · exact two_colors f κ p hκ x hx

theorem exists_woody {k : ℕ} (f : V → Fin k) (hf : IsAcyclicColoring G f) :
    ∃ c : Sym2 V → Fin k, IsStronglyWoody G c := by
  cases k with
  | zero =>
    refine ⟨fun e => f (Quot.out e).1, ?_⟩
    intro u
    exact (f u).elim0
  | succ n => exact ⟨sumColor f, woody_of_acyclic f hf⟩

theorem injective_acyclic [Fintype V] (G : SimpleGraph V) :
    IsAcyclicColoring G (Fintype.equivFin V) := by
  classical
  refine ⟨fun u v h huv => h.ne ((Fintype.equivFin V).injective huv), ?_⟩
  rintro u p hp ⟨a, b, hab⟩
  set e := Fintype.equivFin V
  have hsub : p.support.tail.toFinset ⊆ {e.symm a, e.symm b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hx' : x ∈ p.support := List.mem_of_mem_tail hx
    rcases hab x hx' with h | h
    · simp [← h]
    · simp [← h]
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup] at hcard
  have h3 := hp.three_le_length
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; rfl
  have h2 : ({e.symm a, e.symm b} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

theorem main_proof : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    strongArboricity G ≤ acyclicChromaticNumber G := by
  intro V _ G
  have hne : {k : ℕ | ∃ f : V → Fin k, IsAcyclicColoring G f}.Nonempty :=
    ⟨Fintype.card V, Fintype.equivFin V, injective_acyclic G⟩
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  obtain ⟨c, hc⟩ := exists_woody f hf
  exact Nat.sInf_le ⟨c, hc⟩

end OMA.P_arxiv_2303_08771

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_08771.main :=
  OMA.P_arxiv_2303_08771.main_proof
