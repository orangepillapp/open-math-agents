import OMAStatements.S_arxiv_2611_18541

/-!
Proof of `arxiv-2611.18541` (Dean's problem, Theorem H of DeMeo and Freese):
No free lattice contains an infinite strictly ascending chain of sublattices isomorphic to FL(3).

Outline:
1. Build Whitman's concrete free lattice `FL X` with Whitman's condition `(W)`, order duality,
   and universal isomorphisms `orderIsoFLSame` / `orderIsoFLZero`.
2. Define minimal-size terms `ml`, canonical join/meet representations, and canonical depth `cd`,
   proving Canonical Joinand/Meetand Preservation, `cd w ≤ cd (e w)` for all embeddings, and
   finiteness of `{w : FL (Fin 3) | cd w ≤ D}`.
3. Extract from an infinite ascending chain a coherent triple of proper self-embeddings
   `Θ₀, Θ₁, Θ₂ : Emb (Fin 3) (Fin 3)` with `Θ₁ ∘ Θ₀ = Θ₀` and `Θ₂ ∘ Θ₁ = Θ₁`.
4. Prove Whitman prime interval splitting, classify `cd v = 1`, and show every proper
   self-embedding fixing a copy of `FL(3)` has a positive power lying above or below `id`.
5. Prove the 11-element upper filter bound `↑bot3 = S11`, showing a self-embedding strictly
   above `id` on all 3 generators fixes at most 11 elements, while no proper monotone
   self-embedding can fix 2 generators; hence `Ψ₁` and `Ψ₂` both fix the same generator `z`
   and move the other two strictly.
6. Prove `Fix(Ψ₂) ⊆ ↑(z ⊓ (x ⊔ y))` (or dual), contradicting that no free generating triple
   containing `z` can lie above `z ⊓ (x ⊔ y)`.
-/

open OMA.S_arxiv_2611_18541

namespace Arxiv261118541

universe u v w

section FreeLattice

inductive Term (X : Type v) : Type v
  | var : X → Term X
  | sup : Term X → Term X → Term X
  | inf : Term X → Term X → Term X

namespace Term

def size {X : Type v} : Term X → ℕ
  | var _ => 1
  | sup s t => s.size + t.size + 1
  | inf s t => s.size + t.size + 1

lemma size_pos {X : Type v} (t : Term X) : 0 < t.size := by
  cases t <;> simp [size]

def dual {X : Type v} : Term X → Term X
  | var x => var x
  | sup s t => inf s.dual t.dual
  | inf s t => sup s.dual t.dual

@[simp] lemma dual_dual {X : Type v} (t : Term X) : t.dual.dual = t := by
  induction t with
  | var _ => rfl
  | sup _ _ ih1 ih2 => simp [dual, ih1, ih2]
  | inf _ _ ih1 ih2 => simp [dual, ih1, ih2]

@[simp] lemma size_dual {X : Type v} (t : Term X) : t.dual.size = t.size := by
  induction t with
  | var _ => rfl
  | sup _ _ ih1 ih2 => simp [dual, size, ih1, ih2]
  | inf _ _ ih1 ih2 => simp [dual, size, ih1, ih2]

def eval {X : Type v} {A : Type u} [Lattice A] (f : X → A) : Term X → A
  | var x => f x
  | sup s t => eval f s ⊔ eval f t
  | inf s t => eval f s ⊓ eval f t

/-- Whitman's preorder on lattice terms. -/
def le {X : Type v} : Term X → Term X → Prop
  | sup s₁ s₂, t => le s₁ t ∧ le s₂ t
  | var x, inf t₁ t₂ => le (var x) t₁ ∧ le (var x) t₂
  | inf s₁ s₂, inf t₁ t₂ => le (inf s₁ s₂) t₁ ∧ le (inf s₁ s₂) t₂
  | var x, var y => x = y
  | var x, sup t₁ t₂ => le (var x) t₁ ∨ le (var x) t₂
  | inf s₁ s₂, var y => le s₁ (var y) ∨ le s₂ (var y)
  | inf s₁ s₂, sup t₁ t₂ =>
      le s₁ (sup t₁ t₂) ∨ le s₂ (sup t₁ t₂) ∨ le (inf s₁ s₂) t₁ ∨ le (inf s₁ s₂) t₂
termination_by s t => s.size + t.size
decreasing_by all_goals (simp only [size]; omega)

@[simp] lemma le_sup_left_iff {X : Type v} (s₁ s₂ t : Term X) :
    le (sup s₁ s₂) t ↔ le s₁ t ∧ le s₂ t := by
  rw [le]

@[simp] lemma le_inf_right_iff {X : Type v} (s t₁ t₂ : Term X) :
    le s (inf t₁ t₂) ↔ le s t₁ ∧ le s t₂ := by
  cases s with
  | var x => rw [le]
  | inf a b => rw [le]
  | sup a b =>
      rw [le_sup_left_iff, le_inf_right_iff a, le_inf_right_iff b,
          le_sup_left_iff, le_sup_left_iff]
      tauto
termination_by s.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_sup_right_of_left {X : Type v} {s t₁ t₂ : Term X} (h : le s t₁) :
    le s (sup t₁ t₂) := by
  match s with
  | var x => rw [le]; exact Or.inl h
  | inf a b => rw [le]; exact Or.inr (Or.inr (Or.inl h))
  | sup a b =>
      rw [le_sup_left_iff] at h ⊢
      exact ⟨le_sup_right_of_left h.1, le_sup_right_of_left h.2⟩
termination_by s.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_sup_right_of_right {X : Type v} {s t₁ t₂ : Term X} (h : le s t₂) :
    le s (sup t₁ t₂) := by
  match s with
  | var x => rw [le]; exact Or.inr h
  | inf a b => rw [le]; exact Or.inr (Or.inr (Or.inr h))
  | sup a b =>
      rw [le_sup_left_iff] at h ⊢
      exact ⟨le_sup_right_of_right h.1, le_sup_right_of_right h.2⟩
termination_by s.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_inf_left_of_left {X : Type v} {s₁ s₂ t : Term X} (h : le s₁ t) :
    le (inf s₁ s₂) t := by
  match t with
  | var y => rw [le]; exact Or.inl h
  | sup a b => rw [le]; exact Or.inl h
  | inf a b =>
      rw [le_inf_right_iff] at h ⊢
      exact ⟨le_inf_left_of_left h.1, le_inf_left_of_left h.2⟩
termination_by t.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_inf_left_of_right {X : Type v} {s₁ s₂ t : Term X} (h : le s₂ t) :
    le (inf s₁ s₂) t := by
  match t with
  | var y => rw [le]; exact Or.inr h
  | sup a b => rw [le]; exact Or.inr (Or.inl h)
  | inf a b =>
      rw [le_inf_right_iff] at h ⊢
      exact ⟨le_inf_left_of_right h.1, le_inf_left_of_right h.2⟩
termination_by t.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_refl {X : Type v} (t : Term X) : le t t := by
  induction t with
  | var x => rw [le]
  | sup s t ihs iht =>
      rw [le_sup_left_iff]
      exact ⟨le_sup_right_of_left ihs, le_sup_right_of_right iht⟩
  | inf s t ihs iht =>
      rw [le_inf_right_iff]
      exact ⟨le_inf_left_of_left ihs, le_inf_left_of_right iht⟩

lemma le_trans {X : Type v} {a b c : Term X} (h1 : le a b) (h2 : le b c) : le a c := by
  match a, b, c with
  | sup a₁ a₂, b, c =>
      rw [le_sup_left_iff] at h1 ⊢
      exact ⟨le_trans h1.1 h2, le_trans h1.2 h2⟩
  | a, b, inf c₁ c₂ =>
      rw [le_inf_right_iff] at h2 ⊢
      exact ⟨le_trans h1 h2.1, le_trans h1 h2.2⟩
  | var x, var y, var z =>
      rw [le] at h1; subst h1; exact h2
  | var x, var y, sup c₁ c₂ =>
      rw [le] at h1; subst h1; exact h2
  | inf a₁ a₂, var y, var z =>
      rw [le] at h1
      rcases h1 with h | h
      · exact le_inf_left_of_left (le_trans h h2)
      · exact le_inf_left_of_right (le_trans h h2)
  | inf a₁ a₂, var y, sup c₁ c₂ =>
      rw [le] at h1
      rcases h1 with h | h
      · exact le_inf_left_of_left (le_trans h h2)
      · exact le_inf_left_of_right (le_trans h h2)
  | var x, sup b₁ b₂, var z =>
      rw [le] at h1; rw [le_sup_left_iff] at h2
      rcases h1 with h | h
      · exact le_trans h h2.1
      · exact le_trans h h2.2
  | var x, sup b₁ b₂, sup c₁ c₂ =>
      rw [le] at h1; rw [le_sup_left_iff] at h2
      rcases h1 with h | h
      · exact le_trans h h2.1
      · exact le_trans h h2.2
  | inf a₁ a₂, sup b₁ b₂, var z =>
      rw [le] at h1; rw [le_sup_left_iff] at h2
      rcases h1 with h | h | h | h
      · exact le_inf_left_of_left (le_trans h ((le_sup_left_iff b₁ b₂ _).mpr h2))
      · exact le_inf_left_of_right (le_trans h ((le_sup_left_iff b₁ b₂ _).mpr h2))
      · exact le_trans h h2.1
      · exact le_trans h h2.2
  | inf a₁ a₂, sup b₁ b₂, sup c₁ c₂ =>
      rw [le] at h1; rw [le_sup_left_iff] at h2
      rcases h1 with h | h | h | h
      · exact le_inf_left_of_left (le_trans h ((le_sup_left_iff b₁ b₂ _).mpr h2))
      · exact le_inf_left_of_right (le_trans h ((le_sup_left_iff b₁ b₂ _).mpr h2))
      · exact le_trans h h2.1
      · exact le_trans h h2.2
  | var x, inf b₁ b₂, var z =>
      rw [le_inf_right_iff] at h1; rw [le] at h2
      rcases h2 with h | h
      · exact le_trans h1.1 h
      · exact le_trans h1.2 h
  | inf a₁ a₂, inf b₁ b₂, var z =>
      rw [le_inf_right_iff] at h1; rw [le] at h2
      rcases h2 with h | h
      · exact le_trans h1.1 h
      · exact le_trans h1.2 h
  | var x, inf b₁ b₂, sup c₁ c₂ =>
      rw [le_inf_right_iff] at h1; rw [le] at h2
      rcases h2 with h | h | h | h
      · exact le_trans h1.1 h
      · exact le_trans h1.2 h
      · exact le_sup_right_of_left (le_trans ((le_inf_right_iff _ b₁ b₂).mpr h1) h)
      · exact le_sup_right_of_right (le_trans ((le_inf_right_iff _ b₁ b₂).mpr h1) h)
  | inf a₁ a₂, inf b₁ b₂, sup c₁ c₂ =>
      rw [le_inf_right_iff] at h1; rw [le] at h2
      rcases h2 with h | h | h | h
      · exact le_trans h1.1 h
      · exact le_trans h1.2 h
      · exact le_sup_right_of_left (le_trans ((le_inf_right_iff _ b₁ b₂).mpr h1) h)
      · exact le_sup_right_of_right (le_trans ((le_inf_right_iff _ b₁ b₂).mpr h1) h)
termination_by a.size + b.size + c.size
decreasing_by all_goals (simp only [size]; omega)

lemma le_dual_iff {X : Type v} (s t : Term X) : le s t ↔ le t.dual s.dual := by
  match s, t with
  | sup s₁ s₂, t =>
      simp only [dual, le_sup_left_iff, le_inf_right_iff]
      rw [le_dual_iff s₁ t, le_dual_iff s₂ t]
  | var x, var y => simp [dual, le, eq_comm]
  | var x, inf t₁ t₂ =>
      simp only [dual, le_inf_right_iff, le_sup_left_iff]
      rw [le_dual_iff (var x) t₁, le_dual_iff (var x) t₂]; rfl
  | var x, sup t₁ t₂ =>
      simp only [dual]
      rw [le, le]
      rw [le_dual_iff (var x) t₁, le_dual_iff (var x) t₂]; rfl
  | inf s₁ s₂, var y =>
      simp only [dual]
      rw [le, le]
      rw [le_dual_iff s₁ (var y), le_dual_iff s₂ (var y)]; rfl
  | inf s₁ s₂, inf t₁ t₂ =>
      simp only [dual, le_inf_right_iff, le_sup_left_iff]
      rw [le_dual_iff (inf s₁ s₂) t₁, le_dual_iff (inf s₁ s₂) t₂]; rfl
  | inf s₁ s₂, sup t₁ t₂ =>
      simp only [dual]
      rw [le, le]
      rw [le_dual_iff s₁ (sup t₁ t₂), le_dual_iff s₂ (sup t₁ t₂),
          le_dual_iff (inf s₁ s₂) t₁, le_dual_iff (inf s₁ s₂) t₂]
      simp only [dual]
      tauto
termination_by s.size + t.size
decreasing_by all_goals (simp only [size]; omega)

lemma eval_mono {X : Type v} {A : Type u} [Lattice A] (f : X → A) {s t : Term X}
    (h : le s t) : eval f s ≤ eval f t := by
  match s, t with
  | sup s₁ s₂, t =>
      rw [le_sup_left_iff] at h
      exact sup_le (eval_mono f h.1) (eval_mono f h.2)
  | var x, var y => rw [le] at h; subst h; exact le_rfl
  | var x, inf t₁ t₂ =>
      rw [le_inf_right_iff] at h
      exact le_inf (eval_mono f h.1) (eval_mono f h.2)
  | var x, sup t₁ t₂ =>
      rw [le] at h
      rcases h with h | h
      · exact (eval_mono f h).trans le_sup_left
      · exact (eval_mono f h).trans le_sup_right
  | inf s₁ s₂, var y =>
      rw [le] at h
      rcases h with h | h
      · exact inf_le_left.trans (eval_mono f h)
      · exact inf_le_right.trans (eval_mono f h)
  | inf s₁ s₂, inf t₁ t₂ =>
      rw [le_inf_right_iff] at h
      exact le_inf (eval_mono f h.1) (eval_mono f h.2)
  | inf s₁ s₂, sup t₁ t₂ =>
      rw [le] at h
      rcases h with h | h | h | h
      · exact inf_le_left.trans (eval_mono f h)
      · exact inf_le_right.trans (eval_mono f h)
      · exact (eval_mono f h).trans le_sup_left
      · exact (eval_mono f h).trans le_sup_right
termination_by s.size + t.size
decreasing_by all_goals (simp only [size]; omega)

instance instPreorder (X : Type v) : Preorder (Term X) where
  le := Term.le
  le_refl := Term.le_refl
  le_trans := fun _ _ _ => Term.le_trans

def flattenSup {X : Type v} : Term X → List (Term X)
  | sup s t => flattenSup s ++ flattenSup t
  | t => [t]

def flattenInf {X : Type v} : Term X → List (Term X)
  | inf s t => flattenInf s ++ flattenInf t
  | t => [t]

lemma flattenSup_ne_nil {X : Type v} (t : Term X) : t.flattenSup ≠ [] := by
  induction t with
  | var _ => simp [flattenSup]
  | inf _ _ => simp [flattenSup]
  | sup s _ ihs _ => simp [flattenSup, ihs]

lemma flattenInf_ne_nil {X : Type v} (t : Term X) : t.flattenInf ≠ [] := by
  induction t with
  | var _ => simp [flattenInf]
  | sup _ _ => simp [flattenInf]
  | inf s _ ihs _ => simp [flattenInf, ihs]

lemma flattenSup_not_sup {X : Type v} {t s : Term X} (hs : s ∈ t.flattenSup) :
    ∀ a b, s ≠ sup a b := by
  induction t with
  | var _ => simp [flattenSup] at hs; subst hs; intro a b h; cases h
  | inf _ _ => simp [flattenSup] at hs; subst hs; intro a b h; cases h
  | sup t₁ t₂ ih1 ih2 =>
      simp only [flattenSup, List.mem_append] at hs
      rcases hs with h | h
      · exact ih1 h
      · exact ih2 h

lemma flattenSup_size_sum {X : Type v} (t : Term X) :
    (t.flattenSup.map size).sum + t.flattenSup.length = t.size + 1 := by
  induction t with
  | var _ => simp [flattenSup, size]
  | inf _ _ => simp [flattenSup, size]
  | sup s t ihs iht =>
      simp only [flattenSup, List.map_append, List.sum_append, List.length_append, size]
      omega

lemma flattenInf_size_sum {X : Type v} (t : Term X) :
    (t.flattenInf.map size).sum + t.flattenInf.length = t.size + 1 := by
  induction t with
  | var _ => simp [flattenInf, size]
  | sup _ _ => simp [flattenInf, size]
  | inf s t ihs iht =>
      simp only [flattenInf, List.map_append, List.sum_append, List.length_append, size]
      omega

def joinList {X : Type v} : (l : List (Term X)) → l ≠ [] → Term X
  | [a], _ => a
  | a :: b :: rest, _ => sup a (joinList (b :: rest) (List.cons_ne_nil _ _))

lemma size_joinList {X : Type v} (l : List (Term X)) (hl : l ≠ []) :
    (joinList l hl).size + 1 = (l.map size).sum + l.length := by
  match l with
  | [a] => simp [joinList]
  | a :: b :: rest =>
      have ih := size_joinList (b :: rest) (List.cons_ne_nil _ _)
      simp only [joinList, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

end Term

def FL (X : Type v) : Type v := Antisymmetrization (Term X) (· ≤ ·)

namespace FL

def mk {X : Type v} : Term X → FL X := toAntisymmetrization (· ≤ ·)

def gen {X : Type v} (x : X) : FL X := mk (Term.var x)

instance instLattice (X : Type v) : Lattice (FL X) :=
  { (inferInstance : PartialOrder (Antisymmetrization (Term X) (· ≤ ·))) with
    sup := Quotient.lift₂ (fun s t => mk (Term.sup s t)) (by
      intro a₁ b₁ a₂ b₂ h₁ h₂
      change toAntisymmetrization (· ≤ ·) (Term.sup a₁ b₁) = toAntisymmetrization (· ≤ ·) (Term.sup a₂ b₂)
      rw [le_antisymm_iff]
      change Term.le (Term.sup a₁ b₁) (Term.sup a₂ b₂) ∧ Term.le (Term.sup a₂ b₂) (Term.sup a₁ b₁)
      rw [Term.le_sup_left_iff, Term.le_sup_left_iff]
      exact ⟨⟨Term.le_sup_right_of_left h₁.1, Term.le_sup_right_of_right h₂.1⟩,
             ⟨Term.le_sup_right_of_left h₁.2, Term.le_sup_right_of_right h₂.2⟩⟩)
    le_sup_left := fun a b => by
      refine Quotient.inductionOn₂ a b fun s t => ?_
      exact Term.le_sup_right_of_left (Term.le_refl s)
    le_sup_right := fun a b => by
      refine Quotient.inductionOn₂ a b fun s t => ?_
      exact Term.le_sup_right_of_right (Term.le_refl t)
    sup_le := fun a b c => by
      refine Quotient.inductionOn₃ a b c fun s t r h1 h2 => ?_
      exact (Term.le_sup_left_iff s t r).mpr ⟨h1, h2⟩
    inf := Quotient.lift₂ (fun s t => mk (Term.inf s t)) (by
      intro a₁ b₁ a₂ b₂ h₁ h₂
      change toAntisymmetrization (· ≤ ·) (Term.inf a₁ b₁) = toAntisymmetrization (· ≤ ·) (Term.inf a₂ b₂)
      rw [le_antisymm_iff]
      change Term.le (Term.inf a₁ b₁) (Term.inf a₂ b₂) ∧ Term.le (Term.inf a₂ b₂) (Term.inf a₁ b₁)
      rw [Term.le_inf_right_iff, Term.le_inf_right_iff]
      exact ⟨⟨Term.le_inf_left_of_left h₁.1, Term.le_inf_left_of_right h₂.1⟩,
             ⟨Term.le_inf_left_of_left h₁.2, Term.le_inf_left_of_right h₂.2⟩⟩)
    inf_le_left := fun a b => by
      refine Quotient.inductionOn₂ a b fun s t => ?_
      exact Term.le_inf_left_of_left (Term.le_refl s)
    inf_le_right := fun a b => by
      refine Quotient.inductionOn₂ a b fun s t => ?_
      exact Term.le_inf_left_of_right (Term.le_refl t)
    le_inf := fun a b c => by
      refine Quotient.inductionOn₃ a b c fun s t r h1 h2 => ?_
      exact (Term.le_inf_right_iff s t r).mpr ⟨h1, h2⟩ }

lemma mk_le_mk {X : Type v} {s t : Term X} : mk s ≤ mk t ↔ Term.le s t :=
  Iff.rfl

lemma mk_eq_mk {X : Type v} {s t : Term X} : mk s = mk t ↔ Term.le s t ∧ Term.le t s :=
  le_antisymm_iff

@[simp] lemma mk_sup {X : Type v} (s t : Term X) : mk (Term.sup s t) = mk s ⊔ mk t := rfl
@[simp] lemma mk_inf {X : Type v} (s t : Term X) : mk (Term.inf s t) = mk s ⊓ mk t := rfl
@[simp] lemma mk_var {X : Type v} (x : X) : mk (Term.var x) = gen x := rfl

lemma mk_surjective {X : Type v} : Function.Surjective (mk : Term X → FL X) :=
  Quotient.exists_rep

lemma whitman {X : Type v} {a b c d : FL X} (h : a ⊓ b ≤ c ⊔ d) :
    a ≤ c ⊔ d ∨ b ≤ c ⊔ d ∨ a ⊓ b ≤ c ∨ a ⊓ b ≤ d := by
  obtain ⟨sa, rfl⟩ := mk_surjective a
  obtain ⟨sb, rfl⟩ := mk_surjective b
  obtain ⟨sc, rfl⟩ := mk_surjective c
  obtain ⟨sd, rfl⟩ := mk_surjective d
  change Term.le (Term.inf sa sb) (Term.sup sc sd) at h
  rw [Term.le] at h
  exact h

lemma gen_le_sup {X : Type v} {x : X} {a b : FL X} (h : gen x ≤ a ⊔ b) :
    gen x ≤ a ∨ gen x ≤ b := by
  obtain ⟨sa, rfl⟩ := mk_surjective a
  obtain ⟨sb, rfl⟩ := mk_surjective b
  change Term.le (Term.var x) (Term.sup sa sb) at h
  rw [Term.le] at h
  exact h

lemma inf_le_gen {X : Type v} {x : X} {a b : FL X} (h : a ⊓ b ≤ gen x) :
    a ≤ gen x ∨ b ≤ gen x := by
  obtain ⟨sa, rfl⟩ := mk_surjective a
  obtain ⟨sb, rfl⟩ := mk_surjective b
  change Term.le (Term.inf sa sb) (Term.var x) at h
  rw [Term.le] at h
  exact h

lemma gen_le_gen {X : Type v} {x y : X} : gen x ≤ gen y ↔ x = y := by
  change Term.le (Term.var x) (Term.var y) ↔ x = y
  rw [Term.le]

lemma gen_injective {X : Type v} : Function.Injective (gen : X → FL X) := by
  intro x y h
  exact gen_le_gen.mp h.le

def evalHom {X : Type v} {A : Type u} [Lattice A] (f : X → A) : LatticeHom (FL X) A where
  toFun := Quotient.lift (Term.eval f) (by
    intro s t h
    exact le_antisymm (Term.eval_mono f h.1) (Term.eval_mono f h.2))
  map_sup' a b := Quotient.inductionOn₂ a b fun _ _ => rfl
  map_inf' a b := Quotient.inductionOn₂ a b fun _ _ => rfl

@[simp] lemma evalHom_mk {X : Type v} {A : Type u} [Lattice A] (f : X → A) (t : Term X) :
    evalHom f (mk t) = Term.eval f t := rfl

@[simp] lemma evalHom_gen {X : Type v} {A : Type u} [Lattice A] (f : X → A) (x : X) :
    evalHom f (gen x) = f x := rfl

lemma hom_ext {X : Type v} {A : Type u} [Lattice A] {φ ψ : LatticeHom (FL X) A}
    (h : ∀ x, φ (gen x) = ψ (gen x)) : φ = ψ := by
  ext a
  obtain ⟨t, rfl⟩ := mk_surjective a
  induction t with
  | var x => exact h x
  | sup s t ihs iht => simp [ihs, iht]
  | inf s t ihs iht => simp [ihs, iht]

lemma isFreeOn_FL (X : Type v) : IsFreeOn (gen : X → FL X) := by
  intro A _ assign
  refine ⟨evalHom assign, fun x => evalHom_gen assign x, fun g hg => ?_⟩
  exact hom_ext (fun x => (hg x).trans (evalHom_gen assign x).symm)

def dual {X : Type v} : FL X → FL X :=
  Quotient.lift (fun t => mk t.dual) (by
    intro s t h
    rw [mk_eq_mk]
    exact ⟨(Term.le_dual_iff t s).mp h.2, (Term.le_dual_iff s t).mp h.1⟩)

@[simp] lemma dual_mk {X : Type v} (t : Term X) : dual (mk t) = mk t.dual := rfl
@[simp] lemma dual_gen {X : Type v} (x : X) : dual (gen x) = gen x := rfl
@[simp] lemma dual_dual {X : Type v} (a : FL X) : dual (dual a) = a := by
  obtain ⟨t, rfl⟩ := mk_surjective a; simp [Term.dual_dual]
@[simp] lemma dual_sup {X : Type v} (a b : FL X) : dual (a ⊔ b) = dual a ⊓ dual b := by
  obtain ⟨s, rfl⟩ := mk_surjective a; obtain ⟨t, rfl⟩ := mk_surjective b; rfl
@[simp] lemma dual_inf {X : Type v} (a b : FL X) : dual (a ⊓ b) = dual a ⊔ dual b := by
  obtain ⟨s, rfl⟩ := mk_surjective a; obtain ⟨t, rfl⟩ := mk_surjective b; rfl
lemma dual_le_dual {X : Type v} {a b : FL X} : dual a ≤ dual b ↔ b ≤ a := by
  obtain ⟨s, rfl⟩ := mk_surjective a; obtain ⟨t, rfl⟩ := mk_surjective b
  exact (Term.le_dual_iff t s).symm

def mapEquiv {X : Type v} {Y : Type w} (e : X ≃ Y) : FL X ≃o FL Y :=
  OrderIso.ofHomInv
    ⟨evalHom (gen ∘ e), OrderHomClass.monotone (evalHom (gen ∘ e))⟩
    ⟨evalHom (gen ∘ e.symm), OrderHomClass.monotone (evalHom (gen ∘ e.symm))⟩
    (by
      ext a
      have h : (evalHom (gen ∘ e)).comp (evalHom (gen ∘ e.symm)) = LatticeHom.id (FL Y) :=
        hom_ext (fun y => by simp)
      exact DFunLike.congr_fun h a)
    (by
      ext a
      have h : (evalHom (gen ∘ e.symm)).comp (evalHom (gen ∘ e)) = LatticeHom.id (FL X) :=
        hom_ext (fun x => by simp)
      exact DFunLike.congr_fun h a)

@[simp] lemma mapEquiv_gen {X : Type v} {Y : Type w} (e : X ≃ Y) (x : X) :
    mapEquiv e (gen x) = gen (e x) := by
  simp [mapEquiv]

/-! ### Lattice embeddings between free lattices -/

structure Emb (Y : Type v) (X : Type w) where
  hom : LatticeHom (FL Y) (FL X)
  inj : Function.Injective hom

instance {Y : Type v} {X : Type w} : CoeFun (Emb Y X) (fun _ => FL Y → FL X) where
  coe e := e.hom

namespace Emb

lemma map_sup {Y : Type v} {X : Type w} (e : Emb Y X) (a b : FL Y) :
    e (a ⊔ b) = e a ⊔ e b := e.hom.map_sup' a b

lemma map_inf {Y : Type v} {X : Type w} (e : Emb Y X) (a b : FL Y) :
    e (a ⊓ b) = e a ⊓ e b := e.hom.map_inf' a b

lemma le_iff {Y : Type v} {X : Type w} (e : Emb Y X) {a b : FL Y} :
    e a ≤ e b ↔ a ≤ b := by
  constructor
  · intro h
    have hsup : e (a ⊔ b) = e b := by rw [e.map_sup, sup_eq_right.mpr h]
    exact sup_eq_right.mp (e.inj hsup)
  · exact fun h => OrderHomClass.monotone e.hom h

lemma lt_iff {Y : Type v} {X : Type w} (e : Emb Y X) {a b : FL Y} :
    e a < e b ↔ a < b := by
  simp only [lt_iff_le_not_ge, e.le_iff]

def id (X : Type v) : Emb X X := ⟨LatticeHom.id (FL X), Function.injective_id⟩

def comp {Z : Type u} {Y : Type v} {X : Type w} (e₂ : Emb Y X) (e₁ : Emb Z Y) : Emb Z X :=
  ⟨e₂.hom.comp e₁.hom, e₂.inj.comp e₁.inj⟩

@[simp] lemma comp_apply {Z : Type u} {Y : Type v} {X : Type w}
    (e₂ : Emb Y X) (e₁ : Emb Z Y) (a : FL Z) : e₂.comp e₁ a = e₂ (e₁ a) := rfl

def pow {X : Type v} (e : Emb X X) : ℕ → Emb X X
  | 0 => Emb.id X
  | n + 1 => e.comp (e.pow n)

lemma pow_apply {X : Type v} (e : Emb X X) (n : ℕ) (a : FL X) :
    e.pow n a = (e : FL X → FL X)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pow, comp_apply, Function.iterate_succ_apply', ih]

def dual {X : Type v} (e : Emb X X) : Emb X X where
  hom :=
    { toFun := fun a => FL.dual (e (FL.dual a))
      map_sup' := fun a b => by simp [e.map_inf]
      map_inf' := fun a b => by simp [e.map_sup] }
  inj := by
    intro a b h
    have h1 : e (FL.dual a) = e (FL.dual b) := by
      have := congrArg FL.dual h
      simpa using this
    have h2 := e.inj h1
    have := congrArg FL.dual h2
    simpa using this

@[simp] lemma dual_apply {X : Type v} (e : Emb X X) (a : FL X) :
    e.dual a = FL.dual (e (FL.dual a)) := rfl

end Emb

/-! ### Minimal-size terms, canonical joinands/meetands, and canonical depth `cd` -/

lemma list_sup_le {X : Type v} {L : List (Term X)} (hL : L ≠ []) {y : FL X} :
    mk (Term.joinList L hL) ≤ y ↔ ∀ s ∈ L, mk s ≤ y := by
  match L with
  | [a] => simp [Term.joinList]
  | a :: b :: rest =>
      simp only [Term.joinList, mk_sup, sup_le_iff]
      rw [list_sup_le (List.cons_ne_nil b rest)]
      simp only [List.mem_cons, forall_eq_or_imp]

lemma mem_le_joinList {X : Type v} {L : List (Term X)} (hL : L ≠ []) {s : Term X} (hs : s ∈ L) :
    mk s ≤ mk (Term.joinList L hL) :=
  (list_sup_le hL).mp le_rfl s hs

lemma mk_joinList_flattenSup {X : Type v} (t : Term X) :
    mk (Term.joinList t.flattenSup t.flattenSup_ne_nil) = mk t := by
  apply le_antisymm
  · rw [list_sup_le]
    intro s hs
    induction t with
    | var _ => simp [Term.flattenSup] at hs; subst hs; exact le_rfl
    | inf _ _ => simp [Term.flattenSup] at hs; subst hs; exact le_rfl
    | sup t₁ t₂ ih1 ih2 =>
        simp only [Term.flattenSup, List.mem_append] at hs
        rw [mk_sup]
        rcases hs with h | h
        · exact (ih1 h).trans le_sup_left
        · exact (ih2 h).trans le_sup_right
  · induction t with
    | var x => exact mem_le_joinList _ (by simp [Term.flattenSup])
    | inf a b => exact mem_le_joinList _ (by simp [Term.flattenSup])
    | sup t₁ t₂ ih1 ih2 =>
        rw [mk_sup]
        apply sup_le
        · refine ih1.trans ?_
          rw [list_sup_le]
          intro s hs
          exact mem_le_joinList _ (by simp [Term.flattenSup, hs])
        · refine ih2.trans ?_
          rw [list_sup_le]
          intro s hs
          exact mem_le_joinList _ (by simp [Term.flattenSup, hs])

lemma finset_sup_le_join {X : Type v} {L : List (FL X)} (hL : L ≠ []) {y : FL X} :
    ∀ a : FL X, (∀ x ∈ L, x ≤ y) → L.foldl (· ⊔ ·) a ≤ a ⊔ y := by
  intro a h
  induction L generalizing a with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx : x ≤ y := h x (by simp)
      cases xs with
      | nil => exact sup_le le_sup_left (hx.trans le_sup_right)
      | cons x' xs' =>
          have hsub := ih (List.cons_ne_nil _ _) (a ⊔ x) (fun z hz => h z (by simp [hz]))
          exact hsub.trans (sup_le (sup_le le_sup_left (hx.trans le_sup_right)) le_sup_right)

lemma whitman_inf_finset_sup {X : Type v} (u v : FL X) (B : Finset (FL X)) (hB : B.Nonempty)
    (h : u ⊓ v ≤ B.sup' hB id) :
    u ≤ B.sup' hB id ∨ v ≤ B.sup' hB id ∨ ∃ b ∈ B, u ⊓ v ≤ b := by
  classical
  induction hB using Finset.Nonempty.cons_induction with
  | singleton b =>
      right; right; exact ⟨b, Finset.mem_singleton_self b, by simpa using h⟩
  | cons b t hbt ht ih =>
      rw [Finset.sup'_cons ht] at h ⊢
      rcases whitman h with hu | hv | hb | ht'
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr ⟨b, Finset.mem_cons_self b t, hb⟩)
      · rcases ih ht' with hu | hv | ⟨b', hb', hle⟩
        · exact Or.inl (hu.trans le_sup_right)
        · exact Or.inr (Or.inl (hv.trans le_sup_right))
        · exact Or.inr (Or.inr ⟨b', Finset.mem_cons_of_mem hb', hle⟩)

/-- Iterated Whitman condition on a nonempty Finset infimum vs a nonempty Finset supremum. -/
lemma whitman_finset_inf_sup {X : Type v} (A B : Finset (FL X))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : A.inf' hA id ≤ B.sup' hB id) :
    (∃ a ∈ A, a ≤ B.sup' hB id) ∨ (∃ b ∈ B, A.inf' hA id ≤ b) := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
      left; exact ⟨a, Finset.mem_singleton_self a, by simpa using h⟩
  | cons a s has hs ihA =>
      rw [Finset.inf'_cons hs] at h ⊢
      rcases whitman_inf_finset_sup a (s.inf' hs id) B hB h with ha | hs' | ⟨b, hb, hle⟩
      · left; exact ⟨a, Finset.mem_cons_self a s, ha⟩
      · rcases ihA hs' with ⟨a', ha', hle⟩ | ⟨b, hb, hle⟩
        · left; exact ⟨a', Finset.mem_cons_of_mem ha', hle⟩
        · right; exact ⟨b, hb, inf_le_right.trans hle⟩
      · right; exact ⟨b, hb, hle⟩

lemma gen_le_finset_sup {X : Type v} {x : X} (B : Finset (FL X)) (hB : B.Nonempty)
    (h : gen x ≤ B.sup' hB id) : ∃ b ∈ B, gen x ≤ b := by
  classical
  induction hB using Finset.Nonempty.cons_induction with
  | singleton b => exact ⟨b, Finset.mem_singleton_self b, by simpa using h⟩
  | cons b t hbt ht ih =>
      rw [Finset.sup'_cons ht] at h
      rcases gen_le_sup h with hb | ht'
      · exact ⟨b, Finset.mem_cons_self b t, hb⟩
      · obtain ⟨b', hb', hle⟩ := ih ht'
        exact ⟨b', Finset.mem_cons_of_mem hb', hle⟩

lemma finset_inf_le_gen {X : Type v} {x : X} (A : Finset (FL X)) (hA : A.Nonempty)
    (h : A.inf' hA id ≤ gen x) : ∃ a ∈ A, a ≤ gen x := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simpa using h⟩
  | cons a s has hs ih =>
      rw [Finset.inf'_cons hs] at h
      rcases inf_le_gen h with ha | hs'
      · exact ⟨a, Finset.mem_cons_self a s, ha⟩
      · obtain ⟨a', ha', hle⟩ := ih hs'
        exact ⟨a', Finset.mem_cons_of_mem ha', hle⟩

/-- Minimum term size of an element of `FL X`. -/
noncomputable def ml {X : Type v} (w : FL X) : ℕ :=
  sInf { n : ℕ | ∃ t : Term X, mk t = w ∧ t.size = n }

lemma exists_min_term {X : Type v} (w : FL X) :
    ∃ t : Term X, mk t = w ∧ t.size = ml w ∧ ∀ t' : Term X, mk t' = w → t.size ≤ t'.size := by
  obtain ⟨t₀, ht₀⟩ := mk_surjective w
  have hne : { n : ℕ | ∃ t : Term X, mk t = w ∧ t.size = n }.Nonempty :=
    ⟨t₀.size, t₀, ht₀, rfl⟩
  obtain ⟨t, htw, hts⟩ := Nat.sInf_mem hne
  refine ⟨t, htw, hts, fun t' ht' => ?_⟩
  rw [hts]
  exact Nat.sInf_le ⟨t', ht', rfl⟩

lemma ml_le_size {X : Type v} (t : Term X) : ml (mk t) ≤ t.size :=
  Nat.sInf_le ⟨t, rfl, rfl⟩

@[simp] lemma ml_dual {X : Type v} (w : FL X) : ml (dual w) = ml w := by
  obtain ⟨t, htw, hts, _⟩ := exists_min_term w
  obtain ⟨s, hsw, hss, _⟩ := exists_min_term (dual w)
  apply le_antisymm
  · have htd : mk t.dual = dual w := by rw [← dual_mk, htw]
    have h := ml_le_size t.dual
    rw [htd, Term.size_dual, hts] at h
    exact h
  · have hsd : mk s.dual = w := by
      have := congrArg dual hsw
      rw [dual_mk, dual_dual] at this
      exact this
    have h := ml_le_size s.dual
    rw [hsd, Term.size_dual, hss] at h
    exact h

/-- A canonical join representation of `w : FL X`. -/
structure IsCanonJoin {X : Type v} (w : FL X) (J : Finset (FL X)) : Prop where
  nonempty : J.Nonempty
  card_ge : 2 ≤ J.card
  sup_eq : J.sup' nonempty id = w
  antichain : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → a = b
  smaller : ∀ a ∈ J, ml a < ml w
  canon_elem : ∀ a ∈ J, (∃ x, a = gen x) ∨
    ∃ (M : Finset (FL X)) (hM : M.Nonempty), M.inf' hM id = a ∧ ∀ m ∈ M, ¬ (m ≤ w)

/-- A canonical meet representation of `w : FL X`. -/
structure IsCanonMeet {X : Type v} (w : FL X) (M : Finset (FL X)) : Prop where
  nonempty : M.Nonempty
  card_ge : 2 ≤ M.card
  inf_eq : M.inf' nonempty id = w
  antichain : ∀ a ∈ M, ∀ b ∈ M, a ≤ b → a = b
  smaller : ∀ a ∈ M, ml a < ml w
  canon_elem : ∀ a ∈ M, (∃ x, a = gen x) ∨
    ∃ (J : Finset (FL X)) (hJ : J.Nonempty), J.sup' hJ id = a ∧ ∀ j ∈ J, ¬ (w ≤ j)

lemma dual_finset_inf' {X : Type v} (S : Finset (FL X)) (hS : S.Nonempty) [DecidableEq (FL X)] :
    (S.image dual).sup' (hS.image dual) id = dual (S.inf' hS id) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    change dual a ≤ dual (S.inf' hS id)
    rw [dual_le_dual]
    exact Finset.inf'_le (f := id) ha
  · rw [← dual_le_dual, dual_dual, Finset.le_inf'_iff]
    intro a ha
    change dual ((S.image dual).sup' (hS.image dual) id) ≤ a
    rw [← dual_le_dual, dual_dual]
    exact Finset.le_sup' (f := id) (Finset.mem_image_of_mem dual ha)

lemma dual_finset_sup' {X : Type v} (S : Finset (FL X)) (hS : S.Nonempty) [DecidableEq (FL X)] :
    (S.image dual).inf' (hS.image dual) id = dual (S.sup' hS id) := by
  apply le_antisymm
  · rw [← dual_le_dual, dual_dual, Finset.sup'_le_iff]
    intro a ha
    rw [← dual_le_dual, dual_dual]
    exact Finset.inf'_le (f := id) (Finset.mem_image_of_mem dual ha)
  · rw [Finset.le_inf'_iff]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    change dual (S.sup' hS id) ≤ dual a
    rw [dual_le_dual]
    exact Finset.le_sup' (f := id) ha

lemma isCanonMeet_iff_dual {X : Type v} {w : FL X} {M : Finset (FL X)} [DecidableEq (FL X)] :
    IsCanonMeet w M ↔ IsCanonJoin (dual w) (M.image dual) := by
  constructor
  · intro h
    have hne : (M.image dual).Nonempty := h.nonempty.image dual
    have hcard : (M.image dual).card = M.card :=
      Finset.card_image_of_injective M (fun a b hab => by
        have := congrArg dual hab; simpa using this)
    refine ⟨hne, hcard ▸ h.card_ge, ?_, ?_, ?_, ?_⟩
    · rw [dual_finset_inf' M h.nonempty, h.inf_eq]
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      rw [dual_le_dual] at huv
      exact congrArg dual (h.antichain b hb a ha huv).symm
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      simp [h.smaller a ha]
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rcases h.canon_elem a ha with ⟨x, rfl⟩ | ⟨J, hJ, hJeq, hJnot⟩
      · left; exact ⟨x, by simp⟩
      · right
        refine ⟨J.image dual, hJ.image dual, ?_, ?_⟩
        · rw [dual_finset_sup' J hJ, hJeq]
        · intro m hm
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          rw [dual_le_dual]
          exact hJnot j hj
  · intro h
    have hne : M.Nonempty := by
      obtain ⟨y, hy⟩ := h.nonempty
      obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hy
      exact ⟨a, ha⟩
    have hcard : (M.image dual).card = M.card :=
      Finset.card_image_of_injective M (fun a b hab => by
        have := congrArg dual hab; simpa using this)
    refine ⟨hne, hcard ▸ h.card_ge, ?_, ?_, ?_, ?_⟩
    · have h1 := dual_finset_inf' M hne
      rw [h.sup_eq] at h1
      have := congrArg dual h1
      simpa using this.symm
    · intro a ha b hb hab
      have h1 := h.antichain (dual b) (Finset.mem_image_of_mem dual hb)
        (dual a) (Finset.mem_image_of_mem dual ha) (dual_le_dual.mpr hab)
      have := congrArg dual h1; simpa using this.symm
    · intro a ha
      have h1 := h.smaller (dual a) (Finset.mem_image_of_mem dual ha)
      simpa using h1
    · intro a ha
      rcases h.canon_elem (dual a) (Finset.mem_image_of_mem dual ha) with ⟨x, hx⟩ | ⟨N, hN, hNeq, hNnot⟩
      · left; exact ⟨x, by have := congrArg dual hx; simpa using this⟩
      · right
        refine ⟨N.image dual, hN.image dual, ?_, ?_⟩
        · rw [dual_finset_inf' N hN, hNeq, dual_dual]
        · intro j hj
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          intro hwj
          apply hNnot m hm
          rw [← dual_le_dual, dual_dual]
          exact hwj

lemma list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
          exact congrArg (a :: ·) (ih (by omega))

/-- Helper: build a canonical join from a minimal-size `Term.sup` term. -/
lemma isCanonJoin_of_min_sup {X : Type v} {w : FL X} {s₁ s₂ : Term X}
    (htw : mk (Term.sup s₁ s₂) = w)
    (hmin : ∀ t' : Term X, mk t' = w → (Term.sup s₁ s₂).size ≤ t'.size) :
    ∃ J : Finset (FL X), IsCanonJoin w J := by
  classical
  set t := Term.sup s₁ s₂ with ht_def
  set L := t.flattenSup with hL_def
  have hLne : L ≠ [] := t.flattenSup_ne_nil
  have hLlen : 2 ≤ L.length := by
    have h1 := s₁.flattenSup_ne_nil
    have h2 := s₂.flattenSup_ne_nil
    have : L = s₁.flattenSup ++ s₂.flattenSup := rfl
    rw [this, List.length_append]
    have := List.length_pos_of_ne_nil h1
    have := List.length_pos_of_ne_nil h2
    omega
  let J : Finset (FL X) := (L.map mk).toFinset
  have hJne : J.Nonempty := by
    obtain ⟨a, rest, hL⟩ := List.exists_cons_of_ne_nil hLne
    exact ⟨mk a, by simp [J, hL]⟩
  have hsup : J.sup' hJne id = w := by
    rw [← htw, ← mk_joinList_flattenSup t]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro y hy
      simp only [J, List.mem_toFinset, List.mem_map] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      exact mem_le_joinList hLne hs
    · rw [list_sup_le]
      intro s hs
      exact Finset.le_sup' (f := id) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
  have hdrop_ne : ∀ (i : Fin L.length), L.eraseIdx i ≠ [] := by
    intro i hnil
    have := congrArg List.length hnil
    rw [List.length_eraseIdx_of_lt i.isLt] at this
    simp at this; omega
  have hdrop_lt : ∀ (i : Fin L.length),
      (Term.joinList (L.eraseIdx i) (hdrop_ne i)).size < t.size := by
    intro i
    have h1 := Term.size_joinList (L.eraseIdx i) (hdrop_ne i)
    have h2 : (L.map Term.size).sum + L.length = t.size + 1 := Term.flattenSup_size_sum t
    have hlen : (L.eraseIdx i).length + 1 = L.length := by
      rw [List.length_eraseIdx_of_lt i.isLt]; omega
    have hsum : ((L.eraseIdx i).map Term.size).sum + (L[i.val]).size = (L.map Term.size).sum := by
      have hsplit := list_split_at L i.isLt
      have herase : L.eraseIdx i = L.take i ++ L.drop (i + 1) := by
        rw [List.eraseIdx_eq_take_drop_succ]
      conv_rhs => rw [hsplit]
      rw [herase, List.map_append, List.map_append, List.map_cons,
          List.sum_append, List.sum_append, List.sum_cons]
      omega
    have hpos := (L[i.val]).size_pos
    omega
  have hnot_le_rest : ∀ (i : Fin L.length),
      ¬ (mk L[i] ≤ mk (Term.joinList (L.eraseIdx i) (hdrop_ne i))) := by
    intro i hle
    have ht'w : mk (Term.joinList (L.eraseIdx i) (hdrop_ne i)) = w := by
      rw [← htw, ← mk_joinList_flattenSup t]
      apply le_antisymm
      · rw [list_sup_le]
        intro s hs
        exact mem_le_joinList hLne (List.mem_of_mem_eraseIdx hs)
      · rw [list_sup_le]
        intro s hs
        rw [← hL_def] at hs
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
        by_cases hji : j = i.val
        · subst hji; exact hle
        · refine mem_le_joinList (hdrop_ne i) ?_
          rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
          by_cases hlt : j < i.val
          · left; exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
          · right
            have hgt : i.val + 1 ≤ j := by omega
            exact List.mem_drop_iff_getElem.mpr ⟨j - (i.val + 1), by omega, by congr 1; omega⟩
    have hge := hmin (Term.joinList (L.eraseIdx i) (hdrop_ne i)) ht'w
    have hlt := hdrop_lt i
    omega
  have hincomp : ∀ (i j : Fin L.length), mk L[i] ≤ mk L[j] → i = j := by
    intro i j hle
    by_contra hne
    apply hnot_le_rest i
    refine hle.trans (mem_le_joinList (hdrop_ne i) ?_)
    rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
    by_cases hlt : j.val < i.val
    · left; exact List.mem_take_iff_getElem.mpr ⟨j.val, by omega, rfl⟩
    · right
      have hgt : i.val + 1 ≤ j.val := by omega
      exact List.mem_drop_iff_getElem.mpr ⟨j.val - (i.val + 1), by omega, by congr 1; omega⟩
  have hcard : 2 ≤ J.card := by
    have hinj : Function.Injective (fun i : Fin L.length => mk L[i]) := by
      intro i j h; exact hincomp i j h.le
    have hsub : (Finset.univ.image (fun i : Fin L.length => mk L[i])) ⊆ J := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [J, List.mem_toFinset, List.mem_map]
      exact ⟨L[i], List.getElem_mem i.isLt, rfl⟩
    calc 2 ≤ L.length := hLlen
      _ = (Finset.univ : Finset (Fin L.length)).card := by simp
      _ = (Finset.univ.image (fun i : Fin L.length => mk L[i])).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ J.card := Finset.card_le_card hsub
  have hantichain : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → a = b := by
    intro a ha b hb hab
    simp only [J, List.mem_toFinset, List.mem_map] at ha hb
    obtain ⟨sa, hsa, rfl⟩ := ha
    obtain ⟨sb, hsb, rfl⟩ := hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsa
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsb
    have hij := hincomp ⟨i, hi⟩ ⟨j, hj⟩ hab
    cases hij; rfl
  have hsmaller : ∀ a ∈ J, ml a < ml w := by
    intro a ha
    simp only [J, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    have hmlw : ml w = t.size := by
      obtain ⟨t', ht'w, ht's, hmin'⟩ := exists_min_term w
      have h1 := hmin t' ht'w
      have h2 := hmin' t htw
      omega
    rw [hmlw]
    refine (ml_le_size s).trans_lt ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    have hsum : (L.map Term.size).sum + L.length = t.size + 1 := Term.flattenSup_size_sum t
    have hsplit := list_split_at L hi
    have hmem : L[i].size ≤ (L.map Term.size).sum := by
      conv_rhs => rw [hsplit]
      rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    omega
  have hcanon : ∀ a ∈ J, (∃ x, a = gen x) ∨
      ∃ (M : Finset (FL X)) (hM : M.Nonempty), M.inf' hM id = a ∧ ∀ m ∈ M, ¬ (m ≤ w) := by
    intro a ha
    simp only [J, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    cases s with
    | var x => left; exact ⟨x, rfl⟩
    | sup u v => exact absurd rfl (Term.flattenSup_not_sup hs u v)
    | inf u v =>
        right
        set sInf := Term.inf u v with hsInf_def
        set N := sInf.flattenInf with hN_def
        have hNne : N ≠ [] := sInf.flattenInf_ne_nil
        let M : Finset (FL X) := (N.map mk).toFinset
        have hMne : M.Nonempty := by
          obtain ⟨m, rest, hN⟩ := List.exists_cons_of_ne_nil hNne
          exact ⟨mk m, by simp [M, hN]⟩
        refine ⟨M, hMne, ?_, ?_⟩
        · have hinf_eq : M.inf' hMne id = mk sInf := by
            apply le_antisymm
            · have : ∀ (r : Term X), (∀ m ∈ r.flattenInf, M.inf' hMne id ≤ mk m) →
                  M.inf' hMne id ≤ mk r := by
                intro r hr
                induction r with
                | var _ => exact hr _ (by simp [Term.flattenInf])
                | sup _ _ => exact hr _ (by simp [Term.flattenInf])
                | inf r₁ r₂ ih1 ih2 =>
                    rw [mk_inf]
                    exact le_inf (ih1 (fun m hm => hr m (by simp [Term.flattenInf, hm])))
                      (ih2 (fun m hm => hr m (by simp [Term.flattenInf, hm])))
              exact this sInf (fun m hm => Finset.inf'_le (f := id)
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)))
            · rw [Finset.le_inf'_iff]
              intro y hy
              simp only [M, List.mem_toFinset, List.mem_map] at hy
              obtain ⟨m, hm, rfl⟩ := hy
              have : ∀ (r : Term X), m ∈ r.flattenInf → mk r ≤ mk m := by
                intro r hr
                induction r with
                | var _ => simp [Term.flattenInf] at hr; subst hr; exact le_rfl
                | sup _ _ => simp [Term.flattenInf] at hr; subst hr; exact le_rfl
                | inf r₁ r₂ ih1 ih2 =>
                    simp only [Term.flattenInf, List.mem_append] at hr
                    rw [mk_inf]
                    rcases hr with h | h
                    · exact inf_le_left.trans (ih1 h)
                    · exact inf_le_right.trans (ih2 h)
              exact this sInf hm
          exact hinf_eq
        · intro y hy hle
          simp only [M, List.mem_toFinset, List.mem_map] at hy
          obtain ⟨m, hm, rfl⟩ := hy
          have hms_lt : m.size < sInf.size := by
            have hNlen : 2 ≤ N.length := by
              have h1 := u.flattenInf_ne_nil
              have h2 := v.flattenInf_ne_nil
              have : N = u.flattenInf ++ v.flattenInf := by simp [N, sInf, Term.flattenInf]
              rw [this, List.length_append]
              have := List.length_pos_of_ne_nil h1
              have := List.length_pos_of_ne_nil h2
              omega
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
            have hsum : (N.map Term.size).sum + N.length = sInf.size + 1 := Term.flattenInf_size_sum sInf
            have hsplit := list_split_at N hk
            have hle_sum : N[k].size + 1 ≤ (N.map Term.size).sum := by
              conv_rhs => rw [hsplit]
              rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              have : 1 ≤ ((N.take k).map Term.size).sum + ((N.drop (k + 1)).map Term.size).sum := by
                have hlen_rest : 1 ≤ (N.take k).length + (N.drop (k + 1)).length := by
                  rw [List.length_take, List.length_drop]; omega
                by_cases htk : 0 < (N.take k).length
                · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos htk)
                  rw [hx, List.map_cons, List.sum_cons]; have := x.size_pos; omega
                · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < (N.drop (k + 1)).length))
                  rw [hx, List.map_cons, List.sum_cons]; have := x.size_pos; omega
              omega
            omega
          obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hs
          set L' := L.set i m with hL'_def
          have hL'ne : L' ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            rw [hL'_def, List.length_set, List.length_nil] at this
            omega
          have hsm : mk sInf ≤ mk m := by
            have : ∀ (r : Term X), m ∈ r.flattenInf → mk r ≤ mk m := by
              intro r hr
              induction r with
              | var _ => simp [Term.flattenInf] at hr; subst hr; exact le_rfl
              | sup _ _ => simp [Term.flattenInf] at hr; subst hr; exact le_rfl
              | inf r₁ r₂ ih1 ih2 =>
                  simp only [Term.flattenInf, List.mem_append] at hr
                  rw [mk_inf]
                  rcases hr with h | h
                  · exact inf_le_left.trans (ih1 h)
                  · exact inf_le_right.trans (ih2 h)
            exact this sInf hm
          have ht'w : mk (Term.joinList L' hL'ne) = w := by
            apply le_antisymm
            · rw [list_sup_le]
              intro z hz
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
              have hjL : j < L.length := by simpa [L'] using hj
              by_cases hji : j = i
              · subst hji; simpa [L'] using hle
              · have hget : L'[j] = L[j] := by
                  simp only [L']; exact List.getElem_set_ne (Ne.symm hji) (by simpa [L'] using hj)
                rw [hget, ← htw, ← mk_joinList_flattenSup t]
                exact mem_le_joinList hLne (List.getElem_mem hjL)
            · rw [← htw, ← mk_joinList_flattenSup t, list_sup_le]
              intro z hz
              rw [← hL_def] at hz
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
              by_cases hji : j = i
              · subst hji
                rw [his]
                refine hsm.trans (mem_le_joinList hL'ne ?_)
                exact List.mem_iff_getElem.mpr ⟨j, by simp [L', hj], by simp [L']⟩
              · refine mem_le_joinList hL'ne ?_
                exact List.mem_iff_getElem.mpr ⟨j, by simp [L', hj], by
                  simp only [L']; exact List.getElem_set_ne (Ne.symm hji) (by simp [hj])⟩
          have hsize_lt : (Term.joinList L' hL'ne).size < t.size := by
            have h1 := Term.size_joinList L' hL'ne
            have h2 : (L.map Term.size).sum + L.length = t.size + 1 := Term.flattenSup_size_sum t
            have hlen' : L'.length = L.length := List.length_set
            have hsum' : (L'.map Term.size).sum + sInf.size = (L.map Term.size).sum + m.size := by
              have hsplit := list_split_at L hi
              have hset : L' = L.take i ++ m :: L.drop (i + 1) := by
                have hsplit' := list_split_at L' (by rw [hlen']; exact hi)
                have htake : L'.take i = L.take i := by
                  refine List.ext_getElem (by simp [L']) fun j hj1 hj2 => ?_
                  simp only [List.getElem_take, L']
                  exact List.getElem_set_ne (by simp [L'] at hj1; omega) (by simp [L'] at hj1; simp; omega)
                have hdrop : L'.drop (i + 1) = L.drop (i + 1) := by
                  refine List.ext_getElem (by simp [L']) fun j hj1 hj2 => ?_
                  simp only [List.getElem_drop, L']
                  exact List.getElem_set_ne (by omega) (by simp at hj2; simp; omega)
                have hmid : L'[i]'(by rw [hlen']; exact hi) = m := by simp [L']
                rw [hsplit', htake, hdrop, hmid]
              rw [hset]
              conv_rhs => rw [hsplit]
              rw [his, List.map_append, List.map_append, List.map_cons, List.map_cons,
                  List.sum_append, List.sum_append, List.sum_cons, List.sum_cons]
              omega
            omega
          have hge := hmin (Term.joinList L' hL'ne) ht'w
          omega
  exact ⟨J, hJne, hcard, hsup, hantichain, hsmaller, hcanon⟩

/-- Trichotomy for every element of `FL X`: generator, canonical join, or canonical meet. -/
lemma trichotomy {X : Type v} (w : FL X) :
    (∃ x, w = gen x) ∨ (∃ J, IsCanonJoin w J) ∨ (∃ M, IsCanonMeet w M) := by
  classical
  obtain ⟨t, htw, _, hmin⟩ := exists_min_term w
  cases t with
  | var x => left; exact ⟨x, htw.symm⟩
  | sup s₁ s₂ => right; left; exact isCanonJoin_of_min_sup htw hmin
  | inf s₁ s₂ =>
      right; right
      have htw' : mk (Term.sup s₁.dual s₂.dual) = dual w := by
        simpa [Term.dual] using congrArg dual htw
      have hmin' : ∀ t' : Term X, mk t' = dual w → (Term.sup s₁.dual s₂.dual).size ≤ t'.size := by
        intro t' ht'
        have ht'' : mk t'.dual = w := by have := congrArg dual ht'; simpa using this
        have h := hmin t'.dual ht''
        simpa [Term.dual, Term.size] using h
      obtain ⟨J, hJ⟩ := isCanonJoin_of_min_sup htw' hmin'
      refine ⟨J.image dual, (isCanonMeet_iff_dual).mpr ?_⟩
      have himg : (J.image dual).image dual = J := by
        ext a; simp
      rw [himg]; exact hJ

/-- Disjointness of trichotomy cases: a generator cannot be a proper join or meet,
and no element is both a proper join and a proper meet. -/
lemma not_gen_of_isCanonJoin {X : Type v} {w : FL X} {J : Finset (FL X)}
    (hJ : IsCanonJoin w J) : ¬ ∃ x, w = gen x := by
  rintro ⟨x, rfl⟩
  obtain ⟨b, hb, hxb⟩ := gen_le_finset_sup J hJ.nonempty hJ.sup_eq.symm.le
  have hbx : b ≤ gen x := hJ.sup_eq ▸ Finset.le_sup' id hb
  have hbeqx : b = gen x := le_antisymm hbx hxb
  -- Since card ≥ 2, pick another c ∈ J, c ≠ b
  obtain ⟨c, hc, hcb⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hJ.card_ge) b
  have hcb' : c ≤ b := hbeqx ▸ (hJ.sup_eq ▸ Finset.le_sup' id hc)
  exact hcb (hJ.antichain c hc b hb hcb')

lemma not_gen_of_isCanonMeet {X : Type v} {w : FL X} {M : Finset (FL X)}
    (hM : IsCanonMeet w M) : ¬ ∃ x, w = gen x := by
  classical
  rintro ⟨x, rfl⟩
  exact not_gen_of_isCanonJoin (isCanonMeet_iff_dual.mp hM) ⟨x, by simp⟩

lemma not_canonJoin_and_canonMeet {X : Type v} {w : FL X} {J M : Finset (FL X)}
    (hJ : IsCanonJoin w J) (hM : IsCanonMeet w M) : False := by
  have hle : M.inf' hM.nonempty id ≤ J.sup' hJ.nonempty id := by
    rw [hM.inf_eq, hJ.sup_eq]
  rcases whitman_finset_inf_sup M J hM.nonempty hJ.nonempty hle with ⟨m, hm, hmw⟩ | ⟨j, hj, hwj⟩
  · rw [hJ.sup_eq] at hmw
    have hm_eq : m = w := le_antisymm hmw (hM.inf_eq ▸ Finset.inf'_le id hm)
    obtain ⟨m', hm', hne⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hM.card_ge) m
    exact hne (hM.antichain m hm m' hm' (hm_eq ▸ hM.inf_eq ▸ Finset.inf'_le id hm')).symm
  · rw [hM.inf_eq] at hwj
    have hj_eq : j = w := le_antisymm (hJ.sup_eq ▸ Finset.le_sup' id hj) hwj
    obtain ⟨j', hj', hne⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hJ.card_ge) j
    exact hne (hJ.antichain j' hj' j hj (hj_eq ▸ hJ.sup_eq ▸ Finset.le_sup' id hj'))

lemma emb_map_finset_sup' {Y : Type v} {X : Type w} (e : Emb Y X)
    (S : Finset (FL Y)) (hS : S.Nonempty) [DecidableEq (FL X)] :
    (S.image e).sup' (hS.image e) id = e (S.sup' hS id) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s has hs ih =>
      have himg : (Finset.cons a s has).image e = insert (e a) (s.image e) := by
        ext x; simp
      rw [Finset.sup'_cons hs, e.map_sup, ← ih]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro y hy
        rw [himg, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact le_sup_left
        · exact (Finset.le_sup' (f := id) hy).trans le_sup_right
      · refine sup_le ?_ ?_
        · exact Finset.le_sup' (f := id) (by rw [himg]; exact Finset.mem_insert_self _ _)
        · rw [Finset.sup'_le_iff]
          intro y hy
          exact Finset.le_sup' (f := id) (by rw [himg]; exact Finset.mem_insert_of_mem hy)

lemma emb_map_finset_inf' {Y : Type v} {X : Type w} (e : Emb Y X)
    (S : Finset (FL Y)) (hS : S.Nonempty) [DecidableEq (FL X)] :
    (S.image e).inf' (hS.image e) id = e (S.inf' hS id) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s has hs ih =>
      have himg : (Finset.cons a s has).image e = insert (e a) (s.image e) := by
        ext x; simp
      rw [Finset.inf'_cons hs, e.map_inf, ← ih]
      apply le_antisymm
      · refine le_inf ?_ ?_
        · exact Finset.inf'_le (f := id) (by rw [himg]; exact Finset.mem_insert_self _ _)
        · rw [Finset.le_inf'_iff]
          intro y hy
          exact Finset.inf'_le (f := id) (by rw [himg]; exact Finset.mem_insert_of_mem hy)
      · rw [Finset.le_inf'_iff]
        intro y hy
        rw [himg, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact inf_le_left
        · exact inf_le_right.trans (Finset.inf'_le (f := id) hy)

/-- **Canonical Joinand Preservation Theorem**:
Under any lattice embedding `h : FL Y ↪ FL X`, if `w ∈ FL Y` has canonical join `J`,
then `h w` has a canonical join `J'`, and for every non-generator `a ∈ J`, `h a ∈ J'`! -/
lemma emb_isCanonJoin {Y : Type v} {X : Type w} (e : Emb Y X) {w : FL Y} {J : Finset (FL Y)}
    (hJ : IsCanonJoin w J) :
    ∃ J' : Finset (FL X), IsCanonJoin (e w) J' ∧
      ∀ a ∈ J, (¬ ∃ y, a = gen y) → e a ∈ J' := by
  classical
  have heJ_sup : (J.image e).sup' (hJ.nonempty.image e) id = e w := by
    rw [emb_map_finset_sup' e J hJ.nonempty, hJ.sup_eq]
  have heJ_card : 2 ≤ (J.image e).card := by
    rw [Finset.card_image_of_injective J e.inj]; exact hJ.card_ge
  have hnot_gen : ¬ ∃ x, e w = gen x := by
    rintro ⟨x, hx⟩
    obtain ⟨b, hb, hxb⟩ := gen_le_finset_sup (J.image e) (hJ.nonempty.image e) (hx ▸ heJ_sup.symm.le)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have haeq : e a = e w := le_antisymm (e.le_iff.mpr (hJ.sup_eq ▸ Finset.le_sup' id ha)) (hx ▸ hxb)
    have ha_eq : a = w := e.inj haeq
    obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hJ.card_ge) a
    exact hca (hJ.antichain c hc a ha (ha_eq ▸ hJ.sup_eq ▸ Finset.le_sup' id hc))
  have hnot_meet : ¬ ∃ M', IsCanonMeet (e w) M' := by
    rintro ⟨M', hM'⟩
    have hle : M'.inf' hM'.nonempty id ≤ (J.image e).sup' (hJ.nonempty.image e) id := by
      rw [hM'.inf_eq, heJ_sup]
    rcases whitman_finset_inf_sup M' (J.image e) hM'.nonempty (hJ.nonempty.image e) hle with
      ⟨m, hm, hmw⟩ | ⟨b, hb, hwb⟩
    · rw [heJ_sup] at hmw
      have hm_eq : m = e w := le_antisymm hmw (hM'.inf_eq ▸ Finset.inf'_le id hm)
      obtain ⟨m', hm', hne⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hM'.card_ge) m
      exact hne (hM'.antichain m hm m' hm' (hm_eq ▸ hM'.inf_eq ▸ Finset.inf'_le id hm')).symm
    · rw [hM'.inf_eq] at hwb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have ha_eq : a = w := e.inj (le_antisymm (e.le_iff.mpr (hJ.sup_eq ▸ Finset.le_sup' id ha)) hwb)
      obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hJ.card_ge) a
      exact hca (hJ.antichain c hc a ha (ha_eq ▸ hJ.sup_eq ▸ Finset.le_sup' id hc))
  rcases trichotomy (e w) with hgen | ⟨J', hJ'⟩ | hmeet
  · exact absurd hgen hnot_gen
  · refine ⟨J', hJ', ?_⟩
    intro a ha hanotgen
    -- Step 1: `a` is a canonical meet `M.inf' = a` with `∀ m ∈ M, ¬ (m ≤ w)`.
    rcases hJ.canon_elem a ha with hgen | ⟨M, hM, hMeq, hMnot⟩
    · exact absurd hgen hanotgen
    -- Step 2: `e a = (M.image e).inf' ≤ e w = J'.sup'`.
    have heM_inf : (M.image e).inf' (hM.image e) id = e a := by
      rw [emb_map_finset_inf' e M hM, hMeq]
    have hle1 : (M.image e).inf' (hM.image e) id ≤ J'.sup' hJ'.nonempty id := by
      rw [heM_inf, hJ'.sup_eq]
      exact e.le_iff.mpr (hJ.sup_eq ▸ Finset.le_sup' id ha)
    rcases whitman_finset_inf_sup (M.image e) J' (hM.image e) hJ'.nonempty hle1 with
      ⟨em, hem, hle⟩ | ⟨j', hj', heaj'⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hem
      rw [hJ'.sup_eq, e.le_iff] at hle
      exact absurd hle (hMnot m hm)
    -- Step 3: `j' ∈ J'` satisfies `j' ≤ e w = (J.image e).sup'`, so `∃ a' ∈ J, j' ≤ e a'`.
    have hj'_le_ea' : ∃ a' ∈ J, j' ≤ e a' := by
      rcases hJ'.canon_elem j' hj' with ⟨x, rfl⟩ | ⟨N, hN, hNeq, hNnot⟩
      · obtain ⟨b, hb, hxb⟩ := gen_le_finset_sup (J.image e) (hJ.nonempty.image e)
          (heJ_sup.symm ▸ hJ'.sup_eq ▸ Finset.le_sup' id hj')
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hb
        exact ⟨a', ha', hxb⟩
      · have hle2 : N.inf' hN id ≤ (J.image e).sup' (hJ.nonempty.image e) id := by
          rw [hNeq, heJ_sup]
          exact hJ'.sup_eq ▸ Finset.le_sup' id hj'
        rcases whitman_finset_inf_sup N (J.image e) hN (hJ.nonempty.image e) hle2 with
          ⟨n, hn, hnw⟩ | ⟨b, hb, hj'b⟩
        · rw [heJ_sup] at hnw; exact absurd hnw (hNnot n hn)
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hb
          exact ⟨a', ha', hNeq ▸ hj'b⟩
    obtain ⟨a', ha', hj'a'⟩ := hj'_le_ea'
    rw [heM_inf] at heaj'
    have haa' : a ≤ a' := e.le_iff.mp (heaj'.trans hj'a')
    have ha_eq : a = a' := hJ.antichain a ha a' ha' haa'
    subst ha_eq
    have heq : e a = j' := le_antisymm heaj' hj'a'
    exact heq ▸ hj'
  · exact absurd hmeet hnot_meet

/-- Dual: Canonical Meetand Preservation! -/
lemma emb_isCanonMeet {Y : Type v} {X : Type w} (e : Emb Y X) {w : FL Y} {M : Finset (FL Y)}
    (hM : IsCanonMeet w M) :
    ∃ M' : Finset (FL X), IsCanonMeet (e w) M' ∧
      ∀ a ∈ M, (¬ ∃ y, a = gen y) → e a ∈ M' := by
  classical
  -- Apply `emb_isCanonJoin` to the dual embedding `dual ∘ e ∘ dual`!
  let ed : Emb Y X :=
    { hom :=
        { toFun := fun a => FL.dual (e (FL.dual a))
          map_sup' := fun a b => by simp [e.map_inf]
          map_inf' := fun a b => by simp [e.map_sup] }
      inj := fun a b hab => by
        have h1 : e (FL.dual a) = e (FL.dual b) := by
          have := congrArg FL.dual hab; simpa using this
        have h2 := e.inj h1
        have := congrArg FL.dual h2; simpa using this }
  have hJ := isCanonMeet_iff_dual.mp hM
  obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin ed hJ
  have hedw : ed (FL.dual w) = FL.dual (e w) := by simp [ed]
  rw [hedw] at hJ'
  refine ⟨J'.image FL.dual, isCanonMeet_iff_dual.mpr (by
    have : (J'.image FL.dual).image FL.dual = J' := by ext u; simp
    rw [this]; exact hJ'), ?_⟩
  intro a ha hanotgen
  have hda : FL.dual a ∈ M.image FL.dual := Finset.mem_image_of_mem FL.dual ha
  have hdanotgen : ¬ ∃ y, FL.dual a = gen y := by
    rintro ⟨y, hy⟩; apply hanotgen; exact ⟨y, by have := congrArg FL.dual hy; simpa using this⟩
  have hmem := hpres (FL.dual a) hda hdanotgen
  have heda : ed (FL.dual a) = FL.dual (e a) := by simp [ed]
  rw [heda] at hmem
  exact Finset.mem_image.mpr ⟨FL.dual (e a), hmem, by simp⟩

/-- Uniqueness of canonical joinands (applying `emb_isCanonJoin` to `Emb.id` plus generators!). -/
lemma isCanonJoin_unique {X : Type v} {w : FL X} {J₁ J₂ : Finset (FL X)}
    (h₁ : IsCanonJoin w J₁) (h₂ : IsCanonJoin w J₂) : J₁ = J₂ := by
  ext a
  constructor
  · intro ha
    by_cases hgen : ∃ x, a = gen x
    · obtain ⟨x, rfl⟩ := hgen
      obtain ⟨b, hb, hxb⟩ := gen_le_finset_sup J₂ h₂.nonempty (h₂.sup_eq.symm ▸ h₁.sup_eq ▸ Finset.le_sup' id ha)
      -- Now `b ≤ w = J₁.sup'`
      have hb_le : ∃ c ∈ J₁, b ≤ c := by
        rcases h₂.canon_elem b hb with ⟨y, rfl⟩ | ⟨N, hN, hNeq, hNnot⟩
        · exact gen_le_finset_sup J₁ h₁.nonempty (h₁.sup_eq.symm ▸ h₂.sup_eq ▸ Finset.le_sup' id hb)
        · have hle : N.inf' hN id ≤ J₁.sup' h₁.nonempty id := by
            rw [hNeq, h₁.sup_eq]; exact h₂.sup_eq ▸ Finset.le_sup' id hb
          rcases whitman_finset_inf_sup N J₁ hN h₁.nonempty hle with ⟨n, hn, hnw⟩ | ⟨c, hc, hbc⟩
          · rw [h₁.sup_eq] at hnw; exact absurd hnw (hNnot n hn)
          · exact ⟨c, hc, hNeq ▸ hbc⟩
      obtain ⟨c, hc, hbc⟩ := hb_le
      have hxc := h₁.antichain (gen x) ha c hc (hxb.trans hbc)
      subst hxc
      exact (le_antisymm hxb hbc) ▸ hb
    · obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin (Emb.id X) h₁
      -- Directly run the 3-line sandwich against `J₂`!
      rcases h₁.canon_elem a ha with h | ⟨M, hM, hMeq, hMnot⟩
      · exact absurd h hgen
      · have hle : M.inf' hM id ≤ J₂.sup' h₂.nonempty id := by
          rw [hMeq, h₂.sup_eq]; exact h₁.sup_eq ▸ Finset.le_sup' id ha
        rcases whitman_finset_inf_sup M J₂ hM h₂.nonempty hle with ⟨m, hm, hmw⟩ | ⟨b, hb, hab⟩
        · rw [h₂.sup_eq] at hmw; exact absurd hmw (hMnot m hm)
        · rw [hMeq] at hab
          have hb_le : ∃ c ∈ J₁, b ≤ c := by
            rcases h₂.canon_elem b hb with ⟨y, rfl⟩ | ⟨N, hN, hNeq, hNnot⟩
            · exact gen_le_finset_sup J₁ h₁.nonempty (h₁.sup_eq.symm ▸ h₂.sup_eq ▸ Finset.le_sup' id hb)
            · have hle2 : N.inf' hN id ≤ J₁.sup' h₁.nonempty id := by
                rw [hNeq, h₁.sup_eq]; exact h₂.sup_eq ▸ Finset.le_sup' id hb
              rcases whitman_finset_inf_sup N J₁ hN h₁.nonempty hle2 with ⟨n, hn, hnw⟩ | ⟨c, hc, hbc⟩
              · rw [h₁.sup_eq] at hnw; exact absurd hnw (hNnot n hn)
              · exact ⟨c, hc, hNeq ▸ hbc⟩
          obtain ⟨c, hc, hbc⟩ := hb_le
          have hac := h₁.antichain a ha c hc (hab.trans hbc)
          subst hac
          exact (le_antisymm hab hbc) ▸ hb
  · intro ha
    by_cases hgen : ∃ x, a = gen x
    · obtain ⟨x, rfl⟩ := hgen
      obtain ⟨b, hb, hxb⟩ := gen_le_finset_sup J₁ h₁.nonempty (h₁.sup_eq.symm ▸ h₂.sup_eq ▸ Finset.le_sup' id ha)
      have hb_le : ∃ c ∈ J₂, b ≤ c := by
        rcases h₁.canon_elem b hb with ⟨y, rfl⟩ | ⟨N, hN, hNeq, hNnot⟩
        · exact gen_le_finset_sup J₂ h₂.nonempty (h₂.sup_eq.symm ▸ h₁.sup_eq ▸ Finset.le_sup' id hb)
        · have hle : N.inf' hN id ≤ J₂.sup' h₂.nonempty id := by
            rw [hNeq, h₂.sup_eq]; exact h₁.sup_eq ▸ Finset.le_sup' id hb
          rcases whitman_finset_inf_sup N J₂ hN h₂.nonempty hle with ⟨n, hn, hnw⟩ | ⟨c, hc, hbc⟩
          · rw [h₂.sup_eq] at hnw; exact absurd hnw (hNnot n hn)
          · exact ⟨c, hc, hNeq ▸ hbc⟩
      obtain ⟨c, hc, hbc⟩ := hb_le
      have hxc := h₂.antichain (gen x) ha c hc (hxb.trans hbc)
      subst hxc
      exact (le_antisymm hxb hbc) ▸ hb
    · rcases h₂.canon_elem a ha with h | ⟨M, hM, hMeq, hMnot⟩
      · exact absurd h hgen
      · have hle : M.inf' hM id ≤ J₁.sup' h₁.nonempty id := by
          rw [hMeq, h₁.sup_eq]; exact h₂.sup_eq ▸ Finset.le_sup' id ha
        rcases whitman_finset_inf_sup M J₁ hM h₁.nonempty hle with ⟨m, hm, hmw⟩ | ⟨b, hb, hab⟩
        · rw [h₁.sup_eq] at hmw; exact absurd hmw (hMnot m hm)
        · rw [hMeq] at hab
          have hb_le : ∃ c ∈ J₂, b ≤ c := by
            rcases h₁.canon_elem b hb with ⟨y, rfl⟩ | ⟨N, hN, hNeq, hNnot⟩
            · exact gen_le_finset_sup J₂ h₂.nonempty (h₂.sup_eq.symm ▸ h₁.sup_eq ▸ Finset.le_sup' id hb)
            · have hle2 : N.inf' hN id ≤ J₂.sup' h₂.nonempty id := by
                rw [hNeq, h₂.sup_eq]; exact h₁.sup_eq ▸ Finset.le_sup' id hb
              rcases whitman_finset_inf_sup N J₂ hN h₂.nonempty hle2 with ⟨n, hn, hnw⟩ | ⟨c, hc, hbc⟩
              · rw [h₂.sup_eq] at hnw; exact absurd hnw (hNnot n hn)
              · exact ⟨c, hc, hNeq ▸ hbc⟩
          obtain ⟨c, hc, hbc⟩ := hb_le
          have hac := h₂.antichain a ha c hc (hab.trans hbc)
          subst hac
          exact (le_antisymm hab hbc) ▸ hb

lemma isCanonMeet_unique {X : Type v} {w : FL X} {M₁ M₂ : Finset (FL X)}
    (h₁ : IsCanonMeet w M₁) (h₂ : IsCanonMeet w M₂) : M₁ = M₂ := by
  classical
  have heq := isCanonJoin_unique (isCanonMeet_iff_dual.mp h₁) (isCanonMeet_iff_dual.mp h₂)
  ext a
  have := Finset.ext_iff.mp heq (dual a)
  constructor
  · intro ha
    have hmem : dual a ∈ M₂.image dual := this.mp (Finset.mem_image_of_mem dual ha)
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
    have : b = a := by have := congrArg dual hba; simpa using this
    exact this ▸ hb
  · intro ha
    have hmem : dual a ∈ M₁.image dual := this.mpr (Finset.mem_image_of_mem dual ha)
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
    have : b = a := by have := congrArg dual hba; simpa using this
    exact this ▸ hb

/-- Canonical depth `cd : FL X → ℕ`, defined by strong recursion on `ml`. -/
noncomputable def cd {X : Type v} (w : FL X) : ℕ :=
  open Classical in
  if _ : ∃ x, w = gen x then 0
  else if hJ : ∃ J, IsCanonJoin w J then
    1 + hJ.choose.attach.sup (fun a => cd a.1)
  else if hM : ∃ M, IsCanonMeet w M then
    1 + hM.choose.attach.sup (fun a => cd a.1)
  else 0
termination_by ml w
decreasing_by
  · exact hJ.choose_spec.smaller a.1 a.2
  · exact hM.choose_spec.smaller a.1 a.2

lemma cd_gen {X : Type v} (x : X) : cd (gen x) = 0 := by
  rw [cd]; simp

lemma cd_eq_of_isCanonJoin {X : Type v} {w : FL X} {J : Finset (FL X)}
    (hJ : IsCanonJoin w J) : cd w = 1 + J.sup cd := by
  classical
  rw [cd]
  have hng : ¬ ∃ x, w = gen x := not_gen_of_isCanonJoin hJ
  have hex : ∃ J', IsCanonJoin w J' := ⟨J, hJ⟩
  simp only [hng, ↓reduceDIte, hex]
  have heq : hex.choose = J := isCanonJoin_unique hex.choose_spec hJ
  congr 1
  rw [Finset.sup_attach (f := cd)]
  rw [heq]

lemma cd_eq_of_isCanonMeet {X : Type v} {w : FL X} {M : Finset (FL X)}
    (hM : IsCanonMeet w M) : cd w = 1 + M.sup cd := by
  classical
  rw [cd]
  have hng : ¬ ∃ x, w = gen x := not_gen_of_isCanonMeet hM
  have hnj : ¬ ∃ J, IsCanonJoin w J := fun ⟨J, hJ⟩ => not_canonJoin_and_canonMeet hJ hM
  have hex : ∃ M', IsCanonMeet w M' := ⟨M, hM⟩
  simp only [hng, hnj, ↓reduceDIte, hex]
  have heq : hex.choose = M := isCanonMeet_unique hex.choose_spec hM
  congr 1
  rw [Finset.sup_attach (f := cd)]
  rw [heq]

lemma cd_eq_zero_iff {X : Type v} {w : FL X} : cd w = 0 ↔ ∃ x, w = gen x := by
  constructor
  · intro h
    rcases trichotomy w with hg | ⟨J, hJ⟩ | ⟨M, hM⟩
    · exact hg
    · rw [cd_eq_of_isCanonJoin hJ] at h; omega
    · rw [cd_eq_of_isCanonMeet hM] at h; omega
  · rintro ⟨x, rfl⟩; exact cd_gen x

/-- **Complexity Theorem**: Every lattice embedding `e : FL Y ↪ FL X` satisfies `cd w ≤ cd (e w)`! -/
lemma cd_le_emb {Y : Type v} {X : Type w} (e : Emb Y X) (w : FL Y) :
    cd w ≤ cd (e w) := by
  rcases trichotomy w with ⟨y, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
  · simp [cd_gen]
  · obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin e hJ
    rw [cd_eq_of_isCanonJoin hJ, cd_eq_of_isCanonJoin hJ']
    refine Nat.add_le_add_left ?_ 1
    rw [Finset.sup_le_iff]
    intro a ha
    by_cases hgen : ∃ y, a = gen y
    · obtain ⟨y, rfl⟩ := hgen; simp [cd_gen]
    · have ih : cd a ≤ cd (e a) := cd_le_emb e a
      exact ih.trans (Finset.le_sup (f := cd) (hpres a ha hgen))
  · obtain ⟨M', hM', hpres⟩ := emb_isCanonMeet e hM
    rw [cd_eq_of_isCanonMeet hM, cd_eq_of_isCanonMeet hM']
    refine Nat.add_le_add_left ?_ 1
    rw [Finset.sup_le_iff]
    intro a ha
    by_cases hgen : ∃ y, a = gen y
    · obtain ⟨y, rfl⟩ := hgen; simp [cd_gen]
    · have ih : cd a ≤ cd (e a) := cd_le_emb e a
      exact ih.trans (Finset.le_sup (f := cd) (hpres a ha hgen))
termination_by ml w
decreasing_by
  · exact hJ.smaller a ha
  · exact hM.smaller a ha

/-- For any finite generator type `X` (in particular `Fin 3`), `{ w : FL X | cd w ≤ D }` is finite! -/
lemma finite_cd_le {X : Type v} [Finite X] (D : ℕ) :
    { w : FL X | cd w ≤ D }.Finite := by
  classical
  induction D with
  | zero =>
      have hsub : { w : FL X | cd w ≤ 0 } ⊆ Set.range (gen : X → FL X) := by
        intro w hw
        have h0 : cd w = 0 := Nat.le_zero.mp hw
        obtain ⟨x, rfl⟩ := cd_eq_zero_iff.mp h0
        exact ⟨x, rfl⟩
      exact (Set.finite_range gen).subset hsub
  | succ D ih =>
      let S : Finset (FL X) := ih.toFinset
      let P : Finset (Finset (FL X)) := S.powerset.filter Finset.Nonempty
      let supSet : Set (FL X) :=
        Set.range (fun p : P => p.1.sup' (Finset.mem_filter.mp p.2).2 id)
      let infSet : Set (FL X) :=
        Set.range (fun p : P => p.1.inf' (Finset.mem_filter.mp p.2).2 id)
      have hfin : ((S : Set (FL X)) ∪ supSet ∪ infSet).Finite := by
        refine ((Finset.finite_toSet S).union ?_).union ?_
        · exact Set.finite_range _
        · exact Set.finite_range _
      refine hfin.subset fun w hw => ?_
      change cd w ≤ D + 1 at hw
      rcases trichotomy w with ⟨x, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
      · left; left
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        change cd (gen x) ≤ D
        simp [cd_gen]
      · left; right
        have hJmem : J ∈ P := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun a ha => ?_, hJ.nonempty⟩
          rw [Set.Finite.mem_toFinset]
          have hcd := cd_eq_of_isCanonJoin hJ
          have hle : cd a ≤ J.sup cd := Finset.le_sup (f := cd) ha
          change cd a ≤ D; omega
        exact ⟨⟨J, hJmem⟩, hJ.sup_eq⟩
      · right
        have hMmem : M ∈ P := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun a ha => ?_, hM.nonempty⟩
          rw [Set.Finite.mem_toFinset]
          have hcd := cd_eq_of_isCanonMeet hM
          have hle : cd a ≤ M.sup cd := Finset.le_sup (f := cd) ha
          change cd a ≤ D; omega
        exact ⟨⟨M, hMmem⟩, hM.inf_eq⟩

end FL

/-- Any lattice in `Type u` satisfying `IsFreeOn f` for `f : X → L` (`X : Type u`) is `≃o FL X`. -/
noncomputable def orderIsoFLSame {X L : Type u} [Lattice L] {f : X → L}
    (hf : IsFreeOn f) : L ≃o FL X := by
  let φ : LatticeHom L (FL X) := (hf (FL X) FL.gen).choose
  have hφ : ∀ x, φ (f x) = FL.gen x := (hf (FL X) FL.gen).choose_spec.1
  let ψ : LatticeHom (FL X) L := FL.evalHom f
  have h1 : ψ.comp φ = LatticeHom.id L := by
    have huniq := (hf L f).choose_spec.2
    have hcomp : ∀ x, (ψ.comp φ) (f x) = f x := by intro x; simp [ψ, hφ x]
    have hid : ∀ x, (LatticeHom.id L) (f x) = f x := fun _ => rfl
    exact (huniq _ hcomp).trans (huniq _ hid).symm
  have h2 : φ.comp ψ = LatticeHom.id (FL X) := by
    refine FL.hom_ext fun y => ?_; simp [ψ, hφ y]
  exact OrderIso.ofHomInv
    ⟨φ, OrderHomClass.monotone φ⟩ ⟨ψ, OrderHomClass.monotone ψ⟩
    (by ext y; exact DFunLike.congr_fun h2 y)
    (by ext a; exact DFunLike.congr_fun h1 a)

/-- Any lattice in `Type u` satisfying `IsFreeOn f` for `f : X → L` (`X : Type 0`) is `≃o FL X`. -/
noncomputable def orderIsoFLZero {X : Type 0} {L : Type u} [Lattice L] {f : X → L}
    (hf : IsFreeOn f) : L ≃o FL X := by
  let eUL : X ≃ ULift.{u, 0} X := Equiv.ulift.symm
  let isoUL : FL X ≃o FL (ULift.{u, 0} X) := FL.mapEquiv eUL
  let φ : LatticeHom L (FL (ULift.{u, 0} X)) := (hf (FL (ULift.{u, 0} X)) (FL.gen ∘ eUL)).choose
  have hφ : ∀ x, φ (f x) = FL.gen (eUL x) :=
    (hf (FL (ULift.{u, 0} X)) (FL.gen ∘ eUL)).choose_spec.1
  let ψ : LatticeHom (FL (ULift.{u, 0} X)) L := FL.evalHom (f ∘ eUL.symm)
  have h1 : ψ.comp φ = LatticeHom.id L := by
    have huniq := (hf L f).choose_spec.2
    have hcomp : ∀ x, (ψ.comp φ) (f x) = f x := by intro x; simp [ψ, hφ x]
    have hid : ∀ x, (LatticeHom.id L) (f x) = f x := fun _ => rfl
    exact (huniq _ hcomp).trans (huniq _ hid).symm
  have h2 : φ.comp ψ = LatticeHom.id (FL (ULift.{u, 0} X)) := by
    refine FL.hom_ext fun y => ?_; simp [ψ, hφ (eUL.symm y)]
  let iso1 : L ≃o FL (ULift.{u, 0} X) := OrderIso.ofHomInv
    ⟨φ, OrderHomClass.monotone φ⟩ ⟨ψ, OrderHomClass.monotone ψ⟩
    (by ext y; exact DFunLike.congr_fun h2 y)
    (by ext a; exact DFunLike.congr_fun h1 a)
  exact iso1.trans isoUL.symm

end FreeLattice


/-! ### Section 3: From an infinite ascending chain in `FL X` to a coherent triple in `FL (Fin 3)` -/

section CoherentTriple

open FL

/-- Infinite pigeonhole principle on a finite subset `S ⊆ α`: any sequence `f : ℕ → α`
landing in `S` has a constant strictly increasing subsequence. -/
lemma exists_const_subseq_of_finite {α : Type*} {S : Set α} (hS : S.Finite)
    (f : ℕ → α) (hf : ∀ n, f n ∈ S) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ i j, f (sub i) = f (sub j) := by
  classical
  have : Finite S := hS.to_subtype
  let g : ℕ → S := fun n => ⟨f n, hf n⟩
  obtain ⟨y, hyinf⟩ := Finite.exists_infinite_fiber g
  have hex : ∀ m : ℕ, ∃ k > m, f k = y.1 := by
    intro m
    have hnot : ¬ (g ⁻¹' {y} ⊆ Set.Iic m) := fun hsub =>
      (Set.infinite_coe_iff.mp hyinf) ((Set.finite_Iic m).subset hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨k, hk, hkm⟩ := hnot
    exact ⟨k, by simp at hkm; omega, congrArg Subtype.val hk⟩
  let next : ℕ → ℕ := fun m => (hex m).choose
  have hnext_gt : ∀ m, m < next m := fun m => (hex m).choose_spec.1
  have hnext_eq : ∀ m, f (next m) = y.1 := fun m => (hex m).choose_spec.2
  let sub : ℕ → ℕ := fun n => Nat.rec (next 0) (fun _ prev => next prev) n
  have hmono : StrictMono sub := strictMono_nat_of_lt_succ (fun n => hnext_gt (sub n))
  have hconst : ∀ i, f (sub i) = y.1 := by
    intro i; cases i with
    | zero => exact hnext_eq 0
    | succ i => exact hnext_eq (sub i)
  exact ⟨sub, hmono, fun i j => (hconst i).trans (hconst j).symm⟩

/-- A lattice embedding is proper if it is not surjective. -/
def IsProper {Y : Type v} {X : Type w} (e : Emb Y X) : Prop :=
  ¬ Function.Surjective e

/-- Given an infinite strictly ascending chain of sublattices of `FL X` each order-isomorphic
to `FL (Fin 3)`, there exist three proper self-embeddings `Θ₀, Θ₁, Θ₂ : Emb (Fin 3) (Fin 3)`
such that `Θ₁ ∘ Θ₀ = Θ₀` and `Θ₂ ∘ Θ₁ = Θ₁`. -/
lemma exists_coherent_triple {X : Type u} (chain : ℕ → Sublattice (FL X))
    (hstrict : StrictMono chain) (hiso : ∀ k, Nonempty (↥(chain k) ≃o FL (Fin 3))) :
    ∃ Θ₀ Θ₁ Θ₂ : Emb (Fin 3) (Fin 3),
      IsProper Θ₀ ∧ IsProper Θ₁ ∧ IsProper Θ₂ ∧
      (∀ u, Θ₁ (Θ₀ u) = Θ₀ u) ∧ (∀ u, Θ₂ (Θ₁ u) = Θ₁ u) := by
  classical
  let φ : ∀ k, FL (Fin 3) ≃o ↥(chain k) := fun k => (hiso k).some.symm
  let E : ℕ → Emb (Fin 3) X := fun k =>
    { hom :=
        { toFun := fun u => (φ k u : FL X)
          map_sup' := fun a b => by
            rw [OrderIso.map_sup]; rfl
          map_inf' := fun a b => by
            rw [OrderIso.map_inf]; rfl }
      inj := fun a b hab => (φ k).injective (Subtype.ext hab) }
  -- Helper: transition embedding `transEmb hjk : Emb (Fin 3) (Fin 3)` for `j < k`!
  let transEmb : ∀ {j k : ℕ}, j < k → Emb (Fin 3) (Fin 3) := fun {j k} hjk =>
    { hom :=
        { toFun := fun u => (φ k).symm ⟨E j u, hstrict.monotone (le_of_lt hjk) (φ j u).2⟩
          map_sup' := fun a b => by
            apply (φ k).injective
            apply Subtype.ext
            simp only [OrderIso.map_sup, OrderIso.apply_symm_apply]
            exact (E j).map_sup a b
          map_inf' := fun a b => by
            apply (φ k).injective
            apply Subtype.ext
            simp only [OrderIso.map_inf, OrderIso.apply_symm_apply]
            exact (E j).map_inf a b }
      inj := fun a b hab => by
        have h1 := congrArg (fun u => ((φ k u : ↥(chain k)) : FL X)) hab
        change ((φ k ((φ k).symm ⟨E j a, _⟩) : ↥(chain k)) : FL X) =
          ((φ k ((φ k).symm ⟨E j b, _⟩) : ↥(chain k)) : FL X) at h1
        rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h1
        exact (E j).inj h1 }
  have htrans_eval : ∀ {j k : ℕ} (hjk : j < k) (u : FL (Fin 3)),
      E k (transEmb hjk u) = E j u := by
    intro j k hjk u
    change ((φ k ((φ k).symm ⟨E j u, _⟩) : ↥(chain k)) : FL X) = E j u
    rw [OrderIso.apply_symm_apply]
  have htrans_proper : ∀ {j k : ℕ} (hjk : j < k), IsProper (transEmb hjk) := by
    intro j k hjk hsurj
    have hlt : chain j < chain k := hstrict hjk
    have hne : chain j ≠ chain k := ne_of_lt hlt
    have hsub : chain k ≤ chain j := by
      intro y hy
      obtain ⟨u, hu⟩ := hsurj ((φ k).symm ⟨y, hy⟩)
      have h1 := congrArg (fun v => ((φ k v : ↥(chain k)) : FL X)) hu
      simp only [OrderIso.apply_symm_apply] at h1
      change E k (transEmb hjk u) = y at h1
      rw [htrans_eval hjk u] at h1
      rw [← h1]
      exact (φ j u).2
    exact hne (le_antisymm (le_of_lt hlt) hsub)
  -- Extraction lemma: given `m₀` and strictly increasing `s` with `m₀ < s 0`,
  -- extract `sub` strictly increasing so `transEmb` from `m₀` to `s (sub a)` is constant!
  have hstep : ∀ (m₀ : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) (hm₀ : m₀ < s 0),
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ a b : ℕ, ∀ i : Fin 3,
          transEmb (lt_of_lt_of_le hm₀ (hs.monotone (Nat.zero_le (sub a)))) (gen i) =
          transEmb (lt_of_lt_of_le hm₀ (hs.monotone (Nat.zero_le (sub b)))) (gen i) := by
    intro m₀ s hs hm₀
    let D : ℕ := max (cd (E m₀ (gen 0))) (max (cd (E m₀ (gen 1))) (cd (E m₀ (gen 2))))
    let S : Set (FL (Fin 3)) := { u | cd u ≤ D }
    have hSfin : S.Finite := finite_cd_le D
    have hS3fin : (S ×ˢ S ×ˢ S).Finite := hSfin.prod (hSfin.prod hSfin)
    let pre : ℕ → Fin 3 → FL (Fin 3) := fun n i =>
      transEmb (lt_of_lt_of_le hm₀ (hs.monotone (Nat.zero_le n))) (gen i)
    have hpre_mem : ∀ n i, pre n i ∈ S := by
      intro n i
      change cd (pre n i) ≤ D
      have hle : cd (pre n i) ≤ cd (E (s n) (pre n i)) := cd_le_emb (E (s n)) (pre n i)
      rw [htrans_eval (lt_of_lt_of_le hm₀ (hs.monotone (Nat.zero_le n))) (gen i)] at hle
      fin_cases i
      · exact hle.trans (le_max_left _ _)
      · exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    let f : ℕ → FL (Fin 3) × FL (Fin 3) × FL (Fin 3) := fun n => (pre n 0, pre n 1, pre n 2)
    have hf : ∀ n, f n ∈ S ×ˢ S ×ˢ S := fun n => ⟨hpre_mem n 0, hpre_mem n 1, hpre_mem n 2⟩
    obtain ⟨sub, hsub_mono, hsub_const⟩ := exists_const_subseq_of_finite hS3fin f hf
    refine ⟨sub, hsub_mono, fun a b i => ?_⟩
    have h := hsub_const a b
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  -- Step 1: m₀ = 0, s₁ = (· + 1)
  let s₁ : ℕ → ℕ := fun k => k + 1
  have hs₁ : StrictMono s₁ := fun _ _ h => Nat.add_lt_add_right h 1
  obtain ⟨sub₁, hsub₁, hconst₁⟩ := hstep 0 s₁ hs₁ (by simp [s₁])
  let t₁ : ℕ → ℕ := s₁ ∘ sub₁
  have ht₁ : StrictMono t₁ := hs₁.comp hsub₁
  let n₀ := 0
  let n₁ := t₁ 0
  have hn₀₁ : n₀ < n₁ := by simp [n₀, n₁, t₁, s₁]
  -- Step 2: m₀ = n₁, s₂ = fun k => t₁ (k + 1)
  let s₂ : ℕ → ℕ := fun k => t₁ (k + 1)
  have hs₂ : StrictMono s₂ := fun a b h => ht₁ (Nat.add_lt_add_right h 1)
  have hn₁_s₂ : n₁ < s₂ 0 := ht₁ (by omega)
  obtain ⟨sub₂, hsub₂, hconst₂⟩ := hstep n₁ s₂ hs₂ hn₁_s₂
  let t₂ : ℕ → ℕ := s₂ ∘ sub₂
  have ht₂ : StrictMono t₂ := hs₂.comp hsub₂
  let n₂ := t₂ 0
  let n₃ := t₂ 1
  have hn₁₂ : n₁ < n₂ := lt_of_lt_of_le hn₁_s₂ (hs₂.monotone (Nat.zero_le _))
  have hn₂₃ : n₂ < n₃ := ht₂ (by omega)
  let Θ₀ := transEmb (lt_trans (lt_trans hn₀₁ hn₁₂) hn₂₃)
  let Θ₁ := transEmb (lt_trans hn₁₂ hn₂₃)
  let Θ₂ := transEmb hn₂₃
  have hΘ₁₀ : ∀ u, Θ₁ (Θ₀ u) = Θ₀ u := by
    have heq : Θ₁.hom.comp Θ₀.hom = Θ₀.hom := by
      refine hom_ext fun i => ?_
      change Θ₁ (Θ₀ (gen i)) = Θ₀ (gen i)
      have h_eq_pre : Θ₀ (gen i) = transEmb hn₀₁ (gen i) := (hconst₁ 0 (sub₂ 1 + 1) i).symm
      apply (E n₃).inj
      rw [htrans_eval (lt_trans hn₁₂ hn₂₃) (Θ₀ (gen i)),
          htrans_eval (lt_trans (lt_trans hn₀₁ hn₁₂) hn₂₃) (gen i),
          h_eq_pre, htrans_eval hn₀₁ (gen i)]
    intro u; exact DFunLike.congr_fun heq u
  have hΘ₂₁ : ∀ u, Θ₂ (Θ₁ u) = Θ₁ u := by
    have heq : Θ₂.hom.comp Θ₁.hom = Θ₁.hom := by
      refine hom_ext fun i => ?_
      change Θ₂ (Θ₁ (gen i)) = Θ₁ (gen i)
      have h_eq_pre : Θ₁ (gen i) = transEmb hn₁₂ (gen i) := (hconst₂ 0 1 i).symm
      apply (E n₃).inj
      rw [htrans_eval hn₂₃ (Θ₁ (gen i)),
          htrans_eval (lt_trans hn₁₂ hn₂₃) (gen i),
          h_eq_pre, htrans_eval hn₁₂ (gen i)]
    intro u; exact DFunLike.congr_fun heq u
  exact ⟨Θ₀, Θ₁, Θ₂,
    htrans_proper (lt_trans (lt_trans hn₀₁ hn₁₂) hn₂₃),
    htrans_proper (lt_trans hn₁₂ hn₂₃),
    htrans_proper hn₂₃, hΘ₁₀, hΘ₂₁⟩

end CoherentTriple

/-! ### Section 4: Splitting Theorems & Power Above/Below Identity in `FL (Fin 3)` -/

section FL3Analysis

open FL

abbrev x0 : FL (Fin 3) := gen 0
abbrev x1 : FL (Fin 3) := gen 1
abbrev x2 : FL (Fin 3) := gen 2

lemma FL3_le_top (u : FL (Fin 3)) : u ≤ x0 ⊔ x1 ⊔ x2 := by
  obtain ⟨t, rfl⟩ := mk_surjective u
  induction t with
  | var i =>
      fin_cases i
      · exact le_sup_left.trans le_sup_left
      · exact le_sup_right.trans le_sup_left
      · exact le_sup_right
  | sup s t ihs iht => rw [mk_sup]; exact sup_le ihs iht
  | inf s t ihs iht => rw [mk_inf]; exact inf_le_left.trans ihs

lemma FL3_bot_le (u : FL (Fin 3)) : x0 ⊓ x1 ⊓ x2 ≤ u := by
  rw [← dual_le_dual]; simp only [dual_inf, dual_gen]; exact FL3_le_top (dual u)

/-- **Whitman Prime Interval Splitting Theorem**:
For any permutation `{a, b, c} = Fin 3` and any `u ∈ FL (Fin 3)`,
either `gen a ≤ u` or `u ≤ gen b ⊔ gen c`! -/
lemma split_sup {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : FL (Fin 3)) :
    gen a ≤ u ∨ u ≤ gen b ⊔ gen c := by
  obtain ⟨t, rfl⟩ := mk_surjective u
  induction t with
  | var i =>
      by_cases hia : i = a
      · subst hia; exact Or.inl le_rfl
      · right
        have hor : i = b ∨ i = c := by omega
        rcases hor with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
  | sup s t ihs iht =>
      rw [mk_sup]
      rcases ihs with hs | hs
      · exact Or.inl (hs.trans le_sup_left)
      · rcases iht with ht | ht
        · exact Or.inl (ht.trans le_sup_right)
        · exact Or.inr (sup_le hs ht)
  | inf s t ihs iht =>
      rw [mk_inf]
      rcases ihs with hs | hs
      · rcases iht with ht | ht
        · exact Or.inl (le_inf hs ht)
        · exact Or.inr (inf_le_right.trans ht)
      · exact Or.inr (inf_le_left.trans hs)

/-- Dual Splitting Theorem: either `u ≤ gen a` or `gen b ⊓ gen c ≤ u`. -/
lemma split_inf {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : FL (Fin 3)) :
    u ≤ gen a ∨ gen b ⊓ gen c ≤ u := by
  rcases split_sup hab hac hbc (dual u) with h | h
  · left; rw [← dual_le_dual]; simpa using h
  · right; rw [← dual_le_dual]; simpa using h

/-- Unique upper cover of a generator `gen a` in `FL (Fin 3)`:
if `gen a < u`, then `gen a ⊔ (gen b ⊓ gen c) ≤ u`! -/
lemma upper_cover_gen {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u : FL (Fin 3)} (h : gen a < u) : gen a ⊔ (gen b ⊓ gen c) ≤ u := by
  rcases split_inf hab hac hbc u with hle | hge
  · exact absurd hle (not_le_of_gt h)
  · exact sup_le h.le hge

/-- Unique lower cover of a generator `gen a` in `FL (Fin 3)`. -/
lemma lower_cover_gen {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u : FL (Fin 3)} (h : u < gen a) : u ≤ gen a ⊓ (gen b ⊔ gen c) := by
  rcases split_sup hab hac hbc u with hge | hle
  · exact absurd hge (not_le_of_gt h)
  · exact le_inf h.le hle

lemma gen_not_le_sup_others {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ (gen a ≤ gen b ⊔ gen c) := by
  intro h
  rcases gen_le_sup h with h1 | h2
  · exact hab (gen_le_gen.mp h1)
  · exact hac (gen_le_gen.mp h2)

lemma inf_others_not_le_gen {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ (gen b ⊓ gen c ≤ gen a) := by
  intro h
  rcases inf_le_gen h with h1 | h2
  · exact hab (gen_le_gen.mp h1).symm
  · exact hac (gen_le_gen.mp h2).symm

/-- For any self-embedding `Φ : Emb (Fin 3) (Fin 3)`, NO image of a generator `Φ (gen k)`
can lie above two distinct generators `gen a ⊔ gen b`. -/
lemma no_two_gens_le (Φ : Emb (Fin 3) (Fin 3)) {a b k : Fin 3} (hab : a ≠ b) :
    ¬ (gen a ⊔ gen b ≤ Φ (gen k)) := by
  intro h
  -- Pick the third generator `c ∉ {a, b}` and the other two indices `k₁, k₂ ∉ {k}`!
  have ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have ⟨k₁, k₂, hk₁, hk₂, hk₁₂⟩ : ∃ k₁ k₂ : Fin 3, k₁ ≠ k ∧ k₂ ≠ k ∧ k₁ ≠ k₂ := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  -- For `i ∈ {k₁, k₂}`, `Φ (gen i) ≰ Φ (gen k)`, so `Φ (gen i) ≰ gen a ⊔ gen b`, so `gen c ≤ Φ (gen i)`!
  have hc₁ : gen c ≤ Φ (gen k₁) := by
    rcases split_sup hca hcb hab (Φ (gen k₁)) with hge | hle
    · exact hge
    · exfalso
      have hlk : gen k₁ ≤ gen k := Φ.le_iff.mp (hle.trans h)
      exact hk₁ (gen_le_gen.mp hlk)
  -- Now `Φ (gen k ⊔ gen k₁) = Φ (gen k) ⊔ Φ (gen k₁) ≥ gen a ⊔ gen b ⊔ gen c = x0 ⊔ x1 ⊔ x2 ≥ Φ (gen k₂)`!
  have htop : x0 ⊔ x1 ⊔ x2 ≤ Φ (gen k) ⊔ Φ (gen k₁) := by
    have ha : gen a ≤ Φ (gen k) ⊔ Φ (gen k₁) := (le_sup_left.trans h).trans le_sup_left
    have hb : gen b ≤ Φ (gen k) ⊔ Φ (gen k₁) := (le_sup_right.trans h).trans le_sup_left
    have hc : gen c ≤ Φ (gen k) ⊔ Φ (gen k₁) := hc₁.trans le_sup_right
    have hall : ∀ i : Fin 3, gen i ≤ Φ (gen k) ⊔ Φ (gen k₁) := by
      intro i
      have : i = a ∨ i = b ∨ i = c := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    exact sup_le (sup_le (hall 0) (hall 1)) (hall 2)
  have hle2 : Φ (gen k₂) ≤ Φ (gen k ⊔ gen k₁) := by
    rw [Φ.map_sup]
    exact (FL3_le_top (Φ (gen k₂))).trans htop
  exact gen_not_le_sup_others hk₂ hk₁₂.symm (Φ.le_iff.mp hle2)

/-- Classification of `cd v = 1` in `FL (Fin 3)`: the 4 proper joins and 4 proper meets of generators. -/
lemma cd_eq_one_cases {v : FL (Fin 3)} (hv : cd v = 1) :
    (v = x0 ⊔ x1 ⊔ x2 ∨ v = x0 ⊔ x1 ∨ v = x0 ⊔ x2 ∨ v = x1 ⊔ x2) ∨
    (v = x0 ⊓ x1 ⊓ x2 ∨ v = x0 ⊓ x1 ∨ v = x0 ⊓ x2 ∨ v = x1 ⊓ x2) := by
  classical
  have hsub_join : ∀ (J : Finset (FL (Fin 3))) (hJ : J.Nonempty),
      2 ≤ J.card → (∀ a ∈ J, ∃ i : Fin 3, a = gen i) →
      J.sup' hJ id = x0 ⊔ x1 ⊔ x2 ∨ J.sup' hJ id = x0 ⊔ x1 ∨
      J.sup' hJ id = x0 ⊔ x2 ∨ J.sup' hJ id = x1 ⊔ x2 := by
    intro J hJ hcard hall
    let I : Finset (Fin 3) := Finset.univ.filter (fun i => gen i ∈ J)
    have hIeq : J = I.image gen := by
      ext a; constructor
      · intro ha
        obtain ⟨i, rfl⟩ := hall a ha
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩, rfl⟩
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hi).2
    have hIcard : 2 ≤ I.card := by
      have : J.card = I.card := by rw [hIeq, Finset.card_image_of_injective _ gen_injective]
      omega
    have h012_all : ∀ K : Finset (Fin 3), 2 ≤ K.card →
        K = {0, 1, 2} ∨ K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} := by decide
    rcases h012_all I hIcard with hI | hI | hI | hI
    · left
      rw [hI] at hIeq
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro a ha; rw [hIeq] at ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact FL3_le_top (gen i)
      · exact sup_le (sup_le
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide))))
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
    · right; left
      rw [hI] at hIeq
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro a ha; rw [hIeq] at ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        fin_cases i <;> simp at hi <;> [exact le_sup_left; exact le_sup_right]
      · exact sup_le
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
    · right; right; left
      rw [hI] at hIeq
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro a ha; rw [hIeq] at ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        fin_cases i <;> simp at hi <;> [exact le_sup_left; exact le_sup_right]
      · exact sup_le
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
    · right; right; right
      rw [hI] at hIeq
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro a ha; rw [hIeq] at ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        fin_cases i <;> simp at hi <;> [exact le_sup_left; exact le_sup_right]
      · exact sup_le
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
          (Finset.le_sup' (f := id) (by rw [hIeq]; exact Finset.mem_image_of_mem gen (by decide)))
  rcases trichotomy v with ⟨i, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
  · rw [cd_gen] at hv; omega
  · left
    have hall : ∀ a ∈ J, ∃ i : Fin 3, a = gen i := by
      intro a ha
      rw [cd_eq_of_isCanonJoin hJ] at hv
      have hle : cd a ≤ J.sup cd := Finset.le_sup (f := cd) ha
      exact cd_eq_zero_iff.mp (by omega)
    rw [← hJ.sup_eq]
    exact hsub_join J hJ.nonempty hJ.card_ge hall
  · right
    have hall : ∀ a ∈ M, ∃ i : Fin 3, a = gen i := by
      intro a ha
      rw [cd_eq_of_isCanonMeet hM] at hv
      have hle : cd a ≤ M.sup cd := Finset.le_sup (f := cd) ha
      exact cd_eq_zero_iff.mp (by omega)
    have hJd := isCanonMeet_iff_dual.mp hM
    have halld : ∀ a ∈ M.image dual, ∃ i : Fin 3, a = gen i := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, rfl⟩ := hall b hb
      exact ⟨i, by simp⟩
    have h := hsub_join (M.image dual) hJd.nonempty hJd.card_ge halld
    rw [hJd.sup_eq] at h
    rcases h with h | h | h | h
    · left; have := congrArg dual h; simpa using this
    · right; left; have := congrArg dual h; simpa using this
    · right; right; left; have := congrArg dual h; simpa using this
    · right; right; right; have := congrArg dual h; simpa using this

/-- If a self-embedding `Θ : Emb (Fin 3) (Fin 3)` fixes an element `u` with `1 ≤ cd u`,
then some positive power `Θ.pow m` fixes an element `v` with `cd v = 1`! -/
lemma exists_pow_fix_cd_one : ∀ (d : ℕ) (Θ : Emb (Fin 3) (Fin 3)) (u : FL (Fin 3)),
    cd u = d → 1 ≤ d → Θ u = u →
    ∃ m : ℕ, 0 < m ∧ ∃ v : FL (Fin 3), cd v = 1 ∧ Θ.pow m v = v := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Θ u hcd hd hfix
    by_cases hd1 : d = 1
    · exact ⟨1, Nat.one_pos, u, hd1 ▸ hcd, by simpa [Emb.pow, Emb.id] using hfix⟩
    · have hd2 : 2 ≤ d := by omega
      -- Helper: if `N : Finset (FL (Fin 3))` is nonempty and `Θ` maps `N` into `N`,
      -- then since `Θ` is injective, some `a ∈ N` has `Θ.pow r a = a` for some `r > 0`!
      have hex_per : ∀ (N : Finset (FL (Fin 3))), N.Nonempty → (∀ a ∈ N, Θ a ∈ N) →
          ∃ a ∈ N, ∃ r : ℕ, 0 < r ∧ Θ.pow r a = a := by
        intro N hN hmap
        obtain ⟨a₀, ha₀⟩ := hN
        have hiter : ∀ k : ℕ, Θ.pow k a₀ ∈ N := by
          intro k; induction k with
          | zero => exact ha₀
          | succ k ihk => exact hmap _ ihk
        have hnotinj : ¬ Function.Injective (fun k : Fin (N.card + 1) => (⟨Θ.pow k.val a₀, hiter k.val⟩ : N)) := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, Fintype.card_coe] at hcard
          omega
        rw [Function.not_injective_iff] at hnotinj
        obtain ⟨i, j, hij, hne⟩ := hnotinj
        have heq : Θ.pow i.val a₀ = Θ.pow j.val a₀ := congrArg Subtype.val hij
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm hne.symm heq.symm hne'.symm (by omega)
        have hpow_add : ∀ p q a, Θ.pow (p + q) a = Θ.pow p (Θ.pow q a) := by
          intro p q a
          rw [Emb.pow_apply, Emb.pow_apply, Emb.pow_apply, Function.iterate_add_apply]
        have hj_eq : j.val = i.val + (j.val - i.val) := by omega
        rw [hj_eq, hpow_add] at heq
        have hfix' : Θ.pow (j.val - i.val) a₀ = a₀ := ((Θ.pow i.val).inj heq).symm
        exact ⟨a₀, ha₀, j.val - i.val, by omega, hfix'⟩
      rcases trichotomy u with ⟨i, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
      · rw [cd_gen] at hcd; omega
      · let N := J.filter (fun a => 1 ≤ cd a)
        have hNne : N.Nonempty := by
          have hsup : 1 ≤ J.sup cd := by rw [cd_eq_of_isCanonJoin hJ] at hcd; omega
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : J.sup cd ≤ 0 := by
            rw [Finset.sup_le_iff]
            intro a ha
            by_contra hpos
            have : a ∈ N := Finset.mem_filter.mpr ⟨ha, by omega⟩
            rw [hemp] at this; exact Finset.notMem_empty a this
          omega
        obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin Θ hJ
        rw [hfix] at hJ'
        have hJeq : J' = J := isCanonJoin_unique hJ' hJ
        rw [hJeq] at hpres
        have hmap : ∀ a ∈ N, Θ a ∈ N := by
          intro a ha
          obtain ⟨haJ, hacd⟩ := Finset.mem_filter.mp ha
          have hng : ¬ ∃ i, a = gen i := by
            rintro ⟨i, rfl⟩; rw [cd_gen] at hacd; omega
          have hmem : Θ a ∈ J := hpres a haJ hng
          exact Finset.mem_filter.mpr ⟨hmem, hacd.trans (cd_le_emb Θ a)⟩
        obtain ⟨a, haN, r, hrpos, hrafix⟩ := hex_per N hNne hmap
        obtain ⟨haJ, hacd⟩ := Finset.mem_filter.mp haN
        have hlt : cd a < d := by
          rw [cd_eq_of_isCanonJoin hJ] at hcd
          have hle : cd a ≤ J.sup cd := Finset.le_sup (f := cd) haJ
          omega
        obtain ⟨s, hspos, v, hv1, hvfix⟩ := ih (cd a) hlt (Θ.pow r) a rfl hacd hrafix
        refine ⟨r * s, Nat.mul_pos hrpos hspos, v, hv1, ?_⟩
        rw [Emb.pow_apply] at hvfix ⊢
        have hiter : ∀ k z, (Θ.pow r : FL (Fin 3) → FL (Fin 3))^[k] z = (Θ : FL (Fin 3) → FL (Fin 3))^[r * k] z := by
          intro k z
          induction k with
          | zero => simp
          | succ k ihk =>
              rw [Function.iterate_succ_apply', ihk, Emb.pow_apply, ← Function.iterate_add_apply]
              congr 1; ring
        rw [hiter s v] at hvfix
        exact hvfix
      · let N := M.filter (fun a => 1 ≤ cd a)
        have hNne : N.Nonempty := by
          have hsup : 1 ≤ M.sup cd := by rw [cd_eq_of_isCanonMeet hM] at hcd; omega
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : M.sup cd ≤ 0 := by
            rw [Finset.sup_le_iff]
            intro a ha
            by_contra hpos
            have : a ∈ N := Finset.mem_filter.mpr ⟨ha, by omega⟩
            rw [hemp] at this; exact Finset.notMem_empty a this
          omega
        obtain ⟨M', hM', hpres⟩ := emb_isCanonMeet Θ hM
        rw [hfix] at hM'
        have hMeq : M' = M := isCanonMeet_unique hM' hM
        rw [hMeq] at hpres
        have hmap : ∀ a ∈ N, Θ a ∈ N := by
          intro a ha
          obtain ⟨haM, hacd⟩ := Finset.mem_filter.mp ha
          have hng : ¬ ∃ i, a = gen i := by
            rintro ⟨i, rfl⟩; rw [cd_gen] at hacd; omega
          have hmem : Θ a ∈ M := hpres a haM hng
          exact Finset.mem_filter.mpr ⟨hmem, hacd.trans (cd_le_emb Θ a)⟩
        obtain ⟨a, haN, r, hrpos, hrafix⟩ := hex_per N hNne hmap
        obtain ⟨haM, hacd⟩ := Finset.mem_filter.mp haN
        have hlt : cd a < d := by
          rw [cd_eq_of_isCanonMeet hM] at hcd
          have hle : cd a ≤ M.sup cd := Finset.le_sup (f := cd) haM
          omega
        obtain ⟨s, hspos, v, hv1, hvfix⟩ := ih (cd a) hlt (Θ.pow r) a rfl hacd hrafix
        refine ⟨r * s, Nat.mul_pos hrpos hspos, v, hv1, ?_⟩
        rw [Emb.pow_apply] at hvfix ⊢
        have hiter : ∀ k z, (Θ.pow r : FL (Fin 3) → FL (Fin 3))^[k] z = (Θ : FL (Fin 3) → FL (Fin 3))^[r * k] z := by
          intro k z
          induction k with
          | zero => simp
          | succ k ihk =>
              rw [Function.iterate_succ_apply', ihk, Emb.pow_apply, ← Function.iterate_add_apply]
              congr 1; ring
        rw [hiter s v] at hvfix
        exact hvfix

lemma emb_ge_id_of_gens (Φ : Emb (Fin 3) (Fin 3)) (h : ∀ i : Fin 3, gen i ≤ Φ (gen i)) :
    ∀ u : FL (Fin 3), u ≤ Φ u := by
  intro u
  obtain ⟨t, rfl⟩ := mk_surjective u
  induction t with
  | var i => exact h i
  | sup s t ihs iht => rw [mk_sup, Φ.map_sup]; exact sup_le_sup ihs iht
  | inf s t ihs iht => rw [mk_inf, Φ.map_inf]; exact inf_le_inf ihs iht

lemma emb_le_id_of_gens (Φ : Emb (Fin 3) (Fin 3)) (h : ∀ i : Fin 3, Φ (gen i) ≤ gen i) :
    ∀ u : FL (Fin 3), Φ u ≤ u := by
  intro u
  obtain ⟨t, rfl⟩ := mk_surjective u
  induction t with
  | var i => exact h i
  | sup s t ihs iht => rw [mk_sup, Φ.map_sup]; exact sup_le_sup ihs iht
  | inf s t ihs iht => rw [mk_inf, Φ.map_inf]; exact inf_le_inf ihs iht

/-- If `Φ` fixes a 2-generator join `gen a ⊔ gen b`, then `Φ.pow 6 ≥ id`! -/
lemma pow_six_ge_id_of_fix_pair_sup (Φ : Emb (Fin 3) (Fin 3)) {a b : Fin 3} (hab : a ≠ b)
    (hfix : Φ (gen a ⊔ gen b) = gen a ⊔ gen b) :
    ∀ u : FL (Fin 3), u ≤ Φ.pow 6 u := by
  rw [Φ.map_sup] at hfix
  have ha : gen a ≤ Φ (gen a) ∨ gen a ≤ Φ (gen b) := gen_le_sup (le_sup_left.trans hfix.symm.le)
  have hb : gen b ≤ Φ (gen a) ∨ gen b ≤ Φ (gen b) := gen_le_sup (le_sup_right.trans hfix.symm.le)
  have h2ab : gen a ≤ Φ.pow 2 (gen a) ∧ gen b ≤ Φ.pow 2 (gen b) := by
    rcases ha with haa | hab' <;> rcases hb with hba | hbb
    · exact absurd (sup_le haa hba) (no_two_gens_le Φ hab)
    · exact ⟨haa.trans (Φ.le_iff.mpr haa), hbb.trans (Φ.le_iff.mpr hbb)⟩
    · exact ⟨hab'.trans (Φ.le_iff.mpr hba), hba.trans (Φ.le_iff.mpr hab')⟩
    · exact absurd (sup_le hab' hbb) (no_two_gens_le Φ hab)
  have hfix2 : Φ.pow 2 (gen a ⊔ gen b) = gen a ⊔ gen b := by
    have h1 : Φ (gen a ⊔ gen b) = gen a ⊔ gen b := by rw [Φ.map_sup]; exact hfix
    change Φ (Φ (gen a ⊔ gen b)) = gen a ⊔ gen b
    rw [h1, h1]
  have ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have h2c : gen c ≤ Φ.pow 2 (gen c) := by
    rcases split_sup hca hcb hab (Φ.pow 2 (gen c)) with hge | hle
    · exact hge
    · exfalso
      rw [← hfix2] at hle
      exact gen_not_le_sup_others hca hcb ((Φ.pow 2).le_iff.mp hle)
  have h2all : ∀ i : Fin 3, gen i ≤ Φ.pow 2 (gen i) := by
    intro i
    have : i = a ∨ i = b ∨ i = c := by omega
    rcases this with rfl | rfl | rfl
    · exact h2ab.1
    · exact h2ab.2
    · exact h2c
  have h2ge : ∀ u, u ≤ Φ.pow 2 u := emb_ge_id_of_gens (Φ.pow 2) h2all
  intro u
  have h6 : Φ.pow 6 u = Φ.pow 2 (Φ.pow 2 (Φ.pow 2 u)) := by
    simp only [Emb.pow_apply, ← Function.iterate_add_apply]
  rw [h6]
  exact (h2ge u).trans ((h2ge _).trans (h2ge _))

/-- If `Φ` fixes `x0 ⊔ x1 ⊔ x2`, then `Φ.pow 6 ≥ id`! -/
lemma pow_six_ge_id_of_fix_top (Φ : Emb (Fin 3) (Fin 3))
    (hfix : Φ (x0 ⊔ x1 ⊔ x2) = x0 ⊔ x1 ⊔ x2) :
    ∀ u : FL (Fin 3), u ≤ Φ.pow 6 u := by
  rw [Φ.map_sup, Φ.map_sup] at hfix
  have hhit : ∀ i : Fin 3, ∃ j : Fin 3, gen i ≤ Φ (gen j) := by
    intro i
    have hle : gen i ≤ Φ x0 ⊔ Φ x1 ⊔ Φ x2 := (FL3_le_top (gen i)).trans hfix.symm.le
    rcases gen_le_sup hle with h01 | h2
    · rcases gen_le_sup h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  let f : Fin 3 → Fin 3 := fun i => (hhit i).choose
  have hf : ∀ i, gen i ≤ Φ (gen (f i)) := fun i => (hhit i).choose_spec
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact no_two_gens_le Φ hne (sup_le (hf i) (hij ▸ hf j))
  -- Any injective map `f : Fin 3 → Fin 3` satisfies `f^[6] = id`!
  have hf6 : ∀ i : Fin 3, f^[6] i = i := by
    have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
    let e : Equiv.Perm (Fin 3) := Equiv.ofBijective f hbij
    have he6 : e ^ 6 = 1 := by
      have hord : orderOf e ∣ Fintype.card (Equiv.Perm (Fin 3)) := orderOf_dvd_card
      have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
      rw [hcard] at hord
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    intro i
    have hpow : ∀ k : ℕ, (e ^ k) i = f^[k] i := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
          rfl
    rw [← hpow 6, he6]; rfl
  have hstep : ∀ k (i : Fin 3), gen i ≤ Φ.pow k (gen (f^[k] i)) := by
    intro k
    induction k with
    | zero => intro i; exact le_rfl
    | succ k ih =>
        intro i
        rw [Function.iterate_succ_apply]
        have h1 : gen i ≤ Φ (gen (f i)) := hf i
        have h2 : Φ (gen (f i)) ≤ Φ (Φ.pow k (gen (f^[k] (f i)))) := Φ.le_iff.mpr (ih (f i))
        exact h1.trans h2
  refine emb_ge_id_of_gens (Φ.pow 6) fun i => ?_
  have h := hstep 6 i
  rw [hf6 i] at h
  exact h

/-- **Lemma A (Power Above/Below Identity)**:
If `Φ : Emb (Fin 3) (Fin 3)` fixes an element `v` with `cd v = 1`,
then EITHER `Φ.pow 6 ≥ id` OR `Φ.pow 6 ≤ id`! -/
lemma pow_six_monotone_of_fix_cd_one (Φ : Emb (Fin 3) (Fin 3)) {v : FL (Fin 3)}
    (hv : cd v = 1) (hfix : Φ v = v) :
    (∀ u, u ≤ Φ.pow 6 u) ∨ (∀ u, Φ.pow 6 u ≤ u) := by
  have hdpow : ∀ k u, Φ.dual.pow k u = dual (Φ.pow k (dual u)) := by
    intro k; induction k with
    | zero => intro u; simp [Emb.pow, Emb.id]
    | succ k ih => intro u; simp [Emb.pow, Emb.comp_apply, ih]
  have hfrom_dual : (∀ u, u ≤ Φ.dual.pow 6 u) → ∀ u, Φ.pow 6 u ≤ u := by
    intro h u
    have hu := h (dual u)
    rw [hdpow 6 (dual u), dual_dual, dual_le_dual] at hu
    exact hu
  rcases cd_eq_one_cases hv with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact Or.inl (pow_six_ge_id_of_fix_top Φ hfix)
  · exact Or.inl (pow_six_ge_id_of_fix_pair_sup Φ (by decide) hfix)
  · exact Or.inl (pow_six_ge_id_of_fix_pair_sup Φ (by decide) hfix)
  · exact Or.inl (pow_six_ge_id_of_fix_pair_sup Φ (by decide) hfix)
  · right
    refine hfrom_dual (pow_six_ge_id_of_fix_top Φ.dual ?_)
    rw [Emb.dual_apply, dual_sup, dual_sup, dual_gen, dual_gen, dual_gen, hfix,
        dual_inf, dual_inf, dual_gen, dual_gen, dual_gen]
  · right
    refine hfrom_dual (@pow_six_ge_id_of_fix_pair_sup Φ.dual 0 1 (by decide) ?_)
    rw [Emb.dual_apply, dual_sup, dual_gen, dual_gen, hfix, dual_inf, dual_gen, dual_gen]
  · right
    refine hfrom_dual (@pow_six_ge_id_of_fix_pair_sup Φ.dual 0 2 (by decide) ?_)
    rw [Emb.dual_apply, dual_sup, dual_gen, dual_gen, hfix, dual_inf, dual_gen, dual_gen]
  · right
    refine hfrom_dual (@pow_six_ge_id_of_fix_pair_sup Φ.dual 1 2 (by decide) ?_)
    rw [Emb.dual_apply, dual_sup, dual_gen, dual_gen, hfix, dual_inf, dual_gen, dual_gen]

/-! ### Section 5: The 11-Element Filter `↑bot` (Lemma B) & Two-Generator Movement -/

def bot3 : FL (Fin 3) := (x0 ⊔ x1) ⊓ (x0 ⊔ x2) ⊓ (x1 ⊔ x2)

noncomputable def S11 : Finset (FL (Fin 3)) :=
  open Classical in
  { x0 ⊔ x1 ⊔ x2,
    x0 ⊔ x1, x0 ⊔ x2, x1 ⊔ x2,
    (x0 ⊔ x1) ⊓ (x0 ⊔ x2), (x0 ⊔ x1) ⊓ (x1 ⊔ x2), (x0 ⊔ x2) ⊓ (x1 ⊔ x2),
    x0 ⊔ bot3, x1 ⊔ bot3, x2 ⊔ bot3,
    bot3 }

lemma card_S11_le : S11.card ≤ 11 := by
  classical
  unfold S11
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
  simp

lemma bot3_le_pair_01 : bot3 ≤ x0 ⊔ x1 := inf_le_left.trans inf_le_left
lemma bot3_le_pair_02 : bot3 ≤ x0 ⊔ x2 := inf_le_left.trans inf_le_right
lemma bot3_le_pair_12 : bot3 ≤ x1 ⊔ x2 := inf_le_right

lemma pair_inf_not_le_bot3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (_hbc : b ≠ c) :
    ¬ ((gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ gen b ⊔ gen c) := by
  intro h
  rcases whitman h with h1 | h2 | h3 | h4
  · exact gen_not_le_sup_others hab hac (le_sup_left.trans h1)
  · exact gen_not_le_sup_others hab hac (le_sup_left.trans h2)
  · rcases inf_le_gen h3 with h31 | h32
    · exact hab (gen_le_gen.mp (le_sup_left.trans h31))
    · exact hab (gen_le_gen.mp (le_sup_left.trans h32))
  · rcases inf_le_gen h4 with h41 | h42
    · exact hac (gen_le_gen.mp (le_sup_left.trans h41))
    · exact hac (gen_le_gen.mp (le_sup_left.trans h42))

/-- Key 4-line lifting lemma for `S11`: if `gen a ≤ v` and `(gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ bot3 ⊔ v`,
then `(gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ v`! -/
lemma pair_inf_le_of_sup_bot3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v : FL (Fin 3)} (hav : gen a ≤ v)
    (h : (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ bot3 ⊔ v) :
    (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ v := by
  have hbot_le : ∀ p q : Fin 3, p ≠ q → bot3 ≤ gen p ⊔ gen q := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | exact bot3_le_pair_01
      | exact bot3_le_pair_02
      | exact bot3_le_pair_12
      | exact bot3_le_pair_01.trans (sup_comm ..).le
      | exact bot3_le_pair_02.trans (sup_comm ..).le
      | exact bot3_le_pair_12.trans (sup_comm ..).le
  rcases whitman h with h1 | h2 | h3 | h4
  · -- `gen a ⊔ gen b ≤ bot3 ⊔ v`, so `gen b ≤ bot3 ⊔ v`, hence `gen b ≤ v`!
    rcases gen_le_sup (le_sup_right.trans h1) with hb_bot | hbv
    · exact absurd (hb_bot.trans (hbot_le a c hac)) (gen_not_le_sup_others hab.symm hbc)
    · exact inf_le_left.trans (sup_le hav hbv)
  · rcases gen_le_sup (le_sup_right.trans h2) with hc_bot | hcv
    · exact absurd (hc_bot.trans (hbot_le a b hab)) (gen_not_le_sup_others hac.symm hbc.symm)
    · exact inf_le_right.trans (sup_le hav hcv)
  · exact absurd (h3.trans (hbot_le b c hbc)) (pair_inf_not_le_bot3 hab hac hbc)
  · exact h4

/-- Key structural dichotomy for the interval `[gen a, (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c)]`:
joining with `bot3` lands in the 2-element chain `{gen a ⊔ bot3, (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c)}`! -/
lemma sup_bot3_single_gen (u : FL (Fin 3)) :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      gen a ≤ u → u ≤ (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) →
      bot3 ⊔ u = gen a ⊔ bot3 ∨ bot3 ⊔ u = (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) := by
  have hbot_le : ∀ p q : Fin 3, p ≠ q → bot3 ≤ gen p ⊔ gen q := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | exact bot3_le_pair_01
      | exact bot3_le_pair_02
      | exact bot3_le_pair_12
      | exact bot3_le_pair_01.trans (sup_comm ..).le
      | exact bot3_le_pair_02.trans (sup_comm ..).le
      | exact bot3_le_pair_12.trans (sup_comm ..).le
  have hle_bot : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c → ∀ v : FL (Fin 3),
      v ≤ gen a ⊔ gen b → v ≤ gen a ⊔ gen c → v ≤ gen b ⊔ gen c → v ≤ bot3 := by
    intro a b c hab hac hbc v h1 h2 h3
    have hall : ∀ p q : Fin 3, p ≠ q → v ≤ gen p ⊔ gen q := by
      intro p q hpq
      have hp : p = a ∨ p = b ∨ p = c := by omega
      have hq : q = a ∨ q = b ∨ q = c := by omega
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
        | exact absurd rfl hpq
        | exact h1
        | exact h2
        | exact h3
        | exact h1.trans (sup_comm ..).le
        | exact h2.trans (sup_comm ..).le
        | exact h3.trans (sup_comm ..).le
    exact le_inf (le_inf (hall 0 1 (by decide)) (hall 0 2 (by decide))) (hall 1 2 (by decide))
  obtain ⟨t, rfl⟩ := mk_surjective u
  induction t with
  | var i =>
      intro a b c _ _ _ hge _
      have hia : a = i := gen_le_gen.mp hge
      subst hia
      left; exact sup_comm ..
  | sup s₁ s₂ ih1 ih2 =>
      intro a b c hab hac hbc hge hle
      rw [mk_sup] at hge hle ⊢
      have hle1 : mk s₁ ≤ (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) := le_sup_left.trans hle
      have hle2 : mk s₂ ≤ (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) := le_sup_right.trans hle
      by_cases ha1 : gen a ≤ mk s₁
      · by_cases ha2 : gen a ≤ mk s₂
        · have hchain : gen a ⊔ bot3 ≤ (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) :=
            sup_le (le_inf le_sup_left le_sup_left) (le_inf (hbot_le a b hab) (hbot_le a c hac))
          have hrew : bot3 ⊔ (mk s₁ ⊔ mk s₂) = (bot3 ⊔ mk s₁) ⊔ (bot3 ⊔ mk s₂) :=
            le_antisymm
              (sup_le (le_sup_left.trans le_sup_left)
                (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)))
              (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
                (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
          rw [hrew]
          rcases ih1 a b c hab hac hbc ha1 hle1 with h1 | h1 <;>
            rcases ih2 a b c hab hac hbc ha2 hle2 with h2 | h2
          · left; rw [h1, h2, sup_idem]
          · right; rw [h1, h2, sup_eq_right.mpr hchain]
          · right; rw [h1, h2, sup_eq_left.mpr hchain]
          · right; rw [h1, h2, sup_idem]
        · have hs2_le_bc : mk s₂ ≤ gen b ⊔ gen c :=
            (split_sup hab hac hbc (mk s₂)).resolve_left ha2
          have hs2_bot : mk s₂ ≤ bot3 :=
            hle_bot a b c hab hac hbc (mk s₂) (hle2.trans inf_le_left) (hle2.trans inf_le_right) hs2_le_bc
          have hrew : bot3 ⊔ (mk s₁ ⊔ mk s₂) = bot3 ⊔ mk s₁ := by
            rw [sup_comm (mk s₁) (mk s₂), ← sup_assoc, sup_eq_left.mpr hs2_bot]
          rw [hrew]
          exact ih1 a b c hab hac hbc ha1 hle1
      · have hs1_le_bc : mk s₁ ≤ gen b ⊔ gen c :=
          (split_sup hab hac hbc (mk s₁)).resolve_left ha1
        have hs1_bot : mk s₁ ≤ bot3 :=
          hle_bot a b c hab hac hbc (mk s₁) (hle1.trans inf_le_left) (hle1.trans inf_le_right) hs1_le_bc
        have ha2 : gen a ≤ mk s₂ := (gen_le_sup hge).resolve_left ha1
        have hrew : bot3 ⊔ (mk s₁ ⊔ mk s₂) = bot3 ⊔ mk s₂ := by
          rw [← sup_assoc, sup_eq_left.mpr hs1_bot]
        rw [hrew]
        exact ih2 a b c hab hac hbc ha2 hle2
  | inf s₁ s₂ ih1 ih2 =>
      intro a b c hab hac hbc hge hle
      rw [mk_inf] at hge hle ⊢
      have ha1 : gen a ≤ mk s₁ := hge.trans inf_le_left
      have ha2 : gen a ≤ mk s₂ := hge.trans inf_le_right
      by_cases h1 : mk s₁ ≤ gen a ⊔ bot3
      · left
        exact le_antisymm
          (sup_le le_sup_right (inf_le_left.trans h1))
          (sup_le (hge.trans le_sup_right) le_sup_left)
      · by_cases h2 : mk s₂ ≤ gen a ⊔ bot3
        · left
          exact le_antisymm
            (sup_le le_sup_right (inf_le_right.trans h2))
            (sup_le (hge.trans le_sup_right) le_sup_left)
        · have hge_pair : ∀ (r : FL (Fin 3)),
              (gen a ≤ r → r ≤ (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) →
                bot3 ⊔ r = gen a ⊔ bot3 ∨ bot3 ⊔ r = (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c)) →
              gen a ≤ r → ¬ (r ≤ gen a ⊔ bot3) → (gen a ⊔ gen b) ⊓ (gen a ⊔ gen c) ≤ r := by
            intro r ihr har hnot
            by_cases hb : gen b ≤ r
            · exact inf_le_left.trans (sup_le har hb)
            · by_cases hc : gen c ≤ r
              · exact inf_le_right.trans (sup_le har hc)
              · have hle_ac : r ≤ gen a ⊔ gen c := (split_sup hab.symm hbc hac (r)).resolve_left hb
                have hle_ab : r ≤ gen a ⊔ gen b := (split_sup hac.symm hbc.symm hab (r)).resolve_left hc
                rcases ihr har (le_inf hle_ab hle_ac) with hbot_eq | hpair_eq
                · exact absurd (le_sup_right.trans hbot_eq.le) hnot
                · exact pair_inf_le_of_sup_bot3 hab hac hbc har hpair_eq.symm.le
          have hge1 := hge_pair (mk s₁) (ih1 a b c hab hac hbc) ha1 h1
          have hge2 := hge_pair (mk s₂) (ih2 a b c hab hac hbc) ha2 h2
          right
          exact le_antisymm
            (sup_le (le_inf (hbot_le a b hab) (hbot_le a c hac)) hle)
            ((le_inf hge1 hge2).trans le_sup_right)

/-- **Every element `u ∈ FL (Fin 3)` satisfies `bot3 ⊔ u ∈ S11`!** -/
lemma sup_bot3_mem_S11 (u : FL (Fin 3)) : bot3 ⊔ u ∈ S11 := by
  classical
  have hmem : ∀ w : FL (Fin 3),
      (w = x0 ⊔ x1 ⊔ x2 ∨ w = x0 ⊔ x1 ∨ w = x0 ⊔ x2 ∨ w = x1 ⊔ x2 ∨
       w = (x0 ⊔ x1) ⊓ (x0 ⊔ x2) ∨ w = (x0 ⊔ x1) ⊓ (x1 ⊔ x2) ∨ w = (x0 ⊔ x2) ⊓ (x1 ⊔ x2) ∨
       w = x0 ⊔ bot3 ∨ w = x1 ⊔ bot3 ∨ w = x2 ⊔ bot3 ∨ w = bot3) → w ∈ S11 := by
    intro w hw; simp only [S11, Finset.mem_insert, Finset.mem_singleton]; exact hw
  apply hmem
  by_cases h0 : x0 ≤ u <;> by_cases h1 : x1 ≤ u <;> by_cases h2 : x2 ≤ u
  · left
    exact le_antisymm (sup_le (bot3_le_pair_01.trans le_sup_left) (FL3_le_top u))
      ((sup_le (sup_le h0 h1) h2).trans le_sup_right)
  · have hle : u ≤ x0 ⊔ x1 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h2
    right; left
    exact le_antisymm (sup_le bot3_le_pair_01 hle) ((sup_le h0 h1).trans le_sup_right)
  · have hle : u ≤ x0 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h1
    right; right; left
    exact le_antisymm (sup_le bot3_le_pair_02 hle) ((sup_le h0 h2).trans le_sup_right)
  · have hle1 : u ≤ x0 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h1
    have hle2 : u ≤ x0 ⊔ x1 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h2
    rcases sup_bot3_single_gen u 0 1 2 (by decide) (by decide) (by decide) h0 (le_inf hle2 hle1) with h | h
    · right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; left; exact h
  · have hle : u ≤ x1 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h0
    right; right; right; left
    exact le_antisymm (sup_le bot3_le_pair_12 hle) ((sup_le h1 h2).trans le_sup_right)
  · have hle0 : u ≤ x1 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h0
    have hle2 : u ≤ x1 ⊔ x0 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h2
    rcases sup_bot3_single_gen u 1 0 2 (by decide) (by decide) (by decide) h1 (le_inf hle2 hle0) with h | h
    · right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; left
      rw [h, sup_comm x1 x0]
  · have hle0 : u ≤ x2 ⊔ x1 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h0
    have hle1 : u ≤ x2 ⊔ x0 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h1
    rcases sup_bot3_single_gen u 2 0 1 (by decide) (by decide) (by decide) h2 (le_inf hle1 hle0) with h | h
    · right; right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; left
      rw [h, sup_comm x2 x0, sup_comm x2 x1]
  · have hle0 : u ≤ x1 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h0
    have hle1 : u ≤ x0 ⊔ x2 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h1
    have hle2 : u ≤ x0 ⊔ x1 := (split_sup (by decide) (by decide) (by decide) u).resolve_left h2
    have hbot : u ≤ bot3 := le_inf (le_inf hle2 hle1) hle0
    right; right; right; right; right; right; right; right; right; right
    exact sup_eq_left.mpr hbot

lemma mem_S11_of_bot3_le {u : FL (Fin 3)} (h : bot3 ≤ u) : u ∈ S11 := by
  have heq : bot3 ⊔ u = u := sup_eq_right.mpr h
  rw [← heq]
  exact sup_bot3_mem_S11 u

/-- **Lemma B (Strict-above-identity on all 3 generators ⇒ `Fix(Ψ) ⊆ ↑bot3 ⊆ S11`)**:
If `Ψ : Emb (Fin 3) (Fin 3)` satisfies `gen i < Ψ (gen i)` for all `i : Fin 3`,
then every fixed point `u` of `Ψ` satisfies `bot3 ≤ u`! -/
lemma fix_all_strict_above_ge_bot3 (Ψ : Emb (Fin 3) (Fin 3))
    (hstrict : ∀ i : Fin 3, gen i < Ψ (gen i)) :
    ∀ d : ℕ, ∀ u : FL (Fin 3), cd u = d → Ψ u = u → bot3 ≤ u := by
  classical
  have hge : ∀ u : FL (Fin 3), u ≤ Ψ u := emb_ge_id_of_gens Ψ (fun i => (hstrict i).le)
  have hcov0 : x0 ⊔ (x1 ⊓ x2) ≤ Ψ x0 := upper_cover_gen (by decide) (by decide) (by decide) (hstrict 0)
  have hcov1 : x1 ⊔ (x0 ⊓ x2) ≤ Ψ x1 := upper_cover_gen (by decide) (by decide) (by decide) (hstrict 1)
  have hcov2 : x2 ⊔ (x0 ⊓ x1) ≤ Ψ x2 := upper_cover_gen (by decide) (by decide) (by decide) (hstrict 2)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro u hcd hfix
    by_cases hd0 : d = 0
    · obtain ⟨i, rfl⟩ := cd_eq_zero_iff.mp (hd0 ▸ hcd)
      exact absurd hfix.le (not_le_of_gt (hstrict i))
    · by_cases hd1 : d = 1
      · rcases cd_eq_one_cases (hd1 ▸ hcd) with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        · exact bot3_le_pair_01.trans le_sup_left
        · exact bot3_le_pair_01
        · exact bot3_le_pair_02
        · exact bot3_le_pair_12
        · exfalso
          have hle : x0 ⊓ x2 ≤ Ψ (x0 ⊓ x1 ⊓ x2) := by
            rw [Ψ.map_inf, Ψ.map_inf]
            exact le_inf (le_inf (inf_le_left.trans (le_sup_left.trans hcov0)) (le_sup_right.trans hcov1))
              (inf_le_right.trans (le_sup_left.trans hcov2))
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans (inf_le_left.trans inf_le_right))
        · exfalso
          have hle : x1 ⊓ x2 ≤ Ψ (x0 ⊓ x1) := by
            rw [Ψ.map_inf]
            exact le_inf (le_sup_right.trans hcov0) (inf_le_left.trans (le_sup_left.trans hcov1))
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
        · exfalso
          have hle : x1 ⊓ x2 ≤ Ψ (x0 ⊓ x2) := by
            rw [Ψ.map_inf]
            exact le_inf (le_sup_right.trans hcov0) (inf_le_right.trans (le_sup_left.trans hcov2))
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
        · exfalso
          have hle : x0 ⊓ x2 ≤ Ψ (x1 ⊓ x2) := by
            rw [Ψ.map_inf]
            exact le_inf (le_sup_right.trans hcov1) (inf_le_right.trans (le_sup_left.trans hcov2))
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
      · have hd2 : 2 ≤ d := by omega
        rcases trichotomy u with ⟨i, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
        · rw [cd_gen] at hcd; omega
        · have hex : ∃ a ∈ J, 1 ≤ cd a := by
            have hsup : 1 ≤ J.sup cd := by rw [cd_eq_of_isCanonJoin hJ] at hcd; omega
            by_contra hnone
            push Not at hnone
            have h0 : J.sup cd ≤ 0 := Finset.sup_le (fun a ha => by have := hnone a ha; omega)
            omega
          obtain ⟨a, haJ, hacd⟩ := hex
          have hng : ¬ ∃ i, a = gen i := by rintro ⟨i, rfl⟩; rw [cd_gen] at hacd; omega
          obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin Ψ hJ
          rw [hfix] at hJ'
          have hJeq : J' = J := isCanonJoin_unique hJ' hJ
          rw [hJeq] at hpres
          have hΨaJ : Ψ a ∈ J := hpres a haJ hng
          have hafix : Ψ a = a := (hJ.antichain a haJ (Ψ a) hΨaJ (hge a)).symm
          have halt : cd a < d := by
            rw [cd_eq_of_isCanonJoin hJ] at hcd
            have hle : cd a ≤ J.sup cd := Finset.le_sup (f := cd) haJ
            omega
          exact (ih (cd a) halt a rfl hafix).trans (hJ.sup_eq ▸ Finset.le_sup' id haJ)
        · obtain ⟨M', hM', hpres⟩ := emb_isCanonMeet Ψ hM
          rw [hfix] at hM'
          have hMeq : M' = M := isCanonMeet_unique hM' hM
          rw [hMeq] at hpres
          rw [← hM.inf_eq, Finset.le_inf'_iff]
          intro a haM
          have hng : ¬ ∃ i, a = gen i := by
            rintro ⟨i, rfl⟩
            have hle : (M.image Ψ).inf' (hM.nonempty.image Ψ) id ≤ gen i := by
              rw [emb_map_finset_inf' Ψ M hM.nonempty, hM.inf_eq, hfix]
              exact hM.inf_eq ▸ Finset.inf'_le id haM
            obtain ⟨y, hy, hyi⟩ := finset_inf_le_gen (M.image Ψ) (hM.nonempty.image Ψ) hle
            obtain ⟨b, hbM, rfl⟩ := Finset.mem_image.mp hy
            have hbi : b ≤ gen i := (hge b).trans hyi
            have hbeq : b = gen i := hM.antichain b hbM (gen i) haM hbi
            subst hbeq
            exact not_le_of_gt (hstrict i) hyi
          have hΨaM : Ψ a ∈ M := hpres a haM hng
          have hafix : Ψ a = a := (hM.antichain a haM (Ψ a) hΨaM (hge a)).symm
          have halt : cd a < d := by
            rw [cd_eq_of_isCanonMeet hM] at hcd
            have hle : cd a ≤ M.sup cd := Finset.le_sup (f := cd) haM
            omega
          exact ih (cd a) halt a rfl hafix

/-- `FL (Fin 3)` has strictly more than 11 elements (12 elements separated by `FL (Fin 3) → Bool`). -/
lemma FL3_not_emb_into_S11 (Θ : Emb (Fin 3) (Fin 3)) :
    ¬ (∀ u : FL (Fin 3), Θ u ∈ S11) := by
  classical
  intro hall
  let v0 : Term (Fin 3) := Term.var 0
  let v1 : Term (Fin 3) := Term.var 1
  let v2 : Term (Fin 3) := Term.var 2
  let ts : Fin 12 → Term (Fin 3)
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => Term.sup v0 v1
    | 4 => Term.sup v0 v2
    | 5 => Term.sup v1 v2
    | 6 => Term.sup (Term.sup v0 v1) v2
    | 7 => Term.inf v0 v1
    | 8 => Term.inf v0 v2
    | 9 => Term.inf v1 v2
    | 10 => Term.inf (Term.inf v0 v1) v2
    | 11 => Term.sup v0 (Term.inf v1 v2)
  let ev (b0 b1 b2 : Bool) : FL (Fin 3) → Bool :=
    evalHom (fun i : Fin 3 => match i with | 0 => b0 | 1 => b1 | 2 => b2)
  have h12inj : Function.Injective (fun i : Fin 12 => mk (ts i)) := by
    intro i j hij
    by_contra hne
    have htr : ∀ b0 b1 b2 : Bool, ev b0 b1 b2 (mk (ts i)) = ev b0 b1 b2 (mk (ts j)) :=
      fun b0 b1 b2 => congrArg (ev b0 b1 b2) hij
    have : ∀ i j : Fin 12, i ≠ j →
        ∃ b0 b1 b2 : Bool,
          Term.eval (fun k : Fin 3 => match k with | 0 => b0 | 1 => b1 | 2 => b2) (ts i) ≠
          Term.eval (fun k : Fin 3 => match k with | 0 => b0 | 1 => b1 | 2 => b2) (ts j) := by
      decide
    obtain ⟨b0, b1, b2, hdiff⟩ := this i j hne
    exact hdiff (htr b0 b1 b2)
  have hcard12 : 12 ≤ S11.card := by
    have hinj : Function.Injective (fun i : Fin 12 => Θ (mk (ts i))) := Θ.inj.comp h12inj
    have hsub : (Finset.univ.image (fun i : Fin 12 => Θ (mk (ts i)))) ⊆ S11 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hall (mk (ts i))
    calc 12 = (Finset.univ : Finset (Fin 12)).card := by simp
      _ = (Finset.univ.image (fun i : Fin 12 => Θ (mk (ts i)))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S11.card := Finset.card_le_card hsub
  have hle11 := card_S11_le
  omega

/-- **Two-Generator Movement Theorem (2 lines!)**:
A proper self-embedding `Ψ : Emb (Fin 3) (Fin 3)` with `Ψ ≥ id` CANNOT fix two distinct generators! -/
lemma not_fix_two_gens_ge (Ψ : Emb (Fin 3) (Fin 3)) (hprop : IsProper Ψ)
    (hge : ∀ u, u ≤ Ψ u) {a b : Fin 3} (hab : a ≠ b)
    (ha : Ψ (gen a) = gen a) (hb : Ψ (gen b) = gen b) : False := by
  have ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have hclt : gen c < Ψ (gen c) := by
    apply lt_of_le_of_ne (hge (gen c))
    intro hceq
    apply hprop
    have hid : Ψ.hom = LatticeHom.id (FL (Fin 3)) := by
      refine hom_ext fun i => ?_
      have : i = a ∨ i = b ∨ i = c := by omega
      rcases this with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hceq.symm
    intro y; exact ⟨y, DFunLike.congr_fun hid y⟩
  have hcov : gen c ⊔ (gen a ⊓ gen b) ≤ Ψ (gen c) := upper_cover_gen hca hcb hab hclt
  have hle : Ψ (gen a ⊓ gen b) ≤ Ψ (gen c) := by
    rw [Ψ.map_inf, ha, hb]
    exact le_sup_right.trans hcov
  exact inf_others_not_le_gen hca hcb (Ψ.le_iff.mp hle)

/-! ### Section 6: Lemma C (`Fix(Ψ) ⊆ ↑(z ⊓ (x ⊔ y))`) & Final Contradiction -/

/-- **Lemma C**: If `Ψ : Emb (Fin 3) (Fin 3)` fixes `x2` and moves `x0, x1` strictly upward,
then EVERY fixed point `u` of `Ψ` satisfies `x2 ⊓ (x0 ⊔ x1) ≤ u`! -/
lemma fix_two_strict_above_ge_z0 (Ψ : Emb (Fin 3) (Fin 3))
    (h0 : x0 < Ψ x0) (h1 : x1 < Ψ x1) (h2 : Ψ x2 = x2) :
    ∀ d : ℕ, ∀ u : FL (Fin 3), cd u = d → Ψ u = u → x2 ⊓ (x0 ⊔ x1) ≤ u := by
  classical
  have hge : ∀ u : FL (Fin 3), u ≤ Ψ u := emb_ge_id_of_gens Ψ (fun i => by
    fin_cases i; exact h0.le; exact h1.le; exact h2.symm.le)
  have hcov0 : x0 ⊔ (x1 ⊓ x2) ≤ Ψ x0 := upper_cover_gen (by decide) (by decide) (by decide) h0
  have hcov1 : x1 ⊔ (x0 ⊓ x2) ≤ Ψ x1 := upper_cover_gen (by decide) (by decide) (by decide) h1
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro u hcd hfix
    by_cases hd0 : d = 0
    · obtain ⟨i, rfl⟩ := cd_eq_zero_iff.mp (hd0 ▸ hcd)
      fin_cases i
      · exact absurd hfix.le (not_le_of_gt h0)
      · exact absurd hfix.le (not_le_of_gt h1)
      · exact inf_le_left
    · by_cases hd1 : d = 1
      · rcases cd_eq_one_cases (hd1 ▸ hcd) with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        · exact inf_le_right.trans le_sup_left
        · exact inf_le_right
        · exact inf_le_left.trans le_sup_right
        · exact inf_le_left.trans le_sup_right
        · exfalso
          have hle : x1 ⊓ x2 ≤ Ψ (x0 ⊓ x1 ⊓ x2) := by
            rw [Ψ.map_inf, Ψ.map_inf, h2]
            exact le_inf (le_inf (le_sup_right.trans hcov0) (inf_le_left.trans (le_sup_left.trans hcov1))) inf_le_right
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans (inf_le_left.trans inf_le_left))
        · exfalso
          have hle : x1 ⊓ x2 ≤ Ψ (x0 ⊓ x1) := by
            rw [Ψ.map_inf]
            exact le_inf (le_sup_right.trans hcov0) (inf_le_left.trans (le_sup_left.trans hcov1))
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
        · exfalso
          have hle : x1 ⊓ x2 ≤ Ψ (x0 ⊓ x2) := by
            rw [Ψ.map_inf, h2]
            exact le_inf (le_sup_right.trans hcov0) inf_le_right
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
        · exfalso
          have hle : x0 ⊓ x2 ≤ Ψ (x1 ⊓ x2) := by
            rw [Ψ.map_inf, h2]
            exact le_inf (le_sup_right.trans hcov1) inf_le_right
          rw [hfix] at hle
          exact inf_others_not_le_gen (by decide) (by decide) (hle.trans inf_le_left)
      · have hd2 : 2 ≤ d := by omega
        rcases trichotomy u with ⟨i, rfl⟩ | ⟨J, hJ⟩ | ⟨M, hM⟩
        · rw [cd_gen] at hcd; omega
        · have hex : ∃ a ∈ J, 1 ≤ cd a := by
            have hsup : 1 ≤ J.sup cd := by rw [cd_eq_of_isCanonJoin hJ] at hcd; omega
            by_contra hnone
            push Not at hnone
            have h0' : J.sup cd ≤ 0 := Finset.sup_le (fun a ha => by have := hnone a ha; omega)
            omega
          obtain ⟨a, haJ, hacd⟩ := hex
          have hng : ¬ ∃ i, a = gen i := by rintro ⟨i, rfl⟩; rw [cd_gen] at hacd; omega
          obtain ⟨J', hJ', hpres⟩ := emb_isCanonJoin Ψ hJ
          rw [hfix] at hJ'
          have hJeq : J' = J := isCanonJoin_unique hJ' hJ
          rw [hJeq] at hpres
          have hΨaJ : Ψ a ∈ J := hpres a haJ hng
          have hafix : Ψ a = a := (hJ.antichain a haJ (Ψ a) hΨaJ (hge a)).symm
          have halt : cd a < d := by
            rw [cd_eq_of_isCanonJoin hJ] at hcd
            have hle : cd a ≤ J.sup cd := Finset.le_sup (f := cd) haJ
            omega
          exact (ih (cd a) halt a rfl hafix).trans (hJ.sup_eq ▸ Finset.le_sup' id haJ)
        · obtain ⟨M', hM', hpres⟩ := emb_isCanonMeet Ψ hM
          rw [hfix] at hM'
          have hMeq : M' = M := isCanonMeet_unique hM' hM
          rw [hMeq] at hpres
          rw [← hM.inf_eq, Finset.le_inf'_iff]
          intro a haM
          by_cases hgen : ∃ i, a = gen i
          · obtain ⟨i, rfl⟩ := hgen
            fin_cases i
            · exfalso
              have hle : (M.image Ψ).inf' (hM.nonempty.image Ψ) id ≤ x0 := by
                rw [emb_map_finset_inf' Ψ M hM.nonempty, hM.inf_eq, hfix]
                exact hM.inf_eq ▸ Finset.inf'_le id haM
              obtain ⟨y, hy, hy0⟩ := finset_inf_le_gen (M.image Ψ) (hM.nonempty.image Ψ) hle
              obtain ⟨b, hbM, rfl⟩ := Finset.mem_image.mp hy
              have hbeq : b = x0 := hM.antichain b hbM x0 haM ((hge b).trans hy0)
              subst hbeq
              exact not_le_of_gt h0 hy0
            · exfalso
              have hle : (M.image Ψ).inf' (hM.nonempty.image Ψ) id ≤ x1 := by
                rw [emb_map_finset_inf' Ψ M hM.nonempty, hM.inf_eq, hfix]
                exact hM.inf_eq ▸ Finset.inf'_le id haM
              obtain ⟨y, hy, hy1⟩ := finset_inf_le_gen (M.image Ψ) (hM.nonempty.image Ψ) hle
              obtain ⟨b, hbM, rfl⟩ := Finset.mem_image.mp hy
              have hbeq : b = x1 := hM.antichain b hbM x1 haM ((hge b).trans hy1)
              subst hbeq
              exact not_le_of_gt h1 hy1
            · exact inf_le_left
          · have hΨaM : Ψ a ∈ M := hpres a haM hgen
            have hafix : Ψ a = a := (hM.antichain a haM (Ψ a) hΨaM (hge a)).symm
            have halt : cd a < d := by
              rw [cd_eq_of_isCanonMeet hM] at hcd
              have hle : cd a ≤ M.sup cd := Finset.le_sup (f := cd) haM
              omega
            exact ih (cd a) halt a rfl hafix

/-- **4-Line Final Kill**: No self-embedding `Ψ₁ : Emb (Fin 3) (Fin 3)` fixing `x2` can have
`x2 ⊓ (x0 ⊔ x1) ≤ Ψ₁ x0`! -/
lemma no_emb_fixing_x2_above_z0 (Ψ₁ : Emb (Fin 3) (Fin 3))
    (hz : Ψ₁ x2 = x2) (h0 : x2 ⊓ (x0 ⊔ x1) ≤ Ψ₁ x0) : False := by
  have ha : Ψ₁ x0 ≤ x0 ⊔ x1 := by
    rcases @split_sup 2 0 1 (by decide) (by decide) (by decide) (Ψ₁ x0) with hge | hle
    · exfalso
      change x2 ≤ Ψ₁ x0 at hge
      rw [← hz] at hge
      have : (2 : Fin 3) = 0 := gen_le_gen.mp (Ψ₁.le_iff.mp hge)
      exact (by decide : (2 : Fin 3) ≠ 0) this
    · exact hle
  have hb : Ψ₁ x1 ≤ x0 ⊔ x1 := by
    rcases @split_sup 2 0 1 (by decide) (by decide) (by decide) (Ψ₁ x1) with hge | hle
    · exfalso
      change x2 ≤ Ψ₁ x1 at hge
      rw [← hz] at hge
      have : (2 : Fin 3) = 1 := gen_le_gen.mp (Ψ₁.le_iff.mp hge)
      exact (by decide : (2 : Fin 3) ≠ 1) this
    · exact hle
  have hle : Ψ₁ (x2 ⊓ (x0 ⊔ x1)) ≤ Ψ₁ x0 := by
    rw [Ψ₁.map_inf, Ψ₁.map_sup, hz]
    exact (inf_le_inf_left x2 (sup_le ha hb)).trans h0
  have hbad : x2 ⊓ (x0 ⊔ x1) ≤ x0 := Ψ₁.le_iff.mp hle
  rcases inf_le_gen hbad with h20 | h010
  · exact (by decide : (2 : Fin 3) ≠ 0) (gen_le_gen.mp h20)
  · exact (by decide : (1 : Fin 3) ≠ 0) (gen_le_gen.mp (le_sup_right.trans h010))

/-- No coherent triple of proper self-embeddings exists in `FL (Fin 3)`! -/
lemma no_coherent_triple (Θ₀ Θ₁ Θ₂ : Emb (Fin 3) (Fin 3))
    (hprop₁ : IsProper Θ₁) (hprop₂ : IsProper Θ₂)
    (h₁₀ : ∀ u, Θ₁ (Θ₀ u) = Θ₀ u) (h₂₁ : ∀ u, Θ₂ (Θ₁ u) = Θ₁ u) : False := by
  have upgrade : ∀ (E Θ : Emb (Fin 3) (Fin 3)), IsProper Θ → (∀ u, Θ (E u) = E u) →
      ∃ Ψ : Emb (Fin 3) (Fin 3), IsProper Ψ ∧ (∀ u, Ψ (E u) = E u) ∧
        (∀ v, Θ v = v → Ψ v = v) ∧ (∀ u, ∃ w, Ψ u = Θ w) ∧
        ((∀ u, u ≤ Ψ u) ∨ (∀ u, Ψ u ≤ u)) := by
    intro E Θ hprop hfixE
    have hcd1 : 1 ≤ cd (E (x0 ⊔ x1)) := by
      have h01 : 1 ≤ cd (x0 ⊔ x1) := by
        by_contra h
        have h0 : cd (x0 ⊔ x1) = 0 := by omega
        obtain ⟨i, hi⟩ := cd_eq_zero_iff.mp h0
        have h0i : (0 : Fin 3) = i := gen_le_gen.mp (le_sup_left.trans hi.le)
        have h1i : (1 : Fin 3) = i := gen_le_gen.mp (le_sup_right.trans hi.le)
        exact (by decide : (0 : Fin 3) ≠ 1) (h0i.trans h1i.symm)
      exact h01.trans (cd_le_emb E (x0 ⊔ x1))
    obtain ⟨m, hmpos, v, hv1, hvfix⟩ := exists_pow_fix_cd_one (cd (E (x0 ⊔ x1))) Θ (E (x0 ⊔ x1)) rfl hcd1 (hfixE _)
    let Ψ : Emb (Fin 3) (Fin 3) := (Θ.pow m).pow 6
    have hΨ_eq : ∀ a, Ψ a = Θ.pow (m * 6) a := by
      intro a
      change (Θ.pow m).pow 6 a = Θ.pow (m * 6) a
      rw [Emb.pow_apply, Emb.pow_apply]
      have : ∀ k z, (Θ.pow m : FL (Fin 3) → FL (Fin 3))^[k] z = (Θ : FL (Fin 3) → FL (Fin 3))^[m * k] z := by
        intro k z; induction k with
        | zero => simp
        | succ k ih =>
            rw [Function.iterate_succ_apply', ih, Emb.pow_apply, ← Function.iterate_add_apply]
            congr 1; ring
      exact this 6 a
    have hpos : 0 < m * 6 := Nat.mul_pos hmpos (by omega)
    have hΨ_in_im : ∀ u, ∃ w, Ψ u = Θ w := by
      intro u
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      refine ⟨Θ.pow k u, ?_⟩
      rw [hΨ_eq, hk]; rfl
    have hΨ_prop : IsProper Ψ := by
      intro hsurj; apply hprop; intro y
      obtain ⟨u, hu⟩ := hsurj y
      obtain ⟨w, hw⟩ := hΨ_in_im u
      exact ⟨w, hw.symm.trans hu⟩
    have hΨ_fix : ∀ v, Θ v = v → Ψ v = v := by
      intro w hw
      rw [hΨ_eq, Emb.pow_apply]
      exact Function.iterate_fixed hw (m * 6)
    exact ⟨Ψ, hΨ_prop, fun u => hΨ_fix (E u) (hfixE u), hΨ_fix, hΨ_in_im,
      pow_six_monotone_of_fix_cd_one (Θ.pow m) hv1 hvfix⟩
  obtain ⟨Ψ₁, hΨ₁_prop, hΨ₁_fix0, _, hΨ₁_im, hΨ₁_mono⟩ := upgrade Θ₀ Θ₁ hprop₁ h₁₀
  obtain ⟨Ψ₂, hΨ₂_prop, hΨ₂_fix1, _, _, hΨ₂_mono⟩ := upgrade Θ₁ Θ₂ hprop₂ h₂₁
  have hΨ₂_fixΨ₁ : ∀ u, Ψ₂ (Ψ₁ u) = Ψ₁ u := by
    intro u
    obtain ⟨w, hw⟩ := hΨ₁_im u
    rw [hw]; exact hΨ₂_fix1 w
  have hex_fix_gen : ∀ (E Ψ : Emb (Fin 3) (Fin 3)),
      (∀ u, Ψ (E u) = E u) → ((∀ u, u ≤ Ψ u) ∨ (∀ u, Ψ u ≤ u)) →
      ∃ i : Fin 3, Ψ (gen i) = gen i := by
    intro E Ψ hfixE hmono
    by_contra hnone
    push Not at hnone
    rcases hmono with hge | hle
    · have hstrict : ∀ i : Fin 3, gen i < Ψ (gen i) := fun i =>
        lt_of_le_of_ne (hge (gen i)) (Ne.symm (hnone i))
      exact FL3_not_emb_into_S11 E (fun u =>
        mem_S11_of_bot3_le (fix_all_strict_above_ge_bot3 Ψ hstrict (cd (E u)) (E u) rfl (hfixE u)))
    · have hstrictd : ∀ i : Fin 3, gen i < Ψ.dual (gen i) := by
        intro i
        apply lt_of_le_of_ne
        · rw [Emb.dual_apply, dual_gen, ← dual_le_dual, dual_dual, dual_gen]; exact hle (gen i)
        · intro heq; apply hnone i
          rw [Emb.dual_apply, dual_gen] at heq
          have := congrArg dual heq; simpa using this.symm
      have hfixd : ∀ u, Ψ.dual (E.dual u) = E.dual u := by
        intro u; simp [Emb.dual_apply, hfixE (dual u)]
      exact FL3_not_emb_into_S11 E.dual (fun u =>
        mem_S11_of_bot3_le (fix_all_strict_above_ge_bot3 Ψ.dual hstrictd (cd (E.dual u)) (E.dual u) rfl (hfixd u)))
  obtain ⟨k, hk⟩ := hex_fix_gen Θ₀ Ψ₁ hΨ₁_fix0 hΨ₁_mono
  let π : Fin 3 ≃ Fin 3 := Equiv.swap k 2
  let conj : Emb (Fin 3) (Fin 3) → Emb (Fin 3) (Fin 3) := fun e =>
    { hom :=
        { toFun := fun u => mapEquiv π (e ((mapEquiv π).symm u))
          map_sup' := fun a b => by
            simp only [OrderIso.map_sup, e.map_sup]
          map_inf' := fun a b => by
            simp only [OrderIso.map_inf, e.map_inf] }
      inj := (mapEquiv π).injective.comp (e.inj.comp (mapEquiv π).symm.injective) }
  let Φ₁ := conj Ψ₁
  let Φ₂ := conj Ψ₂
  have hΦ₁_x2 : Φ₁ x2 = x2 := by
    change mapEquiv π (Ψ₁ ((mapEquiv π).symm (gen 2))) = gen 2
    have hsym : (mapEquiv π).symm (gen 2) = gen k := by
      apply (mapEquiv π).injective
      simp [π]
    rw [hsym, hk]
    simp [π]
  have hΦ₂_fix1 : ∀ u, Φ₂ (Φ₁ u) = Φ₁ u := by
    intro u
    change mapEquiv π (Ψ₂ ((mapEquiv π).symm (mapEquiv π (Ψ₁ ((mapEquiv π).symm u))))) =
      mapEquiv π (Ψ₁ ((mapEquiv π).symm u))
    simp [hΨ₂_fixΨ₁]
  have hΦ₂_x2 : Φ₂ x2 = x2 := by
    have := hΦ₂_fix1 x2; rw [hΦ₁_x2] at this; exact this
  have hΦ₂_prop : IsProper Φ₂ := by
    intro hsurj; apply hΨ₂_prop; intro y
    obtain ⟨u, hu⟩ := hsurj (mapEquiv π y)
    exact ⟨(mapEquiv π).symm u, (mapEquiv π).injective hu⟩
  have hΦ₂_mono : (∀ u, u ≤ Φ₂ u) ∨ (∀ u, Φ₂ u ≤ u) := by
    rcases hΨ₂_mono with hge | hle
    · left; intro u
      change u ≤ mapEquiv π (Ψ₂ ((mapEquiv π).symm u))
      have h := hge ((mapEquiv π).symm u)
      have h' := (mapEquiv π).monotone h
      simpa using h'
    · right; intro u
      change mapEquiv π (Ψ₂ ((mapEquiv π).symm u)) ≤ u
      have h := hle ((mapEquiv π).symm u)
      have h' := (mapEquiv π).monotone h
      simpa using h'
  rcases hΦ₂_mono with hge | hle
  · have h0 : x0 < Φ₂ x0 := lt_of_le_of_ne (hge x0) (fun heq =>
      not_fix_two_gens_ge Φ₂ hΦ₂_prop hge (by decide) heq.symm hΦ₂_x2)
    have h1 : x1 < Φ₂ x1 := lt_of_le_of_ne (hge x1) (fun heq =>
      not_fix_two_gens_ge Φ₂ hΦ₂_prop hge (by decide) heq.symm hΦ₂_x2)
    have hz0 : x2 ⊓ (x0 ⊔ x1) ≤ Φ₁ x0 :=
      fix_two_strict_above_ge_z0 Φ₂ h0 h1 hΦ₂_x2 (cd (Φ₁ x0)) (Φ₁ x0) rfl (hΦ₂_fix1 x0)
    exact no_emb_fixing_x2_above_z0 Φ₁ hΦ₁_x2 hz0
  · have hΦ₂d_ge : ∀ u, u ≤ Φ₂.dual u := by
      intro u; rw [Emb.dual_apply, ← dual_le_dual, dual_dual]; exact hle (dual u)
    have hΦ₂d_prop : IsProper Φ₂.dual := by
      intro hsurj; apply hΦ₂_prop; intro y
      obtain ⟨u, hu⟩ := hsurj (dual y)
      refine ⟨dual u, ?_⟩
      have := congrArg dual hu; simpa [Emb.dual_apply] using this
    have hΦ₁d_x2 : Φ₁.dual x2 = x2 := by simp [Emb.dual_apply, hΦ₁_x2]
    have hΦ₂d_x2 : Φ₂.dual x2 = x2 := by simp [Emb.dual_apply, hΦ₂_x2]
    have hΦ₂d_fix1 : ∀ u, Φ₂.dual (Φ₁.dual u) = Φ₁.dual u := by
      intro u; simp [Emb.dual_apply, hΦ₂_fix1 (dual u)]
    have h0 : x0 < Φ₂.dual x0 := lt_of_le_of_ne (hΦ₂d_ge x0) (fun heq =>
      not_fix_two_gens_ge Φ₂.dual hΦ₂d_prop hΦ₂d_ge (by decide) heq.symm hΦ₂d_x2)
    have h1 : x1 < Φ₂.dual x1 := lt_of_le_of_ne (hΦ₂d_ge x1) (fun heq =>
      not_fix_two_gens_ge Φ₂.dual hΦ₂d_prop hΦ₂d_ge (by decide) heq.symm hΦ₂d_x2)
    have hz0 : x2 ⊓ (x0 ⊔ x1) ≤ Φ₁.dual x0 :=
      fix_two_strict_above_ge_z0 Φ₂.dual h0 h1 hΦ₂d_x2 (cd (Φ₁.dual x0)) (Φ₁.dual x0) rfl (hΦ₂d_fix1 x0)
    exact no_emb_fixing_x2_above_z0 Φ₁.dual hΦ₁d_x2 hz0

end FL3Analysis

lemma main_proof :
    ∀ (X L F : Type u) [Lattice L] [Lattice F] (gen : X → L) (three : Fin 3 → F),
      IsFreeOn gen → IsFreeOn three →
        ¬ ∃ chain : ℕ → Sublattice L,
          StrictMono chain ∧ ∀ k, Nonempty (↥(chain k) ≃o F) := by
  intro X L F _ _ gen three hgen hthree ⟨chain, hstrict, hiso⟩
  let eL : L ≃o FL X := orderIsoFLSame hgen
  let eF : F ≃o FL (Fin 3) := orderIsoFLZero hthree
  let eL_hom : LatticeHom L (FL X) :=
    { toFun := eL
      map_sup' := fun a b => eL.map_sup a b
      map_inf' := fun a b => eL.map_inf a b }
  let chain' : ℕ → Sublattice (FL X) := fun k => (chain k).map eL_hom
  have hstrict' : StrictMono chain' := by
    intro i j hij
    have hlt : chain i < chain j := hstrict hij
    refine lt_of_le_of_ne ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hlt.le hx, rfl⟩
    · intro heq
      apply ne_of_lt hlt
      apply le_antisymm hlt.le
      intro x hx
      have hmem : eL x ∈ chain' j := ⟨x, hx, rfl⟩
      rw [← heq] at hmem
      obtain ⟨x', hx', hxx'⟩ := hmem
      exact (eL.injective hxx') ▸ hx'
  have hiso' : ∀ k, Nonempty (↥(chain' k) ≃o FL (Fin 3)) := by
    intro k
    obtain ⟨ik⟩ := hiso k
    let subIso : ↥(chain k) ≃o ↥(chain' k) :=
      { toFun := fun x => ⟨eL x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨eL.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          have : eL.symm y.1 = x := by rw [← hxy]; simp [eL_hom]
          exact this ▸ hx⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp)
        map_rel_iff' := fun {a b} => eL.map_rel_iff }
    exact ⟨subIso.symm.trans (ik.trans eF)⟩
  obtain ⟨Θ₀, Θ₁, Θ₂, _, hprop₁, hprop₂, h₁₀, h₂₁⟩ := exists_coherent_triple chain' hstrict' hiso'
  exact no_coherent_triple Θ₀ Θ₁ Θ₂ hprop₁ hprop₂ h₁₀ h₂₁

end Arxiv261118541

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18541.main :=
  Arxiv261118541.main_proof
