import OMAStatements.S_mo_61361
import Mathlib

namespace OMA61361

open OMA.S_mo_61361

def leaf (n : ℕ) : List ℕ := List.replicate n 0 ++ [1]

def tree : Set (List ℕ) := {l | ∃ n : ℕ, l <+: leaf n}

lemma leaf_len (n : ℕ) : (leaf n).length = n + 1 := by
  simp [leaf]

lemma leaf_antichain {n m : ℕ} (h : leaf n <+: leaf m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      obtain ⟨s, hs⟩ := h
      simp [leaf, List.replicate_succ] at hs
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨s, hs⟩ := h
      simp [leaf, List.replicate_succ] at hs
    | succ m =>
      apply congrArg Nat.succ
      apply ih
      obtain ⟨s, hs⟩ := h
      refine ⟨s, ?_⟩
      simpa [leaf, List.replicate_succ] using hs

lemma prefix_trans {u v w : List ℕ} (h : u <+: v) (h' : v <+: w) : u <+: w := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨s ++ t, by rw [← List.append_assoc, hs, ht]⟩

lemma prefix_len {u v : List ℕ} (h : u <+: v) : u.length ≤ v.length := by
  obtain ⟨s, hs⟩ := h
  have e := congrArg List.length hs
  simp only [List.length_append] at e
  omega

def L (n : ℕ) : tree := ⟨leaf n, ⟨n, [], by simp⟩⟩

lemma terminal (n : ℕ) (v : tree) (h : leaf n <+: v.val) : v.val.length = n + 1 := by
  obtain ⟨m, hm⟩ := v.property
  have e := leaf_antichain (prefix_trans h hm)
  subst m
  have h1 := prefix_len h
  have h2 := prefix_len hm
  rw [leaf_len] at h1 h2
  omega

def orb (G : Subgroup (Equiv.Perm ℕ)) (n x : ℕ) : Set ℕ :=
  {y | ∃ g ∈ G, (∀ i : ℕ, i < n → g i = i) ∧ g x = y}

lemma orb_self (G : Subgroup (Equiv.Perm ℕ)) (n x : ℕ) : x ∈ orb G n x := by
  refine ⟨1, G.one_mem, ?_, ?_⟩
  · intro i hi
    rfl
  · rfl

lemma orb_mono (G : Subgroup (Equiv.Perm ℕ)) {k l : ℕ} (hkl : k ≤ l) (x : ℕ) :
    orb G l x ⊆ orb G k x := by
  intro y hy
  obtain ⟨g, hg, hf, he⟩ := hy
  exact ⟨g, hg, fun i hi => hf i (lt_of_lt_of_le hi hkl), he⟩

lemma orb_nested (G : Subgroup (Equiv.Perm ℕ)) {k l x y : ℕ} (hkl : k ≤ l)
    (hx : x ∈ orb G k y) : orb G l x ⊆ orb G k y := by
  intro z hz
  obtain ⟨g, hg, hgf, hgz⟩ := hz
  obtain ⟨h, hh, hhf, hhx⟩ := hx
  refine ⟨g * h, G.mul_mem hg hh, ?_, ?_⟩
  · intro i hi
    change g (h i) = i
    rw [hhf i hi, hgf i (lt_of_lt_of_le hi hkl)]
  · change g (h y) = z
    rw [hhx, hgz]

lemma node_spec {G : Subgroup (Equiv.Perm ℕ)} (p : orbitNodes G) :
    p.val.2.Infinite ∧ ∃ x : ℕ, p.val.2 = orb G p.val.1 x := by
  exact p.property

lemma finite_step (G : Subgroup (Equiv.Perm ℕ)) (n x : ℕ)
    (hn : (orb G n n).Finite) (hx : (orb G (n + 1) x).Finite) :
    (orb G n x).Finite := by
  classical
  let C (a : ℕ) : Set ℕ := {b | ∃ g ∈ G, (∀ i : ℕ, i < n → g i = i) ∧ g n = a ∧ g x = b}
  have hC : ∀ a ∈ orb G n n, (C a).Finite := by
    intro a ha
    obtain ⟨g, hg, hgf, hga⟩ := ha
    apply (hx.image (fun z : ℕ => g z)).subset
    intro b hb
    change ∃ h ∈ G, (∀ i : ℕ, i < n → h i = i) ∧ h n = a ∧ h x = b at hb
    obtain ⟨h, hh, hhf, hha, hhb⟩ := hb
    refine ⟨g.symm (h x), ?_, ?_⟩
    · refine ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, ?_, ?_⟩
      · intro i hi
        change g.symm (h i) = i
        apply g.injective
        rw [g.apply_symm_apply]
        by_cases hi' : i < n
        · rw [hhf i hi', hgf i hi']
        · have ei : i = n := by omega
          subst i
          rw [hha, hga]
      · rfl
    · change g (g.symm (h x)) = b
      rw [g.apply_symm_apply, hhb]
  have hU : (⋃ a ∈ orb G n n, C a).Finite := hn.biUnion hC
  apply hU.subset
  intro b hb
  obtain ⟨g, hg, hgf, hgb⟩ := hb
  apply Set.mem_iUnion.mpr
  refine ⟨g n, ?_⟩
  apply Set.mem_iUnion.mpr
  exact ⟨⟨g, hg, hgf, rfl⟩, ⟨g, hg, hgf, rfl, hgb⟩⟩

end OMA61361

open OMA61361 OMA.S_mo_61361

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61361.main) := by
  classical
  intro h
  have hroot : [] ∈ tree := by
    exact ⟨0, leaf 0, by simp⟩
  have hclosed : ∀ u v : List ℕ, u <+: v → v ∈ tree → u ∈ tree := by
    intro u v huv hv
    obtain ⟨n, hvn⟩ := hv
    exact ⟨n, prefix_trans huv hvn⟩
  obtain ⟨G, f, _, hlev, hord⟩ := h tree hroot hclosed
  have levels (n : ℕ) : (f (L n)).val.1 = n + 1 := by
    exact (hlev (L n)).trans (leaf_len n)
  have nochild (n x : ℕ) (hx : x ∈ (f (L n)).val.2) : (orb G (n + 2) x).Finite := by
    by_contra hfin
    have hinf : (orb G (n + 2) x).Infinite := hfin
    obtain ⟨_, y, hy⟩ := node_spec (f (L n))
    rw [levels n] at hy
    have hsub : orb G (n + 2) x ⊆ (f (L n)).val.2 := by
      rw [hy] at hx ⊢
      exact orb_nested G (by omega) hx
    let p : orbitNodes G := ⟨(n + 2, orb G (n + 2) x), ⟨hinf, x, rfl⟩⟩
    let v : tree := f.symm p
    have he : f v = p := f.apply_symm_apply p
    have hpre : leaf n <+: v.val := by
      change (L n).val <+: v.val
      apply (hord (L n) v).2
      rw [he, levels n]
      exact ⟨by change n + 1 ≤ n + 2; omega, hsub⟩
    have hv := terminal n v hpre
    have hv' := hlev v
    rw [he] at hv'
    change n + 2 = v.val.length at hv'
    omega
  obtain ⟨hinf, _⟩ := node_spec (f (L 0))
  obtain ⟨j, hj, hjnot⟩ := hinf.exists_notMem_finset (Finset.range 2)
  have hj2 : 2 ≤ j := by
    rw [Finset.mem_range] at hjnot
    omega
  have hf2 : (orb G 2 j).Finite := nochild 0 j hj
  have hfj : (orb G j j).Finite := hf2.subset (orb_mono G hj2 j)
  let n := j - 1
  have hn : n + 1 = j := by dsimp [n]; omega
  have hn' : n + 2 = j + 1 := by omega
  obtain ⟨hi, x, he⟩ := node_spec (f (L n))
  rw [levels n, hn] at he
  have hx : x ∈ (f (L n)).val.2 := by
    rw [he]
    exact orb_self G j x
  have hfx := nochild n x hx
  rw [hn'] at hfx
  rw [he] at hi
  exact hi (finite_step G j x hfj hfx)
