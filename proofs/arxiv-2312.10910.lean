import OMAStatements.S_arxiv_2312_10910
import Mathlib

-- Problem: lower bound h^(k-1) ≤ k! · a_k for the k-th positive element of a B_h-set
-- containing 0, in particular of the greedy B_h-set (arXiv 2312.10910).
-- Upstream: statements/arxiv-2312.10910.lean (declaration OMA.S_arxiv_2312_10910.main)
-- Credit: @marcusbuffett
-- Proof: the C(h+k, k) multisets of h indices from {0, …, k} give, through a, multisets of
-- h elements of A with pairwise distinct sums (B_h property and injectivity of a), all in
-- [0, h · a k]. Hence C(h+k, k) ≤ h · a k + 1, and k! · C(h+k, k) = (h+1)⋯(h+k) ≥ h^k + k!.

namespace OMA.P_arxiv_2312_10910

open OMA.S_arxiv_2312_10910

lemma fact_choose (h : ℕ) : ∀ k, 1 ≤ k → h ^ k + k.factorial ≤ k.factorial * (h + k).choose k
  | 0, hk => absurd hk (by norm_num)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := fact_choose h (k + 1) (by omega)
    have hrec : (h + (k + 1) + 1) * (h + (k + 1)).choose (k + 1) =
        (h + (k + 1) + 1).choose (k + 1 + 1) * (k + 1 + 1) :=
      Nat.add_one_mul_choose_eq _ _
    rw [show h + (k + 2) = h + (k + 1) + 1 by ring, Nat.factorial_succ (k + 1)]
    have e : (k + 1 + 1) * (k + 1).factorial * (h + (k + 1) + 1).choose (k + 1 + 1) =
        (k + 1).factorial * ((h + (k + 1) + 1) * (h + (k + 1)).choose (k + 1)) := by
      rw [hrec]; ring
    rw [e]
    have hf : 1 ≤ (k + 1).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc h ^ (k + 2) + (k + 1 + 1) * (k + 1).factorial
        ≤ (h ^ (k + 1) + (k + 1).factorial) * (h + (k + 1) + 1) := by
          have e2 : (h ^ (k + 1) + (k + 1).factorial) * (h + (k + 1) + 1) =
              h ^ (k + 1) * h + (h ^ (k + 1) * (k + 1 + 1) + (k + 1).factorial * h) +
                (k + 1 + 1) * (k + 1).factorial := by ring
          rw [e2, pow_succ]
          exact Nat.add_le_add_right (Nat.le_add_right _ _) _
      _ ≤ ((k + 1).factorial * (h + (k + 1)).choose (k + 1)) * (h + (k + 1) + 1) :=
          Nat.mul_le_mul_right _ ih
      _ = (k + 1).factorial * ((h + (k + 1) + 1) * (h + (k + 1)).choose (k + 1)) := by ring

theorem main' (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (A : Set ℕ) (hA : IsBhSet h A)
    (a : ℕ → ℕ) (ha : StrictMono a) (_ha0 : a 0 = 0) (hmem : ∀ i ≤ k, a i ∈ A) :
    h ^ (k - 1) ≤ k.factorial * a k := by
  classical
  let g : Fin (k + 1) → ℕ := fun i => a i.val
  let f : Sym (Fin (k + 1)) h → ℕ := fun s => (Multiset.map g s.1).sum
  have hval : Function.Injective g := ha.injective.comp Fin.val_injective
  have hmemg : ∀ s : Sym (Fin (k + 1)) h, ∀ x ∈ Multiset.map g s.1, x ∈ A := by
    intro s x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
    exact hmem i.val (by have := i.isLt; omega)
  have hcardg : ∀ s : Sym (Fin (k + 1)) h, Multiset.card (Multiset.map g s.1) = h := by
    intro s; rw [Multiset.card_map]; exact s.2
  have hinj : Set.InjOn f (Finset.univ : Finset (Sym (Fin (k + 1)) h)) := by
    intro s _ t _ hst
    have hmap : Multiset.map g s.1 = Multiset.map g t.1 :=
      hA _ _ (hcardg s) (hcardg t) (hmemg s) (hmemg t) hst
    exact Subtype.ext (Multiset.map_injective hval hmap)
  have hrange : ∀ s ∈ (Finset.univ : Finset (Sym (Fin (k + 1)) h)),
      f s ∈ Finset.range (h * a k + 1) := by
    intro s _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : ∀ x ∈ Multiset.map g s.1, x ≤ a k := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
      exact ha.monotone (by have := i.isLt; omega)
    have := Multiset.sum_le_card_nsmul _ _ hle
    rw [hcardg s, smul_eq_mul] at this
    exact this
  have hcard := Finset.card_le_card_of_injOn f hrange hinj
  rw [Finset.card_range, Finset.card_univ, Sym.card_sym_fin_eq_multichoose,
    Nat.multichoose_eq, show k + 1 + h - 1 = h + k by omega,
    show (h + k).choose h = (h + k).choose k from Nat.choose_symm_add] at hcard
  have key := fact_choose h k hk
  have h1 : h ^ k ≤ k.factorial * (h * a k) := by
    have : k.factorial * (h + k).choose k ≤ k.factorial * (h * a k + 1) :=
      Nat.mul_le_mul_left _ hcard
    rw [mul_add, mul_one] at this
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, show (j + 1).factorial * (h * a (j + 1)) =
    ((j + 1).factorial * a (j + 1)) * h by ring] at h1
  simpa using Nat.le_of_mul_le_mul_right h1 (by omega)

end OMA.P_arxiv_2312_10910

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_10910.main := by
  intro h k hh hk A hA a ha ha0 hmem
  exact OMA.P_arxiv_2312_10910.main' h k hh hk A hA a ha ha0 hmem
