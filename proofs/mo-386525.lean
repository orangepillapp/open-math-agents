import OMAStatements.S_mo_386525
import Mathlib

open Finset OMA.S_mo_386525

private lemma mem_weak {n k : ℕ} {f : Fin k → ℕ} :
    f ∈ weakCompositions n k ↔ ∑ i, f i = n := by
  simp [weakCompositions]

private lemma card_weak (n k : ℕ) :
    (weakCompositions n k).card = (k + n - 1).choose n := by
  classical
  let E : (Fin k →₀ ℕ) ≃ (Fin k → ℕ) := Finsupp.equivFunOnFinite
  have hcard (f : Fin k → ℕ) : (E.symm f).toMultiset.card = ∑ i, f i := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype]
    · rfl
    · intro _
      rfl
  let e : ↥(weakCompositions n k) ≃ Sym (Fin k) n :=
    { toFun := fun f => ⟨(E.symm f.val).toMultiset, (hcard f.val).trans (mem_weak.mp f.property)⟩
      invFun := fun s => ⟨E (Multiset.toFinsupp s.val), mem_weak.mpr (by
        rw [← hcard]
        simp [Multiset.toFinsupp_toMultiset, s.property])⟩
      left_inv := by
        intro f
        apply Subtype.ext
        change E ((E.symm f.val).toMultiset.toFinsupp) = f.val
        rw [Finsupp.toMultiset_toFinsupp, Equiv.apply_symm_apply]
      right_inv := by
        intro s
        apply Subtype.ext
        change (E.symm (E s.val.toFinsupp)).toMultiset = s.val
        rw [Equiv.symm_apply_apply, Multiset.toFinsupp_toMultiset] }
  simpa [Fintype.card_coe, Sym.card_sym_eq_choose] using Fintype.card_congr e

private lemma card_fiber (n k a : ℕ) (ha : a ≤ n) (i : Fin (k + 2)) :
    ((weakCompositions n (k + 2)).filter (fun f => f i = a)).card =
      (n - a + k).choose (n - a) := by
  let e : ↥((weakCompositions n (k + 2)).filter (fun f => f i = a)) ≃
      ↥(weakCompositions (n - a) (k + 1)) :=
    { toFun := fun f => ⟨i.removeNth f.val, mem_weak.mpr (by
        obtain ⟨htot, hi⟩ := mem_filter.mp f.property
        have h := mem_weak.mp htot
        rw [Fin.sum_univ_succAbove _ i, hi] at h
        simp only [Fin.removeNth_apply]
        omega)⟩
      invFun := fun f => ⟨i.insertNth a f.val, mem_filter.mpr ⟨mem_weak.mpr (by
        rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove]
        have h := mem_weak.mp f.property
        omega), Fin.insertNth_apply_same _ _ _⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        change i.insertNth a (i.removeNth f.val) = f.val
        calc
          _ = i.insertNth (f.val i) (i.removeNth f.val) :=
            congrArg (fun z => i.insertNth z (i.removeNth f.val)) (mem_filter.mp f.property).2.symm
          _ = f.val := Fin.insertNth_self_removeNth _ _
      right_inv := by
        intro f
        apply Subtype.ext
        funext j
        change Fin.insertNth (α := fun _ => ℕ) i a f.val (i.succAbove j) = f.val j
        exact Fin.insertNth_apply_succAbove _ _ _ _ }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, card_weak]
  congr 1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_386525.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · unfold multinomialProduct
    apply prod_eq_one
    intro f _
    simp [Nat.multinomial]
  · unfold multinomialProduct
    apply prod_eq_one
    intro f _
    simp only [Nat.multinomial, Fin.sum_univ_one, Fin.prod_univ_one]
    exact Nat.div_self (Nat.factorial_pos _)
  · intro k
    let W := weakCompositions n (k + 2)
    let d := ∏ a ∈ range (n + 1), a.factorial ^ ((n - a + k).choose (n - a))
    have hfib (i : Fin (k + 2)) : (∏ f ∈ W, (f i).factorial) = d := by
      have hm (f : Fin (k + 2) → ℕ) (hf : f ∈ W) : f i ∈ range (n + 1) := by
        have h : f i ≤ ∑ j, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [mem_weak.mp hf] at h
        exact mem_range.mpr (Nat.lt_succ_iff.mpr h)
      rw [← prod_fiberwise_of_maps_to' hm Nat.factorial]
      unfold d
      apply prod_congr rfl
      intro a ha
      rw [prod_const, card_fiber n k a (Nat.lt_succ_iff.mp (mem_range.mp ha)) i]
    have hden : (∏ f ∈ W, ∏ i, (f i).factorial) = d ^ (k + 2) := by
      rw [prod_comm]
      simp [hfib]
    have hprod : d ^ (k + 2) * multinomialProduct n (k + 2) =
        n.factorial ^ ((n + k + 1).choose n) := by
      rw [← hden]
      change (∏ f ∈ W, ∏ i, (f i).factorial) * (∏ f ∈ W, Nat.multinomial univ f) = _
      rw [← prod_mul_distrib]
      calc
        _ = ∏ _f ∈ W, n.factorial := by
          apply prod_congr rfl
          intro f hf
          simpa [mem_weak.mp hf] using Nat.multinomial_spec univ f
        _ = _ := by
          rw [prod_const]
          congr 1
          change (weakCompositions n (k + 2)).card = _
          rw [card_weak]
          congr 1
          omega
    have hpos : 0 < d ^ (k + 2) := by
      apply pow_pos
      exact prod_pos (fun _ _ => pow_pos (Nat.factorial_pos _) _)
    change multinomialProduct n (k + 2) = _ / d ^ (k + 2)
    rw [← hprod, Nat.mul_div_cancel_left _ hpos]
