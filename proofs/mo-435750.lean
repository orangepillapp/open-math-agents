import OMAStatements.S_mo_435750
import Mathlib

open scoped BigOperators

namespace OMA

private theorem sumTranslate {p : ℕ} (c : ZMod p) (m : Multiset (ZMod p)) :
    (m.map (fun x => x + c)).sum = m.sum + (m.card : ZMod p) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    ring

-- Translating every entry adds k*c to the sum. For 0 < k < p this permits every shift.
private def translateSumFiber {p k : ℕ} [Fact p.Prime] (hk : (k : ZMod p) ≠ 0)
    (s t : ZMod p) :
    {m : Sym (ZMod p) k // m.val.sum = s} ≃ {m : Sym (ZMod p) k // m.val.sum = t} := by
  let c := (t - s) / (k : ZMod p)
  have hc : (k : ZMod p) * c = t - s := by
    dsimp [c]
    field_simp
  refine {
    toFun := fun m => ⟨m.val.map (fun x => x + c), ?_⟩
    invFun := fun m => ⟨m.val.map (fun x => x + (-c)), ?_⟩
    left_inv := fun m => ?_
    right_inv := fun m => ?_
  }
  · change (m.val.val.map (fun x => x + c)).sum = t
    rw [sumTranslate, m.val.prop, m.prop, hc]
    ring
  · change (m.val.val.map (fun x => x + (-c))).sum = s
    rw [sumTranslate, m.val.prop, m.prop, mul_neg, hc]
    ring
  · apply Subtype.ext
    change (m.val.map (fun x => x + c)).map (fun x => x + (-c)) = m.val
    rw [Sym.map_map]
    simp [add_assoc]
  · apply Subtype.ext
    change (m.val.map (fun x => x + (-c))).map (fun x => x + c) = m.val
    rw [Sym.map_map]
    simp [add_assoc]

-- Requiring each member of T once leaves a free multiset of size k - |T|.
private def removeRequired {p k : ℕ} (T : Finset (ZMod p))
    (hT : T.card ≤ k) (s : ZMod p) :
    {m : Sym (ZMod p) k // T.val ≤ m.val ∧ m.val.sum = s} ≃
      {m : Sym (ZMod p) (k - T.card) // m.val.sum = s - T.val.sum} where
  toFun m := ⟨⟨m.val.val - T.val, by rw [Multiset.card_sub m.prop.1, m.val.prop, Finset.card_def]⟩, by
    have h := congrArg Multiset.sum (Multiset.sub_add_cancel m.prop.1)
    rw [Multiset.sum_add, m.prop.2] at h
    exact eq_sub_of_add_eq h⟩
  invFun m := ⟨⟨m.val.val + T.val, by
      rw [Multiset.card_add, m.val.prop, ← Finset.card_def, Nat.sub_add_cancel hT]⟩,
    Multiset.le_add_left _ _, by rw [Multiset.sum_add, m.prop, sub_add_cancel]⟩
  left_inv m := Subtype.ext (Sym.ext (Multiset.sub_add_cancel m.prop.1))
  right_inv m := Subtype.ext (Sym.ext Multiset.add_sub_cancel_right)

private theorem allRequiredCard {p k : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p)) (hT : T.card < k) (hk : k < p) (s t : ZMod p) :
    Nat.card {m : Sym (ZMod p) k // T.val ≤ m.val ∧ m.val.sum = s} =
      Nat.card {m : Sym (ZMod p) k // T.val ≤ m.val ∧ m.val.sum = t} := by
  have hn : ((k - T.card : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact (not_le_of_gt (by omega : k - T.card < p)) (Nat.le_of_dvd (by omega) hd)
  exact Nat.card_congr ((removeRequired T hT.le s).trans
    ((translateSumFiber hn _ _).trans (removeRequired T hT.le t).symm))

private theorem symCard {p k : ℕ} (A : Finset (ZMod p)) :
    (A.sym k).card = (k + A.card - 1).choose k := by
  have hmap : ((Finset.univ : Finset A).map (Function.Embedding.subtype _)) = A := by
    rw [Finset.univ_eq_attach, Finset.attach_map_val]
  conv_lhs => rw [← hmap, Finset.sym_map, Finset.card_map, Finset.sym_univ, Finset.card_univ]
  rw [Sym.card_sym_eq_choose, Fintype.card_coe, Nat.add_comm]

private theorem sameCount {p k : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (ha : p - A.card < k) (hk : k < p) (s t : ZMod p) :
    ((A.sym k).filter (fun m => m.val.sum = s)).card =
      ((A.sym k).filter (fun m => m.val.sum = t)).card := by
  classical
  let B := Aᶜ
  let G (x : ZMod p) : Finset (Sym (ZMod p) k) := Finset.univ.filter (fun m => x ∈ m)
  have hmem {U : Finset (ZMod p)} {H : ZMod p → Finset (Sym (ZMod p) k)}
      {m : Sym (ZMod p) k} : m ∈ U.inf H ↔ ∀ x ∈ U, m ∈ H x := by
    simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]
  have hsupport : B.inf (fun b => (G b)ᶜ) = A.sym k := by
    ext m
    simp only [hmem, Finset.mem_compl, G, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sym_iff]
    constructor
    · intro hm x hx
      by_contra hn
      exact hm x hn hx
    · exact fun hm x hx hxm => hx (hm x hxm)
  have hexpr (u : ZMod p) :
      (((A.sym k).filter (fun m => m.val.sum = u)).card : ℤ) =
        ∑ T ∈ B.powerset, (-1 : ℤ) ^ T.card •
          (((T.inf G).filter (fun m => m.val.sum = u)).card : ℤ) := by
    simp only [Finset.natCast_card_filter, ← hsupport]
    exact Finset.inclusion_exclusion_sum_inf_compl B G _
  have hcard (T : Finset (ZMod p)) (u : ZMod p) :
      ((T.inf G).filter (fun m => m.val.sum = u)).card =
        Nat.card {m : Sym (ZMod p) k // T.val ≤ m.val ∧ m.val.sum = u} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro m
    simp only [Finset.mem_filter, hmem, G, Finset.mem_univ, true_and,
      Multiset.le_iff_subset T.nodup]
    rfl
  have hcB : B.card = p - A.card := by
    rw [Finset.card_compl, ZMod.card]
  have h : (((A.sym k).filter (fun m => m.val.sum = s)).card : ℤ) =
      (((A.sym k).filter (fun m => m.val.sum = t)).card : ℤ) := by
    rw [hexpr, hexpr]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hcard, hcard, allRequiredCard T _ hk]
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hT)) (hcB ▸ ha)
  exact_mod_cast h

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_435750.main := by
  intro p hp A k ha hk s
  have hf := Finset.card_eq_sum_card_fiberwise
    (f := fun m : Sym (ZMod p) k => m.val.sum) (s := A.sym k)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hsum : (A.sym k).card = p * ((A.sym k).filter (fun m => m.val.sum = s)).card := by
    rw [hf]
    simp_rw [OMA.sameCount A ha hk _ s]
    simp [ZMod.card]
  exact hsum.symm.trans (OMA.symCard A)
