import OMAStatements.S_arxiv_2603_15830

/-!
# Proof for arxiv-2603.15830 (subset sums modulo n, coprime case)

Rotate {1, ..., n} by g(x) = x + 1 for x < n and g(n) = 1. On a k-element subset this is a
bijection onto another k-element subset, and it adds k to the element sum modulo n. So the
class of subsets with sum a (in ZMod n) has as many elements as the class with sum a + k, hence
as the class with sum a + t k for every t. As k is a unit modulo n, every residue has the form
a + t k, so all n classes have the same size, and together they hold all C(n, k) subsets.
-/

namespace OMA.P_arxiv_2603_15830

open Finset

/-- rotation of {1, ..., n} -/
def g (n x : ℕ) : ℕ := if x = n then 1 else x + 1

/-- inverse rotation -/
def h (n x : ℕ) : ℕ := if x = 1 then n else x - 1

lemma g_mem {n x : ℕ} (hx : x ∈ Icc 1 n) : g n x ∈ Icc 1 n := by
  rw [mem_Icc] at hx ⊢
  unfold g
  split_ifs <;> omega

lemma h_mem {n x : ℕ} (hx : x ∈ Icc 1 n) : h n x ∈ Icc 1 n := by
  rw [mem_Icc] at hx ⊢
  unfold h
  split_ifs <;> omega

lemma h_g {n x : ℕ} (hx : x ∈ Icc 1 n) : h n (g n x) = x := by
  rw [mem_Icc] at hx
  unfold g h
  split_ifs <;> omega

lemma g_h {n x : ℕ} (hx : x ∈ Icc 1 n) : g n (h n x) = x := by
  rw [mem_Icc] at hx
  unfold g h
  split_ifs <;> omega

lemma g_cast (n x : ℕ) : ((g n x : ℕ) : ZMod n) = (x : ZMod n) + 1 := by
  unfold g
  split_ifs with hx
  · subst hx
    simp
  · push_cast
    ring

lemma image_h_image_g {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (S.image (g n)).image (h n) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  apply image_congr
  intro x hx
  exact h_g (hS hx)

lemma image_g_image_h {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (S.image (h n)).image (g n) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  apply image_congr
  intro x hx
  exact g_h (hS hx)

lemma injOn_g {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) : Set.InjOn (g n) S := by
  intro x hx y hy hxy
  have := congrArg (h n) hxy
  rwa [h_g (hS hx), h_g (hS hy)] at this

lemma injOn_h {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) : Set.InjOn (h n) S := by
  intro x hx y hy hxy
  have := congrArg (g n) hxy
  rwa [g_h (hS hx), g_h (hS hy)] at this

lemma image_g_subset {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) : S.image (g n) ⊆ Icc 1 n := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact g_mem (hS hx)

lemma image_h_subset {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) : S.image (h n) ⊆ Icc 1 n := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact h_mem (hS hx)

lemma sum_image_g {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (((S.image (g n)).sum id : ℕ) : ZMod n) = ((S.sum id : ℕ) : ZMod n) + S.card := by
  rw [sum_image (injOn_g hS)]
  push_cast
  simp only [id, g_cast]
  rw [sum_add_distrib]
  simp

/-- the subsets in a residue class -/
def cls (n k : ℕ) (a : ZMod n) : Finset (Finset ℕ) :=
  ((Icc 1 n).powersetCard k).filter (fun S => ((S.sum id : ℕ) : ZMod n) = a)

lemma cls_step (n k : ℕ) (a : ZMod n) : (cls n k a).card = (cls n k (a + k)).card := by
  apply card_nbij' (fun S => S.image (g n)) (fun S => S.image (h n))
  · intro S hS
    simp only [cls, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hS
    refine ⟨⟨image_g_subset hsub, ?_⟩, ?_⟩
    · rw [card_image_of_injOn (injOn_g hsub), hcard]
    · rw [sum_image_g hsub, hsum, hcard]
  · intro T hT
    simp only [cls, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hT ⊢
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hT
    have hsub' := image_h_subset hsub
    have hc : (T.image (h n)).card = k := by
      rw [card_image_of_injOn (injOn_h hsub), hcard]
    refine ⟨⟨hsub', hc⟩, ?_⟩
    have e := sum_image_g hsub'
    rw [image_g_image_h hsub, hsum, hc] at e
    have : ((((T.image (h n)).sum id : ℕ)) : ZMod n) = a := by
      have := congrArg (fun z => z - (k : ZMod n)) e
      simp only [add_sub_cancel_right] at this
      exact this.symm
    exact this
  · intro S hS
    simp only [cls, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hS
    exact image_h_image_g hS.1.1
  · intro T hT
    simp only [cls, coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hT
    exact image_g_image_h hT.1.1

lemma cls_iter (n k : ℕ) (a : ZMod n) (t : ℕ) :
    (cls n k a).card = (cls n k (a + (t : ZMod n) * k)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih, cls_step]
    congr 2
    push_cast
    ring

lemma cls_const (n k : ℕ) (hn : 0 < n) (hk : Nat.Coprime k n) (b : ZMod n) :
    (cls n k b).card = (cls n k 0).card := by
  haveI : NeZero n := ⟨by omega⟩
  have hu : (k : ZMod n) * (k : ZMod n)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one k hk
  have := cls_iter n k 0 ((b * (k : ZMod n)⁻¹).val)
  rw [this]
  congr 2
  rw [ZMod.natCast_zmod_val, zero_add, mul_assoc, mul_comm _ (k : ZMod n), hu, mul_one]

lemma total (n k : ℕ) [NeZero n] :
    ∑ b : ZMod n, (cls n k b).card = n.choose k := by
  have := card_eq_sum_card_fiberwise (s := (Icc 1 n).powersetCard k) (t := (univ : Finset (ZMod n)))
    (f := fun S => ((S.sum id : ℕ) : ZMod n)) (fun _ _ => mem_univ _)
  rw [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  rw [this]
  rfl

theorem mainthm : ∀ n k r : ℕ, 0 < n → Nat.Coprime n k →
    n * (((Finset.Icc 1 n).powersetCard k).filter
        (fun S => S.sum id ≡ r [MOD n])).card = n.choose k := by
  intro n k r hn hnk
  haveI : NeZero n := ⟨by omega⟩
  have hf : ((Finset.Icc 1 n).powersetCard k).filter (fun S => S.sum id ≡ r [MOD n]) =
      cls n k (r : ZMod n) := by
    unfold cls
    apply filter_congr
    intro S _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).symm
  rw [hf, cls_const n k hn hnk.symm, ← total n k]
  simp_rw [cls_const n k hn hnk.symm]
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

private lemma main_proof : type_of% @OMA.S_arxiv_2603_15830.main := mainthm

end OMA.P_arxiv_2603_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_15830.main :=
  OMA.P_arxiv_2603_15830.main_proof
