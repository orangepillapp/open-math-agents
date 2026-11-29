import OMAStatements.S_oeis_a052870
import Mathlib

/-!
# Proof of oeis-a052870 (Manyama product and exponential for the set grammar)

We prove existence and uniqueness of the weight function `m` satisfying `grammar m` by
well-founded recursion using `(Nat.unpair b).2 < t` for set bits `b` of `t`. We then establish
a bijection between branches of weight `n` and objects `v` with `m v < n`, showing that
`differences m n` counts objects of weight `n`. Expanding `partialProduct m N` via
`Finset.prod_one_add` yields `series m` up to degree `N`, while rewriting `(1 + X^w)^c` as
`subst (c • subst (X^w) (log ℚ)) (exp ℚ)` and matching terms with `partialLog m N` via divisor
involution establishes `series m = subst (logArgument m) (exp ℚ)`.
-/

namespace OMA.OeisA052870Proof

open OMA.S_oeis_a052870 PowerSeries Finset
open scoped PowerSeries

noncomputable section

private def weight (m : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Nat.unpair b).1 + 1 + m (Nat.unpair b).2

private lemma one_le_weight (m : ℕ → ℕ) (b : ℕ) : 1 ≤ weight m b := by
  unfold weight
  omega

private lemma mem_equivBitIndices_iff {b t : ℕ} :
    b ∈ Finset.equivBitIndices t ↔ b ∈ t.bitIndices := by
  simp [Finset.equivBitIndices]

private lemma unpair_right_lt_of_mem_equivBitIndices {t b : ℕ}
    (hb : b ∈ Finset.equivBitIndices t) : (Nat.unpair b).2 < t := by
  have hb' : b ∈ t.bitIndices := mem_equivBitIndices_iff.mp hb
  exact lt_of_le_of_lt (Nat.unpair_right_le b)
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hb'))

private def m₀ : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t f =>
    ∑ b ∈ (Finset.equivBitIndices t).attach,
      ((Nat.unpair b.1).1 + 1 + f (Nat.unpair b.1).2 (unpair_right_lt_of_mem_equivBitIndices b.2))

private lemma grammar_m₀ : grammar m₀ := by
  intro t
  conv_lhs => rw [m₀, WellFounded.fix_eq]
  exact Finset.sum_attach (Finset.equivBitIndices t)
    (fun b => (Nat.unpair b).1 + 1 + m₀ (Nat.unpair b).2)

private lemma grammar_unique {m₁ m₂ : ℕ → ℕ} (h₁ : grammar m₁) (h₂ : grammar m₂) : m₁ = m₂ := by
  funext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [h₁ t, h₂ t]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ih _ (unpair_right_lt_of_mem_equivBitIndices hb)]

private lemma existsUnique_grammar : ∃! m, grammar m :=
  ⟨m₀, grammar_m₀, fun _ hm => grammar_unique hm grammar_m₀⟩

private lemma grammar_zero {m : ℕ → ℕ} (hm : grammar m) : m 0 = 0 := by
  rw [hm 0]
  simp [Finset.equivBitIndices]

private lemma grammar_pos_of_ne_zero {m : ℕ → ℕ} (hm : grammar m) {t : ℕ} (ht : t ≠ 0) :
    1 ≤ m t := by
  have hne : (Finset.equivBitIndices t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply ht
    have hsum : ∑ i ∈ Finset.equivBitIndices t, 2 ^ i = t :=
      Finset.equivBitIndices.left_inv t
    rw [h, Finset.sum_empty] at hsum
    exact hsum.symm
  obtain ⟨b, hb⟩ := hne
  rw [hm t]
  exact le_trans (one_le_weight m b)
    (Finset.single_le_sum (fun x _ => Nat.zero_le _) hb)

private lemma finite_m_le {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) : Set.Finite {t : ℕ | m t ≤ n} := by
  induction n with
  | zero =>
    refine (Set.finite_singleton 0).subset fun t ht => ?_
    by_contra ht0
    have h1 := grammar_pos_of_ne_zero hm ht0
    have ht' : m t ≤ 0 := ht
    omega
  | succ n ih =>
    let S : Finset ℕ := ih.toFinset
    let B : Finset ℕ := ((Finset.range (n + 1)) ×ˢ S).image (fun p => Nat.pair p.1 p.2)
    let T : Finset ℕ := B.powerset.image (Finset.equivBitIndices.symm)
    refine T.finite_toSet.subset fun t ht => ?_
    have ht' : m t ≤ n + 1 := ht
    have hsub : Finset.equivBitIndices t ⊆ B := by
      intro b hb
      have hle : weight m b ≤ n + 1 := by
        have hle' : weight m b ≤ m t := by
          rw [hm t]
          exact Finset.single_le_sum (fun x _ => Nat.zero_le _) hb
        exact le_trans hle' ht'
      have h1 : (Nat.unpair b).1 ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]
        unfold weight at hle
        omega
      have h2 : (Nat.unpair b).2 ∈ S := by
        rw [Set.Finite.mem_toFinset]
        show m (Nat.unpair b).2 ≤ n
        unfold weight at hle
        omega
      simp only [B, Finset.mem_image, Finset.mem_product, Prod.exists]
      exact ⟨(Nat.unpair b).1, (Nat.unpair b).2, ⟨h1, h2⟩, Nat.pair_unpair b⟩
    simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_powerset]
    exact ⟨Finset.equivBitIndices t, hsub, Finset.equivBitIndices.symm_apply_apply t⟩

private def objFinset (m : ℕ → ℕ) (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (finite_m_le hm n).toFinset.filter fun t => m t = n

private lemma mem_objFinset {m : ℕ → ℕ} {hm : grammar m} {n t : ℕ} :
    t ∈ objFinset m hm n ↔ m t = n := by
  simp only [objFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

private def objLtFinset (m : ℕ → ℕ) (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (finite_m_le hm n).toFinset.filter fun t => m t < n

private lemma mem_objLtFinset {m : ℕ → ℕ} {hm : grammar m} {n t : ℕ} :
    t ∈ objLtFinset m hm n ↔ m t < n := by
  simp only [objLtFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩

private def branchFinset (m : ℕ → ℕ) (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (objLtFinset m hm n).image (fun v => Nat.pair (n - 1 - m v) v)

private lemma mem_branchFinset {m : ℕ → ℕ} {hm : grammar m} {n b : ℕ} :
    b ∈ branchFinset m hm n ↔ weight m b = n := by
  simp only [branchFinset, Finset.mem_image, mem_objLtFinset, weight]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Nat.unpair_pair]
    omega
  · intro hb
    refine ⟨(Nat.unpair b).2, by omega, ?_⟩
    have h1 : n - 1 - m (Nat.unpair b).2 = (Nat.unpair b).1 := by omega
    rw [h1, Nat.pair_unpair]

private lemma card_branchFinset {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    (branchFinset m hm n).card = (objLtFinset m hm n).card := by
  refine Finset.card_image_of_injOn fun v₁ _ v₂ _ h => ?_
  have := congrArg (fun x => (Nat.unpair x).2) h
  simpa [Nat.unpair_pair] using this

private lemma branches_eq_card_branchFinset {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = (branchFinset m hm n).card := by
  unfold branches
  have heq : {b : ℕ // (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 = n} ≃
      {b : ℕ // b ∈ branchFinset m hm n} :=
    { toFun := fun ⟨b, hb⟩ => ⟨b, mem_branchFinset.mpr hb⟩
      invFun := fun ⟨b, hb⟩ => ⟨b, mem_branchFinset.mp hb⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma branches_eq_card_objLt {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = (objLtFinset m hm n).card := by
  rw [branches_eq_card_branchFinset hm n, card_branchFinset]

private lemma branches_zero {m : ℕ → ℕ} (hm : grammar m) : branches m 0 = 0 := by
  rw [branches_eq_card_objLt hm 0]
  have h : objLtFinset m hm 0 = ∅ := by
    ext t
    simp [mem_objLtFinset]
  rw [h, Finset.card_empty]

private lemma branches_succ {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m (n + 1) = branches m n + (objFinset m hm n).card := by
  rw [branches_eq_card_objLt hm (n + 1), branches_eq_card_objLt hm n]
  have hunion : objLtFinset m hm (n + 1) = objLtFinset m hm n ∪ objFinset m hm n := by
    ext t
    simp only [Finset.mem_union, mem_objLtFinset, mem_objFinset]
    omega
  have hdisj : Disjoint (objLtFinset m hm n) (objFinset m hm n) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [mem_objLtFinset] at ht1
    rw [mem_objFinset] at ht2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma differences_eq_card_obj {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    differences m n = (objFinset m hm n).card := by
  unfold differences
  rw [branches_succ hm n]
  omega

private lemma sum_differences_eq_branches {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    ∑ k ∈ Finset.range N, differences m k = branches m N := by
  induction N with
  | zero => simp [branches_zero hm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, branches_succ hm N, differences_eq_card_obj hm N]

private def branchUpTo (m : ℕ → ℕ) (hm : grammar m) (N : ℕ) : Finset ℕ :=
  (Finset.range N).biUnion fun d => branchFinset m hm (d + 1)

private lemma mem_branchUpTo {m : ℕ → ℕ} {hm : grammar m} {N b : ℕ} :
    b ∈ branchUpTo m hm N ↔ 1 ≤ weight m b ∧ weight m b ≤ N := by
  simp only [branchUpTo, Finset.mem_biUnion, Finset.mem_range, mem_branchFinset]
  constructor
  · rintro ⟨d, hd, h⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨weight m b - 1, by omega, by omega⟩

private lemma prod_const_pow_sum {R : Type*} [CommMonoid R] {ι : Type*} (s : Finset ι)
    (a : R) (f : ι → ℕ) : ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]

private lemma partialProduct_eq_prod_branchUpTo {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    partialProduct m N = ∏ b ∈ branchUpTo m hm N, (1 + X ^ weight m b) := by
  unfold partialProduct
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) fun d => branchFinset m hm (d + 1) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [mem_branchFinset] at hb₁ hb₂
    omega
  have hprod : ∏ b ∈ branchUpTo m hm N, ((1 : ℚ⟦X⟧) + X ^ weight m b) =
      ∏ d ∈ Finset.range N, ∏ b ∈ branchFinset m hm (d + 1), ((1 : ℚ⟦X⟧) + X ^ weight m b) := by
    unfold branchUpTo
    exact Finset.prod_biUnion hdisj
  rw [hprod]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [prod_const_pow_sum, sum_differences_eq_branches hm (d + 1), branches_eq_card_branchFinset hm (d + 1)]
  have hcongr : ∏ b ∈ branchFinset m hm (d + 1), (1 + (X : ℚ⟦X⟧) ^ weight m b) =
      ∏ _ ∈ branchFinset m hm (d + 1), (1 + (X : ℚ⟦X⟧) ^ (d + 1)) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [mem_branchFinset.mp hb]
  rw [hcongr, Finset.prod_const]

private lemma coeff_partialProduct_eq_series {m : ℕ → ℕ} (hm : grammar m) {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialProduct m N) = coeff n (series m) := by
  rw [partialProduct_eq_prod_branchUpTo hm N, Finset.prod_one_add]
  have hpow : ∑ s ∈ (branchUpTo m hm N).powerset, ∏ b ∈ s, (X : ℚ⟦X⟧) ^ weight m b =
      ∑ s ∈ (branchUpTo m hm N).powerset, (X : ℚ⟦X⟧) ^ (∑ b ∈ s, weight m b) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    exact prod_const_pow_sum s (X : ℚ⟦X⟧) (weight m)
  rw [hpow, map_sum]
  have hsum : ∑ s ∈ (branchUpTo m hm N).powerset, coeff n ((X : ℚ⟦X⟧) ^ (∑ b ∈ s, weight m b)) =
      ∑ s ∈ (branchUpTo m hm N).powerset, if ∑ b ∈ s, weight m b = n then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_X_pow]
    simp [eq_comm]
  rw [hsum, Finset.sum_boole]
  have hbij : ((branchUpTo m hm N).powerset.filter fun s => ∑ b ∈ s, weight m b = n).card =
      (objFinset m hm n).card := by
    refine Finset.card_nbij' (fun s => Finset.equivBitIndices.symm s)
        (fun t => Finset.equivBitIndices t) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
      rw [mem_objFinset, hm]
      simpa [weight] using hs.2
    · intro t ht
      simp only [Finset.mem_coe, mem_objFinset, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
      have hsum : ∑ b ∈ Finset.equivBitIndices t, weight m b = n := by
        simpa [weight, hm t] using ht
      refine ⟨fun b hb => mem_branchUpTo.mpr ⟨one_le_weight m b, ?_⟩, hsum⟩
      have hle : weight m b ≤ ∑ c ∈ Finset.equivBitIndices t, weight m c :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
      omega
    · intro s _
      exact Finset.equivBitIndices.apply_symm_apply s
    · intro t _
      exact Finset.equivBitIndices.symm_apply_apply t
  rw [hbij]
  unfold series
  rw [coeff_mk, differences_eq_card_obj hm n]

private lemma coeff_partialLog_eq_logArgument {m : ℕ → ℕ} {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialLog m N) = coeff n (logArgument m) := by
  unfold logArgument
  rw [coeff_mk]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold partialLog
  rw [Finset.sum_range_add, map_add, add_eq_left, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmul : C ((-1 : ℚ) ^ (n + i + 1 + 1) / ((n + i + 1 : ℕ) : ℚ)) *
      subst (X ^ (n + i + 1)) (series m) * X ^ (n + i + 1) * (1 - X ^ (n + i + 1))⁻¹ =
      X ^ (n + i + 1) * (C ((-1 : ℚ) ^ (n + i + 1 + 1) / ((n + i + 1 : ℕ) : ℚ)) *
        subst (X ^ (n + i + 1)) (series m) * (1 - X ^ (n + i + 1))⁻¹) := by
    ring
  rw [hmul, coeff_X_pow_mul', if_neg (by omega)]

private lemma constantCoeff_subst_of_zero {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (subst f g) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  rw [finsum_eq_single _ 0]
  · rw [pow_zero, coeff_zero_one, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff]
  · intro d hd
    have hd1 : d ≠ 0 := hd
    have hc : coeff 0 (f ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hf, zero_pow hd1]
    simp [hc]

private lemma subst_exp_neg_mul_subst_exp (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    subst f (PowerSeries.exp ℚ) * subst (-f) (PowerSeries.exp ℚ) = 1 := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, derivative_subst hsf, derivative_subst hsnf,
      derivative_exp ℚ, (derivative ℚ).map_neg, derivative_one]
    simp only [smul_eq_mul]
    ring
  · simp [map_mul, constantCoeff_subst_of_zero hf, constantCoeff_subst_of_zero hnf]

private lemma subst_exp_add (f g : ℚ⟦X⟧) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    subst (f + g) (PowerSeries.exp ℚ) =
      subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hng : constantCoeff (-g) = 0 := by simp [hg]
  have hsfg : HasSubst (f + g) := HasSubst.of_constantCoeff_zero' hfg
  have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
  have hsng : HasSubst (-g) := HasSubst.of_constantCoeff_zero' hng
  have h1 : subst (f + g) (PowerSeries.exp ℚ) *
      (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) = 1 := by
    refine derivative.ext ?_ ?_
    · simp only [Derivation.leibniz, derivative_subst hsfg, derivative_subst hsnf,
        derivative_subst hsng, derivative_exp ℚ, (derivative ℚ).map_add,
        (derivative ℚ).map_neg, derivative_one, smul_eq_mul]
      ring
    · simp [map_mul, constantCoeff_subst_of_zero hfg, constantCoeff_subst_of_zero hnf,
        constantCoeff_subst_of_zero hng]
  have hmul := congrArg (· * (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ))) h1
  have hinvf : subst (-f) (PowerSeries.exp ℚ) * subst f (PowerSeries.exp ℚ) = 1 := by
    rw [mul_comm]
    exact subst_exp_neg_mul_subst_exp f hf
  have hinvg : subst (-g) (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) = 1 := by
    rw [mul_comm]
    exact subst_exp_neg_mul_subst_exp g hg
  calc
    subst (f + g) (PowerSeries.exp ℚ)
        = subst (f + g) (PowerSeries.exp ℚ) *
            ((subst (-f) (PowerSeries.exp ℚ) * subst f (PowerSeries.exp ℚ)) *
              (subst (-g) (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ))) := by
          rw [hinvf, hinvg, mul_one, mul_one]
    _ = subst (f + g) (PowerSeries.exp ℚ) *
          (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) *
          (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) := by ring
    _ = 1 * (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) := by rw [h1]
    _ = subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := one_mul _

private lemma subst_exp_nsmul (c : ℕ) (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    subst ((c : ℚ) • f) (PowerSeries.exp ℚ) = (subst f (PowerSeries.exp ℚ)) ^ c := by
  induction c with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, pow_zero]
    ext n
    rw [coeff_subst' HasSubst.zero']
    cases n with
    | zero =>
      rw [finsum_eq_single _ 0]
      · simp
      · intro d hd
        simp [zero_pow hd]
    | succ n =>
      rw [finsum_eq_zero_of_forall_eq_zero]
      · simp
      · intro d
        cases d with
        | zero => simp
        | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
  | succ c ih =>
    have hsm : ((c + 1 : ℕ) : ℚ) • f = (c : ℚ) • f + f := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hc : constantCoeff ((c : ℚ) • f) = 0 := by simp [hf]
    rw [hsm, subst_exp_add _ _ hc hf, ih, pow_succ]

private lemma subst_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    subst (∑ i ∈ s, f i) (PowerSeries.exp ℚ) = ∏ i ∈ s, subst (f i) (PowerSeries.exp ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have h0 := subst_exp_nsmul 0 0 (by simp)
    simpa using h0
  | insert i s hi ih =>
    have hfi : constantCoeff (f i) = 0 := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, constantCoeff (f j) = 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : constantCoeff (∑ j ∈ s, f j) = 0 := by
      simp only [map_sum]
      exact Finset.sum_eq_zero fun j hj => hfs j hj
    rw [Finset.sum_insert hi, Finset.prod_insert hi, subst_exp_add _ _ hfi hsum, ih hfs]

private lemma one_add_X_mul_deriv_log : (1 + (X : ℚ⟦X⟧)) * d⁄dX ℚ (PowerSeries.log ℚ) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [add_mul, one_mul, map_add, coeff_mk, coeff_succ_X_mul, coeff_mk, coeff_one,
      if_neg (Nat.succ_ne_zero n)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_succ]
    ring

private lemma subst_log_exp : subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) = 1 + X := by
  have hlog0 : constantCoeff (PowerSeries.log ℚ) = 0 := PowerSeries.constantCoeff_log
  have hnl0 : constantCoeff (-PowerSeries.log ℚ) = 0 := by simp [hlog0]
  have hsnl : HasSubst (-PowerSeries.log ℚ) := HasSubst.of_constantCoeff_zero' hnl0
  have h1 : subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * (1 + X) = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_subst hsnl, derivative_exp ℚ,
        (derivative ℚ).map_neg, (derivative ℚ).map_add, derivative_one, derivative_X,
        zero_add]
      simp only [smul_eq_mul]
      have hmul : subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * 1 +
          (1 + X) * (subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            -(d⁄dX ℚ (PowerSeries.log ℚ))) =
          subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            (1 - (1 + X) * d⁄dX ℚ (PowerSeries.log ℚ)) := by ring
      rw [hmul, one_add_X_mul_deriv_log, sub_self, mul_zero]
    · simp [map_mul, constantCoeff_subst_of_zero hnl0]
  have hinv := subst_exp_neg_mul_subst_exp (PowerSeries.log ℚ) hlog0
  calc
    subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ)
        = subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            (subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * (1 + X)) := by
          rw [h1, mul_one]
    _ = (subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ)) * (1 + X) := by ring
    _ = 1 + X := by rw [hinv, one_mul]

private lemma subst_log_subst_exp (a : ℚ⟦X⟧) (ha : constantCoeff a = 0) :
    subst (subst a (PowerSeries.log ℚ)) (PowerSeries.exp ℚ) = 1 + a := by
  have hsa : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  have hslog : HasSubst (PowerSeries.log ℚ) := PowerSeries.HasSubst.log
  rw [← subst_comp_subst_apply hslog hsa, subst_log_exp, ← coe_substAlgHom hsa,
    map_add, map_one, coe_substAlgHom hsa, subst_X hsa]

private lemma branches_series_eq {m : ℕ → ℕ} (hm : grammar m) :
    (1 - (X : ℚ⟦X⟧)) * mk (fun w => (branches m w : ℚ)) = series m * X := by
  ext n
  cases n with
  | zero =>
    simp [branches_zero hm]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_succ_X_mul, coeff_mk, coeff_succ_mul_X]
    unfold series
    rw [coeff_mk]
    have hle : branches m n ≤ branches m (n + 1) := by
      rw [branches_succ hm n]
      exact Nat.le_add_right _ _
    unfold differences
    rw [Nat.cast_sub hle]

private lemma subst_X_pow_branches_eq {m : ℕ → ℕ} (hm : grammar m) {j : ℕ} :
    (subst (X ^ (j + 1)) (mk fun w => (branches m w : ℚ)) : ℚ⟦X⟧) =
      subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ := by
  have hs : HasSubst (X ^ (j + 1) : ℚ⟦X⟧) := HasSubst.X_pow (Nat.succ_ne_zero j)
  have heq : ((1 : ℚ⟦X⟧) - X ^ (j + 1)) *
      subst (X ^ (j + 1)) (mk fun w => (branches m w : ℚ)) =
      subst (X ^ (j + 1)) (series m) * X ^ (j + 1) := by
    have h0 := congrArg (substAlgHom hs) (branches_series_eq hm)
    simpa only [coe_substAlgHom, map_mul, map_sub, map_one, map_pow, subst_X hs] using h0
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp : constantCoeff ((1 : ℚ⟦X⟧) - X ^ (j + 1)) ≠ 0),
    mul_comm]
  exact heq

private lemma coeff_subst_congr {f g h : ℚ⟦X⟧} {N : ℕ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : ∀ n ≤ N, coeff n f = coeff n g) :
    coeff N (subst f h) = coeff N (subst g h) := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [coeff_subst' hsf, coeff_subst' hsg]
  refine finsum_congr fun d => ?_
  congr 1
  have hdvd : (X : ℚ⟦X⟧) ^ (N + 1) ∣ f - g := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hfg m (by omega), sub_self]
  have hpow : (X : ℚ⟦X⟧) ^ (N + 1) ∣ f ^ d - g ^ d :=
    hdvd.trans (sub_dvd_pow_sub_pow f g d)
  rw [X_pow_dvd_iff] at hpow
  have h0 := hpow N (Nat.lt_succ_self N)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma coeff_partialLog_eq_sum_log {m : ℕ → ℕ} (hm : grammar m) {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialLog m N) =
      coeff n (∑ d ∈ Finset.range N,
        (branches m (d + 1) : ℚ) • subst (X ^ (d + 1)) (PowerSeries.log ℚ)) := by
  let B : ℚ⟦X⟧ := mk fun w => (branches m w : ℚ)
  have hpl : partialLog m N = ∑ j ∈ Finset.range N,
      C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) * subst (X ^ (j + 1)) B := by
    unfold partialLog
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
        subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ =
        C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
          (subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹) := by ring
    rw [hmul, ← subst_X_pow_branches_eq hm]
  rw [hpl, map_sum, map_sum]
  have hL : ∑ j ∈ Finset.range N,
      coeff n (C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) * subst (X ^ (j + 1)) B) =
      ∑ j ∈ Finset.range N,
        ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
          if j + 1 ∣ n then (branches m (n / (j + 1)) : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_subst_X_pow (Nat.succ_ne_zero j)]
    simp [B]
  have hR : ∑ d ∈ Finset.range N,
      coeff n ((branches m (d + 1) : ℚ) • subst (X ^ (d + 1)) (PowerSeries.log ℚ)) =
      ∑ d ∈ Finset.range N, (branches m (d + 1) : ℚ) *
        if d + 1 ∣ n then
          if n / (d + 1) = 0 then 0 else (-1 : ℚ) ^ (n / (d + 1) + 1) / ((n / (d + 1) : ℕ) : ℚ)
        else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearMap.map_smul, smul_eq_mul, coeff_subst_X_pow (Nat.succ_ne_zero d)]
    simp [PowerSeries.coeff_log]
  rw [hL, hR]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [branches_zero hm]
  · simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter (p := fun j => j + 1 ∣ n)]
    rw [← Finset.sum_filter (p := fun d => d + 1 ∣ n)]
    refine Finset.sum_nbij' (fun j => n / (j + 1) - 1) (fun d => n / (d + 1) - 1)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hdvd : j + 1 ∣ n := hj.2
      have hq_pos : 1 ≤ n / (j + 1) := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.succ_pos j)
      have hq_le : n / (j + 1) ≤ n := Nat.div_le_self n (j + 1)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hq_pos]
      exact Nat.div_dvd_of_dvd hdvd
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
      have hdvd : d + 1 ∣ n := hd.2
      have hq_pos : 1 ≤ n / (d + 1) := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.succ_pos d)
      have hq_le : n / (d + 1) ≤ n := Nat.div_le_self n (d + 1)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hq_pos]
      exact Nat.div_dvd_of_dvd hdvd
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hdvd : j + 1 ∣ n := hj.2
      have hq_pos : 1 ≤ n / (j + 1) := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.succ_pos j)
      rw [Nat.sub_add_cancel hq_pos, Nat.div_div_self hdvd (Nat.ne_of_gt hn_pos)]
      omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      have hdvd : d + 1 ∣ n := hd.2
      have hq_pos : 1 ≤ n / (d + 1) := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.succ_pos d)
      rw [Nat.sub_add_cancel hq_pos, Nat.div_div_self hdvd (Nat.ne_of_gt hn_pos)]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hdvd : j + 1 ∣ n := hj.2
      have hq_pos : 1 ≤ n / (j + 1) := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.succ_pos j)
      have hdiv : n / (n / (j + 1) - 1 + 1) = j + 1 := by
        rw [Nat.sub_add_cancel hq_pos, Nat.div_div_self hdvd (Nat.ne_of_gt hn_pos)]
      rw [hdiv, if_neg (Nat.succ_ne_zero j), Nat.sub_add_cancel hq_pos]
      ring

private lemma series_eq_subst_logArgument_exp {m : ℕ → ℕ} (hm : grammar m) :
    series m = subst (logArgument m) (PowerSeries.exp ℚ) := by
  ext N
  let S : ℚ⟦X⟧ := ∑ d ∈ Finset.range N,
    (branches m (d + 1) : ℚ) • subst (X ^ (d + 1)) (PowerSeries.log ℚ)
  have hS_cc : constantCoeff S = 0 := by
    simp only [S, map_sum, constantCoeff_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [constantCoeff_subst_of_zero (by simp), PowerSeries.constantCoeff_log, mul_zero]
  have hL_cc : constantCoeff (logArgument m) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_partialLog_eq_logArgument (Nat.zero_le 0)]
    simp [partialLog]
  have hprod_exp : partialProduct m N = subst S (PowerSeries.exp ℚ) := by
    unfold partialProduct
    have h1 : ∏ d ∈ Finset.range N, ∏ k ∈ Finset.range (d + 1),
        (1 + (X : ℚ⟦X⟧) ^ (d + 1)) ^ differences m k =
        ∏ d ∈ Finset.range N, (1 + (X : ℚ⟦X⟧) ^ (d + 1)) ^ branches m (d + 1) := by
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [prod_const_pow_sum, sum_differences_eq_branches hm (d + 1)]
    rw [h1]
    have h2 : ∏ d ∈ Finset.range N, (1 + (X : ℚ⟦X⟧) ^ (d + 1)) ^ branches m (d + 1) =
        ∏ d ∈ Finset.range N,
          subst ((branches m (d + 1) : ℚ) • subst (X ^ (d + 1)) (PowerSeries.log ℚ))
            (PowerSeries.exp ℚ) := by
      refine Finset.prod_congr rfl fun d _ => ?_
      have hcc_log : constantCoeff (subst (X ^ (d + 1) : ℚ⟦X⟧) (PowerSeries.log ℚ)) = 0 := by
        rw [constantCoeff_subst_of_zero (by simp), PowerSeries.constantCoeff_log]
      rw [subst_exp_nsmul (branches m (d + 1)) _ hcc_log]
      rw [subst_log_subst_exp _ (by simp)]
    rw [h2, ← subst_exp_sum]
    intro d _
    rw [constantCoeff_smul, smul_eq_mul,
      constantCoeff_subst_of_zero (by simp), PowerSeries.constantCoeff_log, mul_zero]
  have hagree : ∀ n ≤ N, coeff n S = coeff n (logArgument m) := by
    intro n hn
    rw [← coeff_partialLog_eq_sum_log hm hn, coeff_partialLog_eq_logArgument hn]
  rw [← coeff_partialProduct_eq_series hm (le_refl N), hprod_exp]
  exact coeff_subst_congr hS_cc hL_cc hagree

private lemma solution_proof : (∃! m, grammar m) ∧ ∀ m, grammar m →
    series m = subst (logArgument m) (PowerSeries.exp ℚ) ∧
    ∀ n N : ℕ, n ≤ N →
      coeff n (partialProduct m N) = coeff n (series m) ∧
      coeff n (partialLog m N) = coeff n (logArgument m) :=
  ⟨existsUnique_grammar, fun _ hm =>
    ⟨series_eq_subst_logArgument_exp hm, fun _ _ hn =>
      ⟨coeff_partialProduct_eq_series hm hn, coeff_partialLog_eq_logArgument hn⟩⟩⟩

end

end OMA.OeisA052870Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a052870.main :=
  OMA.OeisA052870Proof.solution_proof
