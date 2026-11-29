import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R8.H2.R3.H2: peeling to a subconfiguration of large minimum degree. For
-- X in P let W(X) be the lines of U whose four points all lie in X. Among the X with
-- |W(X)| >= |U| - (eps/2) |P| (|P| - |X|), which include P, take one of least size: a point of X on
-- fewer than (eps/2) |P| lines of W(X) could be deleted, losing fewer lines than the allowance, so
-- every point of X has degree at least (eps/2) |P|. Then |W(X)| > (eps/2) |P|^2, and since two
-- lines share at most one point, 12 |W(X)| <= |X|^2 (the same bound for U gives eps < 1/12), which
-- forces |X| >= (eps/4) |P|; eta = eps/4 then satisfies every requirement.

namespace OMAStepE101Blocks

open Finset

/-- Double counting of incidences between points and blocks. -/
theorem sum_card_filter_mem {α ι : Type*} [DecidableEq α] (S : Finset α) (I : Finset ι)
    (γ : ι → Finset α) (h : ∀ i ∈ I, γ i ⊆ S) :
    ∑ p ∈ S, (I.filter (fun i => p ∈ γ i)).card = ∑ i ∈ I, (γ i).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (h i hi)]

/-- Counting in a family of four-point blocks, any two of which share at most one point. -/
theorem blocks {α ι : Type*} [DecidableEq α] (S : Finset α) (I : Finset ι) (β : ι → Finset α)
    (hsub : ∀ i ∈ I, β i ⊆ S) (hcard : ∀ i ∈ I, (β i).card = 4)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (β i ∩ β j).card → i = j) :
    12 * I.card ≤ S.card * (S.card - 1) ∧
    (∀ p ∈ S, 3 * (I.filter (fun i => p ∈ β i)).card ≤ S.card - 1) ∧
    (∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card = 4 * I.card) ∧
    16 * I.card ^ 2 ≤ S.card * ∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card ^ 2 := by
  have hpair : ∀ i ∈ I, ∀ j ∈ I, ∀ x y : α, x ≠ y → x ∈ β i → y ∈ β i → x ∈ β j →
      y ∈ β j → i = j := by
    intro i hi j hj x y hxy hxi hyi hxj hyj
    apply hlin i hi j hj
    have hsub2 : ({x, y} : Finset α) ⊆ β i ∩ β j := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]
        exact Finset.mem_inter.mpr ⟨hxi, hxj⟩
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_inter.mpr ⟨hyi, hyj⟩
    calc 2 = ({x, y} : Finset α).card := (Finset.card_pair hxy).symm
      _ ≤ _ := Finset.card_le_card hsub2
  have hsum : ∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card = 4 * I.card := by
    rw [sum_card_filter_mem S I β hsub, Finset.sum_congr rfl hcard, Finset.sum_const,
      smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · have hdisj : (I : Set ι).PairwiseDisjoint (fun i => (β i).offDiag) := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro xy hxy hxy'
      rw [Finset.mem_offDiag] at hxy hxy'
      exact hij (hpair i hi j hj xy.1 xy.2 hxy.2.2 hxy.1 hxy.2.1 hxy'.1 hxy'.2.1)
    have hU : I.biUnion (fun i => (β i).offDiag) ⊆ S.offDiag := by
      intro xy hxy
      obtain ⟨i, hi, hxy⟩ := Finset.mem_biUnion.mp hxy
      rw [Finset.mem_offDiag] at hxy ⊢
      exact ⟨hsub i hi hxy.1, hsub i hi hxy.2.1, hxy.2.2⟩
    have h1 := Finset.card_le_card hU
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at h1
    have h12 : ∑ i ∈ I, (β i).offDiag.card = ∑ i ∈ I, 12 :=
      Finset.sum_congr rfl fun i hi => by rw [Finset.offDiag_card, hcard i hi]
    rw [h12, Finset.sum_const, smul_eq_mul] at h1
    calc 12 * I.card = I.card * 12 := mul_comm _ _
      _ ≤ S.card * S.card - S.card := h1
      _ = S.card * (S.card - 1) := (Nat.mul_sub_one _ _).symm
  · intro p hp
    set J := I.filter (fun i => p ∈ β i) with hJ
    have hdisj : (J : Set ι).PairwiseDisjoint (fun i => (β i).erase p) := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      obtain ⟨hiI, hpi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨hjI, hpj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      obtain ⟨hxp, hxi'⟩ := Finset.mem_erase.mp hxi
      obtain ⟨_, hxj'⟩ := Finset.mem_erase.mp hxj
      exact hij (hpair i hiI j hjI x p hxp hxi' hpi hxj' hpj)
    have hU : J.biUnion (fun i => (β i).erase p) ⊆ S.erase p := by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxp, hxi⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxp, hsub i (Finset.mem_filter.mp hi).1 hxi⟩
    have h1 := Finset.card_le_card hU
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at h1
    have h3 : ∑ i ∈ J, ((β i).erase p).card = ∑ i ∈ J, 3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hiI, hpi⟩ := Finset.mem_filter.mp hi
      rw [Finset.card_erase_of_mem hpi, hcard i hiI]
    rw [h3, Finset.sum_const, smul_eq_mul] at h1
    rw [mul_comm]
    exact h1
  · have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => (I.filter (fun i => p ∈ β i)).card)
    rw [hsum] at hcs
    calc 16 * I.card ^ 2 = (4 * I.card) ^ 2 := by ring
      _ ≤ _ := hcs

/-- Two distinct points on the lines `x . q = 1` and `x . q' = 1` force `q = q'`. -/
theorem dot_lines {x y q q' : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 * q 0 + x 1 * q 1 = 1) (hy : y 0 * q 0 + y 1 * q 1 = 1)
    (hx' : x 0 * q' 0 + x 1 * q' 1 = 1) (hy' : y 0 * q' 0 + y 1 * q' 1 = 1) (hxy : x ≠ y) :
    q = q' := by
  have hdet : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    intro hd
    apply hxy
    have e0 : x 0 - y 0 = q 1 * (x 0 * y 1 - x 1 * y 0) := by
      linear_combination (-(x 0)) * hy + (y 0) * hx
    have e1 : x 1 - y 1 = -(q 0 * (x 0 * y 1 - x 1 * y 0)) := by
      linear_combination (-(x 1)) * hy + (y 1) * hx
    rw [hd, mul_zero, sub_eq_zero] at e0
    rw [hd, mul_zero, neg_zero, sub_eq_zero] at e1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨e0, e1⟩)
  have d0 : (x 0 * y 1 - x 1 * y 0) * (q 0 - q' 0) = 0 := by
    linear_combination (y 1) * hx - (y 1) * hx' - (x 1) * hy + (x 1) * hy'
  have d1 : (x 0 * y 1 - x 1 * y 0) * (q 1 - q' 1) = 0 := by
    linear_combination (-(y 0)) * hx + (y 0) * hx' + (x 0) * hy - (x 0) * hy'
  have h0 : q 0 = q' 0 := sub_eq_zero.mp ((mul_eq_zero.mp d0).resolve_left hdet)
  have h1 : q 1 = q' 1 := sub_eq_zero.mp ((mul_eq_zero.mp d1).resolve_left hdet)
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Lines with exactly four points of `X` number at most `|X| (|X| - 1) / 12`. -/
theorem lines_bound (X V : Finset (EuclideanSpace ℝ (Fin 2)))
    (hV : ∀ u ∈ V, (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) :
    12 * V.card ≤ X.card * (X.card - 1) := by
  have hlin : ∀ u ∈ V, ∀ u' ∈ V,
      2 ≤ (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) ∩
        X.filter (fun p => p 0 * u' 0 + p 1 * u' 1 = 1)).card → u = u' := by
    intro u _ u' _ h2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
      1 < (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1) ∩
        X.filter (fun p => p 0 * u' 0 + p 1 * u' 1 = 1)).card)
    obtain ⟨hxu, hxu'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyu, hyu'⟩ := Finset.mem_inter.mp hy
    exact dot_lines (Finset.mem_filter.mp hxu).2 (Finset.mem_filter.mp hyu).2
      (Finset.mem_filter.mp hxu').2 (Finset.mem_filter.mp hyu').2 hxy
  exact (blocks X V (fun u => X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1))
    (fun u _ => Finset.filter_subset _ _) hV hlin).1

end OMAStepE101Blocks

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H2 := by
  intro ε hε
  refine ⟨ε / 4, by positivity, 0, fun P U _ hU hdense => ?_⟩
  have hUbound := OMAStepE101Blocks.lines_bound P U hU
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    rcases Nat.eq_zero_or_pos P.card with h | h
    · exfalso
      rw [h] at hUbound
      have hU0 : U.card = 0 := by omega
      rw [hU0, h] at hdense
      simp at hdense
    · exact_mod_cast h
  have hε12 : ε < 1 / 12 := by
    have h1 : (12 : ℝ) * U.card ≤ P.card * ((P.card - 1 : ℕ) : ℝ) := by exact_mod_cast hUbound
    have h2 : ((P.card - 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast Nat.sub_le _ _
    have h3 : (P.card : ℝ) * ((P.card - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) ^ 2 := by nlinarith
    by_contra hge
    push_neg at hge
    nlinarith
  have hPfull : U.filter (fun u => (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4) = U :=
    Finset.filter_true_of_mem hU
  set F := P.powerset.filter (fun X : Finset (EuclideanSpace ℝ (Fin 2)) =>
    (U.card : ℝ) - ε / 2 * P.card * (P.card - X.card) ≤
      ((U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ))
    with hF
  have hPF : P ∈ F := by
    rw [hF]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, by rw [hPfull]; simp⟩
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image F Finset.card ⟨P, hPF⟩
  rw [hF] at hXF
  obtain ⟨hXP, hXpot⟩ := Finset.mem_filter.mp hXF
  have hXP' : X ⊆ P := Finset.mem_powerset.mp hXP
  have hfilt_erase : ∀ p ∈ X, ∀ u ∈ U,
      ((X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4 ↔
        (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4 ∧ ¬ (p 0 * u 0 + p 1 * u 1 = 1) := by
    intro p hp u huU
    by_cases hpu : p 0 * u 0 + p 1 * u 1 = 1
    · have hsub : (X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) ⊆
          (P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).erase p := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, hqX⟩ := Finset.mem_erase.mp hq1
        exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hXP' hqX, hq2⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hXP' hp, hpu⟩), hU u huU] at h1
      constructor
      · intro h
        omega
      · intro h
        exact absurd hpu h.2
    · have heq : (X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) =
          X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hq⟩, h⟩
          exact ⟨hq, h⟩
        · rintro ⟨hq, h⟩
          exact ⟨⟨fun hqp => hpu (hqp ▸ h), hq⟩, h⟩
      rw [heq]
      exact ⟨fun h => ⟨h, hpu⟩, fun h => h.1⟩
  have hdeg : ∀ p ∈ X, ε / 2 * P.card ≤
      (((U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
        (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card : ℝ) := by
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hW' : U.filter (fun u => ((X.erase p).filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4) =
        (U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => ¬ (p 0 * u 0 + p 1 * u 1 = 1)) := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨huU, h4⟩
        exact ⟨⟨huU, ((hfilt_erase p hp u huU).mp h4).1⟩, ((hfilt_erase p hp u huU).mp h4).2⟩
      · rintro ⟨⟨huU, h4⟩, hpu⟩
        exact ⟨huU, (hfilt_erase p hp u huU).mpr ⟨h4, hpu⟩⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4))
      (fun u => p 0 * u 0 + p 1 * u 1 = 1)
    have hmem : X.erase p ∈ F := by
      rw [hF]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p X).trans hXP'), ?_⟩
      rw [hW', Finset.card_erase_of_mem hp]
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨p, hp⟩
      have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
        rw [Nat.cast_sub hX1, Nat.cast_one]
      rw [hcast]
      have hsplitR : (((U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card : ℝ) +
          (((U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).filter
          (fun u => ¬ (p 0 * u 0 + p 1 * u 1 = 1))).card : ℝ) =
          ((U.filter (fun u => (X.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).card = 4)).card : ℝ) := by
        exact_mod_cast hsplit
      nlinarith
    have hle := hXmin (X.erase p) hmem
    rw [Finset.card_erase_of_mem hp] at hle
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hXbound := OMAStepE101Blocks.lines_bound X
    (U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4))
    (fun u hu => (Finset.mem_filter.mp hu).2)
  have hXle : (X.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hXP'
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hW1 : (U.card : ℝ) - ε / 2 * P.card * (P.card - X.card) ≤
      ((U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ) :=
    hXpot
  have hWlow : ε / 2 * (P.card : ℝ) ^ 2 <
      ((U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4)).card : ℝ) := by
    nlinarith
  have hWup : (12 : ℝ) * ((U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
      4)).card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
    have h1 : (12 : ℝ) * ((U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
        4)).card : ℝ) ≤ X.card * ((X.card - 1 : ℕ) : ℝ) := by exact_mod_cast hXbound
    have h2 : ((X.card - 1 : ℕ) : ℝ) ≤ X.card := by exact_mod_cast Nat.sub_le _ _
    nlinarith
  refine ⟨X, U.filter (fun u => (X.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card = 4), hXP',
    Finset.filter_subset _ _, ?_, ?_, fun u hu => (Finset.mem_filter.mp hu).2, fun p hp => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have : (X.card : ℝ) ^ 2 < (ε / 4 * P.card) ^ 2 := by
      have := mul_self_lt_mul_self hX0 hlt
      nlinarith
    nlinarith
  · nlinarith
  · have := hdeg p hp
    nlinarith
