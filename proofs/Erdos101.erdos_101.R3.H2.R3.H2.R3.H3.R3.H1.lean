import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3.H1: simultaneous radial thinning.
-- For one root v, the lines through v cut T \ R into classes of at most three points (a fourth point
-- would give five collinear points of T), and the four points of each marked line lie in four distinct
-- classes (v is off that line). Choosing one point per class, one class at a time, keeps a weighted
-- count of the surviving marked lines from decreasing: a line meeting the current class survives for
-- exactly one of the at most three choices and its weight triples. This keeps a 1/81 share of the
-- marked lines per root; the roots are handled one after another on the surviving set.

namespace OMAStepE101Thinning

open Finset

section Greedy

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

theorem greedy (cls : α → β) (S : ι → Finset α) (D : Finset ι)
    (hD : ∀ e ∈ D, (S e).card ≤ 4 ∧ Set.InjOn cls ↑(S e)) (B : Finset β) :
    ∀ Y : Finset α,
      (∀ x ∈ Y, cls x ∈ B → (Y.filter (fun y => cls y = cls x)).card ≤ 3) →
      Set.InjOn cls ↑(Y.filter (fun y => cls y ∉ B)) →
      ∃ Y' ⊆ Y, Set.InjOn cls ↑Y' ∧
        ∑ e ∈ D.filter (fun e => S e ⊆ Y), 3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) ≤
          81 * (D.filter (fun e => S e ⊆ Y')).card := by
  induction B using Finset.induction_on with
  | empty =>
    intro Y _ hinj
    refine ⟨Y, Finset.Subset.refl Y, ?_, ?_⟩
    · have hY : Y.filter (fun y => cls y ∉ (∅ : Finset β)) = Y :=
        Finset.filter_true_of_mem (fun y _ => Finset.notMem_empty _)
      rwa [hY] at hinj
    · have h0 : ∀ e ∈ D.filter (fun e => S e ⊆ Y),
          3 ^ (4 - ((S e).filter (fun y => cls y ∈ (∅ : Finset β))).card) = 81 := by
        intro e _
        rw [Finset.filter_false_of_mem (fun y _ => Finset.notMem_empty _)]
        simp
      rw [Finset.sum_congr rfl h0, Finset.sum_const, smul_eq_mul, mul_comm]
  | insert b B hb ih =>
    intro Y hfib hinj
    by_cases hF : ∃ y ∈ Y, cls y = b
    · obtain ⟨y₀, hy₀Y, hy₀b⟩ := hF
      have hFne : (Y.filter (fun y => cls y = b)).Nonempty :=
        ⟨y₀, Finset.mem_filter.mpr ⟨hy₀Y, hy₀b⟩⟩
      have hFcard : (Y.filter (fun y => cls y = b)).card ≤ 3 := by
        have h := hfib y₀ hy₀Y (by rw [hy₀b]; exact Finset.mem_insert_self b B)
        rwa [hy₀b] at h
      have hstep : ∀ x ∈ Y.filter (fun y => cls y = b),
          ∃ Y' ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x), Set.InjOn cls ↑Y' ∧
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) ≤
            81 * (D.filter (fun e => S e ⊆ Y')).card := by
        intro x hx
        apply ih
        · intro z hz hzB
          have hzY : z ∈ Y := (Finset.mem_filter.mp hz).1
          refine le_trans (Finset.card_le_card ?_) (hfib z hzY (Finset.mem_insert_of_mem hzB))
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'.1).1, hw'.2⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          have h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)
          have h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)
          have h₁' := Finset.mem_filter.mp h₁.1
          have h₂' := Finset.mem_filter.mp h₂.1
          by_cases hcb : cls z₁ = b
          · have hcb2 : cls z₂ = b := heq.symm.trans hcb
            rcases h₁'.2 with h | h
            · exact absurd hcb h
            rcases h₂'.2 with h' | h'
            · exact absurd hcb2 h'
            exact h.trans h'.symm
          · have hcb2 : cls z₂ ≠ b := fun h => hcb (heq.trans h)
            refine hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h₁'.1, ?_⟩))
              (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h₂'.1, ?_⟩)) heq
            · rw [Finset.mem_insert, not_or]
              exact ⟨hcb, h₁.2⟩
            · rw [Finset.mem_insert, not_or]
              exact ⟨hcb2, h₂.2⟩
      have hterm : ∀ e ∈ D, S e ⊆ Y →
          3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card) *
              (Y.filter (fun y => cls y = b)).card ≤
            ∑ x ∈ Y.filter (fun y => cls y = b),
              if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0 := by
        intro e he hSY
        by_cases hmeet : ∃ y ∈ S e, cls y = b
        · obtain ⟨y, hyS, hyb⟩ := hmeet
          have hyF : y ∈ Y.filter (fun y => cls y = b) := Finset.mem_filter.mpr ⟨hSY hyS, hyb⟩
          have huniq : ∀ z ∈ S e, cls z = b → z = y := fun z hz hzb =>
            (hD e he).2 (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hyS) (hzb.trans hyb.symm)
          have hzero : ∀ x ∈ Y.filter (fun y => cls y = b), x ≠ y →
              (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) = 0 := by
            intro x _ hxy
            rw [if_neg]
            intro hsub
            rcases (Finset.mem_filter.mp (hsub hyS)).2 with h | h
            · exact h hyb
            · exact hxy h.symm
          have hsubY : S e ⊆ Y.filter (fun y' => cls y' ≠ b ∨ y' = y) := by
            intro z hz
            refine Finset.mem_filter.mpr ⟨hSY hz, ?_⟩
            by_cases hzb : cls z = b
            · exact Or.inr (huniq z hz hzb)
            · exact Or.inl hzb
          rw [Finset.sum_eq_single_of_mem y hyF hzero, if_pos hsubY]
          have hins : (S e).filter (fun z => cls z ∈ insert b B) =
              insert y ((S e).filter (fun z => cls z ∈ B)) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hz, hzb | hzB⟩
              · exact Or.inl (huniq z hz hzb)
              · exact Or.inr ⟨hz, hzB⟩
            · rintro (rfl | ⟨hz, hzB⟩)
              · exact ⟨hyS, Or.inl hyb⟩
              · exact ⟨hz, Or.inr hzB⟩
          have hynot : y ∉ (S e).filter (fun z => cls z ∈ B) := by
            intro h
            have h' := (Finset.mem_filter.mp h).2
            rw [hyb] at h'
            exact hb h'
          have hk4 : ((S e).filter (fun z => cls z ∈ insert b B)).card ≤ 4 :=
            (Finset.card_filter_le _ _).trans (hD e he).1
          rw [hins, Finset.card_insert_of_notMem hynot] at hk4 ⊢
          generalize ((S e).filter (fun z => cls z ∈ B)).card = k at hk4 ⊢
          obtain ⟨j, hj⟩ : ∃ j, 4 - k = j + 1 := ⟨3 - k, by omega⟩
          rw [hj, show 4 - (k + 1) = j by omega, pow_succ]
          exact Nat.mul_le_mul_left _ hFcard
        · push_neg at hmeet
          have hsubAll : ∀ x ∈ Y.filter (fun y => cls y = b),
              S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) :=
            fun x _ z hz => Finset.mem_filter.mpr ⟨hSY hz, Or.inl (hmeet z hz)⟩
          rw [Finset.sum_congr rfl (fun x hx => if_pos (hsubAll x hx)), Finset.sum_const,
            smul_eq_mul]
          have hfeq : (S e).filter (fun z => cls z ∈ insert b B) =
              (S e).filter (fun z => cls z ∈ B) := by
            refine Finset.filter_congr fun z hz => ?_
            rw [Finset.mem_insert]
            have := hmeet z hz
            tauto
          rw [hfeq]
          exact (mul_comm _ _).le
      have havg : (∑ e ∈ D.filter (fun e => S e ⊆ Y),
            3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card)) *
              (Y.filter (fun y => cls y = b)).card ≤
          ∑ x ∈ Y.filter (fun y => cls y = b),
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        calc ∑ e ∈ D, (if S e ⊆ Y then
                3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card) *
                  (Y.filter (fun y => cls y = b)).card else 0)
            ≤ ∑ e ∈ D, ∑ x ∈ Y.filter (fun y => cls y = b),
                (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                  3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) := by
              refine Finset.sum_le_sum fun e he => ?_
              by_cases hSY : S e ⊆ Y
              · rw [if_pos hSY]
                exact hterm e he hSY
              · rw [if_neg hSY]
                exact Nat.zero_le _
          _ = ∑ x ∈ Y.filter (fun y => cls y = b), ∑ e ∈ D,
                (if S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x) then
                  3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.sum_filter _ _).symm)
      have hle : ∑ x ∈ Y.filter (fun y => cls y = b), (∑ e ∈ D.filter (fun e => S e ⊆ Y),
            3 ^ (4 - ((S e).filter (fun y => cls y ∈ insert b B)).card)) ≤
          ∑ x ∈ Y.filter (fun y => cls y = b),
            ∑ e ∈ D.filter (fun e => S e ⊆ Y.filter (fun y => cls y ≠ b ∨ y = x)),
              3 ^ (4 - ((S e).filter (fun y => cls y ∈ B)).card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact havg
      obtain ⟨x, hxF, hx⟩ := Finset.exists_le_of_sum_le hFne hle
      obtain ⟨Y', hY'sub, hY'inj, hY'bound⟩ := hstep x hxF
      exact ⟨Y', hY'sub.trans (Finset.filter_subset _ _), hY'inj, hx.trans hY'bound⟩
    · push_neg at hF
      have hYB : Y.filter (fun y => cls y ∉ B) = Y.filter (fun y => cls y ∉ insert b B) := by
        refine Finset.filter_congr fun y hy => ?_
        rw [Finset.mem_insert]
        have := hF y hy
        tauto
      obtain ⟨Y', hY'sub, hY'inj, hY'bound⟩ := ih Y
        (fun x hx hxB => hfib x hx (Finset.mem_insert_of_mem hxB)) (by rw [hYB]; exact hinj)
      refine ⟨Y', hY'sub, hY'inj, le_trans (le_of_eq ?_) hY'bound⟩
      refine Finset.sum_congr rfl fun e he => ?_
      have hSY := (Finset.mem_filter.mp he).2
      have hfeq : (S e).filter (fun z => cls z ∈ insert b B) =
          (S e).filter (fun z => cls z ∈ B) := by
        refine Finset.filter_congr fun z hz => ?_
        rw [Finset.mem_insert]
        have := hF z (hSY hz)
        tauto
      rw [hfeq]

theorem thin_all {γ : Type*} [DecidableEq γ] (cls : γ → α → β) (S : ι → Finset α)
    (R : Finset γ) :
    ∀ (Y : Finset α) (D : Finset ι),
      (∀ v ∈ R, ∀ x ∈ Y, (Y.filter (fun y => cls v y = cls v x)).card ≤ 3) →
      (∀ e ∈ D, S e ⊆ Y ∧ (S e).card ≤ 4 ∧ ∀ v ∈ R, Set.InjOn (cls v) ↑(S e)) →
      ∃ X ⊆ Y, (∀ v ∈ R, Set.InjOn (cls v) ↑X) ∧
        D.card ≤ 81 ^ R.card * (D.filter (fun e => S e ⊆ X)).card := by
  induction R using Finset.induction_on with
  | empty =>
    intro Y D _ hD
    refine ⟨Y, Finset.Subset.refl _, fun v hv => absurd hv (Finset.notMem_empty v), ?_⟩
    rw [Finset.card_empty, pow_zero, one_mul]
    exact Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨he, (hD e he).1⟩)
  | insert v R hv ih =>
    intro Y D hfib hD
    obtain ⟨Y₁, hY₁, hinj₁, hbound₁⟩ := greedy (cls v) S D
      (fun e he => ⟨(hD e he).2.1, (hD e he).2.2 v (Finset.mem_insert_self v R)⟩)
      (Y.image (cls v)) Y
      (fun x hx _ => hfib v (Finset.mem_insert_self v R) x hx)
      (by
        have hempty : Y.filter (fun y => cls v y ∉ Y.image (cls v)) = ∅ :=
          Finset.filter_false_of_mem (fun y hy h => h (Finset.mem_image_of_mem _ hy))
        rw [hempty, Finset.coe_empty]
        exact Set.injOn_empty _)
    have hw : D.card ≤ ∑ e ∈ D.filter (fun e => S e ⊆ Y),
        3 ^ (4 - ((S e).filter (fun y => cls v y ∈ Y.image (cls v))).card) := by
      have hDY : D.filter (fun e => S e ⊆ Y) = D :=
        Finset.filter_true_of_mem (fun e he => (hD e he).1)
      rw [hDY, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun e _ => Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨X, hX, hinjX, hboundX⟩ := ih Y₁ (D.filter (fun e => S e ⊆ Y₁))
      (fun u hu x hx => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hY₁))
        (hfib u (Finset.mem_insert_of_mem hu) x (hY₁ hx)))
      (fun e he => ⟨(Finset.mem_filter.mp he).2, (hD e (Finset.mem_filter.mp he).1).2.1,
        fun u hu => (hD e (Finset.mem_filter.mp he).1).2.2 u (Finset.mem_insert_of_mem hu)⟩)
    refine ⟨X, hX.trans hY₁, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hinj₁.mono (Finset.coe_subset.mpr hX)
      · exact hinjX u hu
    · rw [Finset.card_insert_of_notMem hv, pow_succ]
      have hsub : (D.filter (fun e => S e ⊆ Y₁)).filter (fun e => S e ⊆ X) ⊆
          D.filter (fun e => S e ⊆ X) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      calc D.card ≤ 81 * (D.filter (fun e => S e ⊆ Y₁)).card := hw.trans hbound₁
        _ ≤ 81 * (81 ^ R.card *
              ((D.filter (fun e => S e ⊆ Y₁)).filter (fun e => S e ⊆ X)).card) :=
          Nat.mul_le_mul_left _ hboundX
        _ ≤ 81 ^ R.card * 81 * (D.filter (fun e => S e ⊆ X)).card := by
          rw [← mul_assoc, mul_comm 81 (81 ^ R.card)]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

end Greedy

section Geometry

open EuclideanGeometry
open scoped Classical

theorem collinear_of_subset_line {s : Set ℝ²} {p q : ℝ²} (h : s ⊆ line[ℝ, p, q]) :
    Collinear ℝ s := by
  have hc : Collinear ℝ (insert p s) := by
    rw [collinear_iff_of_mem (Set.mem_insert p s)]
    refine ⟨q -ᵥ p, fun z hz => ?_⟩
    rcases hz with rfl | hz
    · exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hz)
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hc.subset (Set.subset_insert p s)

theorem fiber_le_three (T R : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (hRT : R ⊆ T)
    (v : ℝ²) (hv : v ∈ R) (x : ℝ²) :
    ((T \ R).filter (fun y => line[ℝ, v, y] = line[ℝ, v, x])).card ≤ 3 := by
  by_contra h
  push_neg at h
  obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ ((T \ R).filter (fun y => line[ℝ, v, y] = line[ℝ, v, x])).card by omega)
  have hvA : v ∉ A := fun hvA => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA hvA)).1).2 hv
  have hcard : (insert v A).card = 5 := by rw [Finset.card_insert_of_notMem hvA, hAcard]
  have hsub : (↑(insert v A) : Set ℝ²) ⊆ ↑T := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
    · exact Finset.mem_coe.mpr (hRT hv)
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA hz)).1).1
  have hline : (↑(insert v A) : Set ℝ²) ⊆ line[ℝ, v, x] := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
    · exact left_mem_affineSpan_pair ℝ _ x
    · have h' := (Finset.mem_filter.mp (hA hz)).2
      rw [← h']
      exact right_mem_affineSpan_pair ℝ v z
  exact hT _ hsub (Finset.finite_toSet _) (by rw [Set.ncard_coe_finset, hcard])
    (collinear_of_subset_line hline)

theorem injOn_line (v : ℝ²) (e : Finset ℝ²) (hv : v ∉ affineSpan ℝ (e : Set ℝ²))
    (T : Finset ℝ²) :
    Set.InjOn (fun x : ℝ² => line[ℝ, v, x])
      ↑(T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))) := by
  intro x hx y hy hxy
  by_contra hne
  have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hxy' : line[ℝ, v, x] = line[ℝ, v, y] := hxy
  have hyl : y ∈ line[ℝ, v, x] := by
    rw [hxy']
    exact right_mem_affineSpan_pair ℝ v y
  have hcol : Collinear ℝ ({y, v, x} : Set ℝ²) := collinear_insert_of_mem_affineSpan_pair hyl
  have hvxy : v ∈ line[ℝ, x, y] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  exact hv (affineSpan_pair_le_of_mem_of_mem hx' hy' hvxy)

end Geometry

end OMAStepE101Thinning

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 := by
  intro T R hT hRT D hD
  have hSsub : ∀ e ∈ D, T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ T \ R := by
    intro e he z hz
    have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨hz'.1, fun hzR => (hD e he).2.2 z hzR hz'.2⟩
  obtain ⟨X, hX, hinj, hcount⟩ := OMAStepE101Thinning.thin_all
    (fun v x : ℝ² => line[ℝ, v, x])
    (fun e : Finset ℝ² => T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))) R (T \ R) D
    (fun v hv x _ => OMAStepE101Thinning.fiber_le_three T R hT hRT v hv x)
    (fun e he => ⟨hSsub e he, (hD e he).2.1.le,
      fun v hv => OMAStepE101Thinning.injOn_line v e ((hD e he).2.2 v hv) T⟩)
  exact ⟨X, hX, hinj, hcount⟩
