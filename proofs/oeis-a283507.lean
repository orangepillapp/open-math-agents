import OMAStatements.S_oeis_a283507
import Mathlib

/-!
# A283507: the x-axis of rule 641

Rule 641 turns an OFF cell ON when none of its neighbours is ON, and keeps an ON cell that has
three or four ON neighbours.  So the background becomes ON at once and, from stage 2 on, the
whole state is ON apart from a 3×3 box around the origin: at even stages the box is OFF except its
centre, at odd stages the whole box is OFF.  Along the axis this means that every digit from
position 2 on is 1, with positions 0 and 1 deciding the parity cases.  Summing the digits gives
the closed form, the recurrence and the generating function.

The stage description (`pat`, `step_pat`, `s1`–`s3`, `sper`) is ported from the merged proof of
A273311, which covers the same automaton.
-/

open OMA.S_oeis_a283507

namespace A283507Aux

def step (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat +
      (g (i - 1) j).toNat + (g i (j + 1)).toNat + (g i (j - 1)).toNat))

lemma cell_succ (code t : ℕ) : cell code (t + 1) = step code (cell code t) := by
  funext i j
  rw [cell]
  rfl

/-- A state that is `s` everywhere except on the list `L`. -/
def pat (s : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool :=
  fun x y => if (x, y) ∈ L then !s else s

def inBox (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1

lemma pat_far (s : Bool) (L : List (ℤ × ℤ)) (hL : inBox L) (u v : ℤ)
    (h : ¬(-1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1)) : pat s L u v = s := by
  unfold pat
  have hm : (u, v) ∉ L := fun hm => h (hL _ hm)
  simp [hm]

def five : List ℤ := [-2, -1, 0, 1, 2]

lemma mem_five (x : ℤ) (h1 : -2 ≤ x) (h2 : x ≤ 2) : x ∈ five := by
  unfold five
  simp
  omega

lemma step_pat (code : ℕ) (s s' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : code.testBit (s.toNat + 2 * (s.toNat + s.toNat + s.toNat + s.toNat)) = s')
    (hbox : ∀ x ∈ five, ∀ y ∈ five, step code (pat s L) x y = pat s' L' x y) :
    step code (pat s L) = pat s' L' := by
  funext x y
  by_cases h : (-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)
  · exact hbox x (mem_five x h.1.1 h.1.2) y (mem_five y h.2.1 h.2.2)
  · rw [pat_far s' L' hL' x y (by omega)]
    unfold step
    rw [pat_far s L hL x y (by omega), pat_far s L hL (x + 1) y (by omega),
      pat_far s L hL (x - 1) y (by omega), pat_far s L hL x (y + 1) (by omega),
      pat_far s L hL x (y - 1) (by omega)]
    exact hr

lemma cell_zero (code : ℕ) : cell code 0 = pat false [(0, 0)] := by
  funext i j
  rw [cell]
  unfold pat
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have : (i, j) ∉ [((0 : ℤ), (0 : ℤ))] := by
      simp only [List.mem_singleton, Prod.mk.injEq]
      exact h
    simp [h]

lemma s1 : cell 641 1 = pat true [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, cell_zero]
  exact step_pat 641 false true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

lemma s2 : cell 641 2 = pat true [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, s1]
  exact step_pat 641 true true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

lemma s3 : cell 641 3 = pat true [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)] := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, s2]
  exact step_pat 641 true true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

/-- From stage 2 on, even stages are the box minus its centre and odd stages the whole box. -/
lemma sper (k : ℕ) : cell 641 (2 * k + 2) = pat true [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)] ∧
    cell 641 (2 * k + 3) = pat true [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)] := by
  induction k with
  | zero => exact ⟨s2, s3⟩
  | succ k ih =>
    have h1 : cell 641 (2 * (k + 1) + 2) = pat true [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)] := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, cell_succ, ih.2]
      exact step_pat 641 true true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)
    refine ⟨h1, ?_⟩
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by ring, cell_succ, h1]
    exact step_pat 641 true true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

/-! ### The axis digits -/

lemma axis_even_zero (k : ℕ) : cell 641 (2 * k + 2) ((0 : ℕ) : ℤ) 0 = true := by
  rw [(sper k).1]; decide

lemma axis_even_one (k : ℕ) : cell 641 (2 * k + 2) ((1 : ℕ) : ℤ) 0 = false := by
  rw [(sper k).1]; decide

lemma axis_odd_zero (k : ℕ) : cell 641 (2 * k + 3) ((0 : ℕ) : ℤ) 0 = false := by
  rw [(sper k).2]; decide

lemma axis_odd_one (k : ℕ) : cell 641 (2 * k + 3) ((1 : ℕ) : ℤ) 0 = false := by
  rw [(sper k).2]; decide

lemma axis_even_far (k j : ℕ) (hj : 2 ≤ j) : cell 641 (2 * k + 2) (j : ℤ) 0 = true := by
  rw [(sper k).1]
  exact pat_far true _ (by unfold inBox; decide) _ _ (by rintro ⟨h1, h2, _, _⟩; omega)

lemma axis_odd_far (k j : ℕ) (hj : 2 ≤ j) : cell 641 (2 * k + 3) (j : ℤ) 0 = true := by
  rw [(sper k).2]
  exact pat_far true _ (by unfold inBox; decide) _ _ (by rintro ⟨h1, h2, _, _⟩; omega)

/-! ### Sums of the low digits -/

/-- The digits from position 2 on contribute the geometric tail `2^(n-1) - 1`. -/
lemma sum_tail (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range (n - 1), (2 : ℚ) ^ (n - 2 - j)) = (2 : ℚ) ^ (n - 1) - 1 := by
  have h := Finset.sum_range_reflect (fun i => (2 : ℚ) ^ i) (n - 1)
  calc (∑ j ∈ Finset.range (n - 1), (2 : ℚ) ^ (n - 2 - j))
      = ∑ j ∈ Finset.range (n - 1), (2 : ℚ) ^ (n - 1 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show n - 1 - 1 - j = n - 2 - j by omega]
    _ = ∑ j ∈ Finset.range (n - 1), (2 : ℚ) ^ j := h
    _ = (2 : ℚ) ^ (n - 1) - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1)]
        norm_num

lemma a_as_sum (t : ℕ) :
    (a t : ℚ) = ∑ j ∈ Finset.range (t + 1), (if cell 641 t (j : ℤ) 0 then (2 : ℚ) ^ (t - j) else 0) := by
  unfold a
  push_cast
  rfl

/-- The full sum of the digits `2^(m-j)` over `0 ≤ j ≤ m`. -/
lemma sum_pow_rev (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (2 : ℚ) ^ (m - j)) = (2 : ℚ) ^ (m + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun i => (2 : ℚ) ^ i) (m + 1)
  calc (∑ j ∈ Finset.range (m + 1), (2 : ℚ) ^ (m - j))
      = ∑ j ∈ Finset.range (m + 1), (2 : ℚ) ^ (m + 1 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show m + 1 - 1 - j = m - j by omega]
    _ = ∑ j ∈ Finset.range (m + 1), (2 : ℚ) ^ j := h
    _ = (2 : ℚ) ^ (m + 1) - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1)]
        norm_num

/-- Even stages: digit 0 is 1, digit 1 is 0, all later digits are 1. -/
lemma a_even (k : ℕ) :
    (a (2 * k + 2) : ℚ) = (2 : ℚ) ^ (2 * k + 2) + ((2 : ℚ) ^ (2 * k + 1) - 1) := by
  rw [a_as_sum]
  have hterm : ∀ j ∈ Finset.range (2 * k + 3),
      (if cell 641 (2 * k + 2) (j : ℤ) 0 then (2 : ℚ) ^ (2 * k + 2 - j) else 0)
        = (2 : ℚ) ^ (2 * k + 2 - j) - (if j = 1 then (2 : ℚ) ^ (2 * k + 1) else 0) := by
    intro j _
    by_cases hj1 : j = 1
    · subst hj1
      rw [axis_even_one k]
      simp
    · by_cases hj0 : j = 0
      · subst hj0
        rw [axis_even_zero k]
        simp
      · have hj2 : 2 ≤ j := by omega
        rw [axis_even_far k j hj2]
        simp [hj1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ j ∈ Finset.range (2 * k + 3), (2 : ℚ) ^ (2 * k + 2 - j)) =
      (2 : ℚ) ^ (2 * k + 3) - 1 :=
    sum_pow_rev (2 * k + 2)
  have h2 : (∑ j ∈ Finset.range (2 * k + 3), (if j = 1 then (2 : ℚ) ^ (2 * k + 1) else 0)) =
      (2 : ℚ) ^ (2 * k + 1) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  rw [h1, h2]
  have e : (2 : ℚ) ^ (2 * k + 3) = 2 * (2 : ℚ) ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]; ring
  rw [e]
  ring

/-- Odd stages: digits 0 and 1 are 0, all later digits are 1. -/
lemma a_odd (k : ℕ) :
    (a (2 * k + 3) : ℚ) = (2 : ℚ) ^ (2 * k + 2) - 1 := by
  rw [a_as_sum]
  have hterm : ∀ j ∈ Finset.range (2 * k + 4),
      (if cell 641 (2 * k + 3) (j : ℤ) 0 then (2 : ℚ) ^ (2 * k + 3 - j) else 0)
        = (2 : ℚ) ^ (2 * k + 3 - j) - (if j = 0 then (2 : ℚ) ^ (2 * k + 3) else 0)
            - (if j = 1 then (2 : ℚ) ^ (2 * k + 2) else 0) := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0
      rw [axis_odd_zero k]
      simp
    · by_cases hj1 : j = 1
      · subst hj1
        rw [axis_odd_one k]
        norm_num
      · have hj2 : 2 ≤ j := by omega
        rw [axis_odd_far k j hj2]
        simp [hj0, hj1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ j ∈ Finset.range (2 * k + 4), (2 : ℚ) ^ (2 * k + 3 - j)) =
      (2 : ℚ) ^ (2 * k + 4) - 1 :=
    sum_pow_rev (2 * k + 3)
  have h2 : (∑ j ∈ Finset.range (2 * k + 4), (if j = 0 then (2 : ℚ) ^ (2 * k + 3) else 0)) =
      (2 : ℚ) ^ (2 * k + 3) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  have h3 : (∑ j ∈ Finset.range (2 * k + 4), (if j = 1 then (2 : ℚ) ^ (2 * k + 2) else 0)) =
      (2 : ℚ) ^ (2 * k + 2) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  rw [h1, h2, h3]
  have e : (2 : ℚ) ^ (2 * k + 4) = 2 * (2 : ℚ) ^ (2 * k + 3) := by
    rw [show 2 * k + 4 = 2 * k + 3 + 1 by omega, pow_succ]; ring
  rw [e]
  have e2 : (2 : ℚ) ^ (2 * k + 3) = 2 * (2 : ℚ) ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]; ring
  rw [e2]
  ring

lemma a_zero_v : a 0 = 1 := by decide +kernel

lemma a_one_v : a 1 = 0 := by decide +kernel

lemma a_two_v : a 2 = 5 := by decide +kernel

lemma a_three_v : a 3 = 3 := by decide +kernel

lemma neven (k : ℕ) : (-1 : ℚ) ^ (2 * k + 2) = 1 := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
  norm_num

lemma nodd (k : ℕ) : (-1 : ℚ) ^ (2 * k + 3) = -1 := by
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
  norm_num

lemma pstep (k : ℕ) (c : ℕ) : (2 : ℚ) ^ (2 * k + 3 + c) = 2 * (2 : ℚ) ^ (2 * k + 2 + c) := by
  rw [show 2 * k + 3 + c = 2 * k + 2 + c + 1 by omega, pow_succ]
  ring

/-- The closed form `2^n + (-1)^n 2^(n-1) - 1` for `n ≥ 1`. -/
lemma closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (2 : ℚ) ^ n + (-1 : ℚ) ^ n * (2 : ℚ) ^ (n - 1) - 1 := by
  rcases n with _ | _ | m
  · omega
  · rw [a_one_v]; norm_num
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [show 2 * k + 2 = 2 * k + 2 by rfl, a_even k, neven k,
        show 2 * k + 2 - 1 = 2 * k + 1 by omega]
      ring
    · rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, a_odd k, nodd k,
        show 2 * k + 3 - 1 = 2 * k + 2 by omega, pstep k 0]
      ring

/-- Two steps on, the value is four times the old one plus three. -/
lemma step_two (n : ℕ) (hn : 1 ≤ n) : (a (n + 2) : ℚ) = 4 * (a n : ℚ) + 3 := by
  have h1 := closed_form n hn
  have h2 := closed_form (n + 2) (by omega)
  rw [h2, show n + 2 - 1 = n + 1 by omega, h1]
  have hp : (-1 : ℚ) ^ (n + 2) = (-1 : ℚ) ^ n := by
    rw [pow_add]; norm_num
  rw [hp]
  have e1 : (2 : ℚ) ^ (n + 2) = 4 * (2 : ℚ) ^ n := by rw [pow_add]; ring
  have e2 : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_add]; ring
  rw [e1]
  have e3 : (2 : ℚ) ^ (n + 1) = 4 * (2 : ℚ) ^ (n - 1) := by
    rw [show n + 1 = n - 1 + 2 by omega, pow_add]
    have h4 : (2 : ℚ) ^ 2 = 4 := by norm_num
    rw [h4]; ring
  rw [e3]
  ring

lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk f * (PowerSeries.C c * PowerSeries.X ^ k)) =
      if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (PowerSeries.mk f) (PowerSeries.C c), mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp [PowerSeries.coeff_mk]

end A283507Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a283507 A283507Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a283507.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- generating function
    have hD : ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 + 2 * PowerSeries.X) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-1) * PowerSeries.X ^ 1 +
          PowerSeries.C (-4) * PowerSeries.X ^ 2 + PowerSeries.C 4 * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 - PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-1) * PowerSeries.X ^ 1 +
          PowerSeries.C 1 * PowerSeries.X ^ 2 + PowerSeries.C 2 * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | m
    · simp [a_zero_v]
    · simp [a_zero_v, a_one_v]
    · simp [a_zero_v, a_one_v, a_two_v]; norm_num
    · simp [a_zero_v, a_one_v, a_two_v, a_three_v]; norm_num
    · have hn0 : 0 ≤ m + 1 + 1 + 1 + 1 := by omega
      have hn1 : 1 ≤ m + 1 + 1 + 1 + 1 := by omega
      have hn2 : 2 ≤ m + 1 + 1 + 1 + 1 := by omega
      have hn3 : 3 ≤ m + 1 + 1 + 1 + 1 := by omega
      rw [if_pos hn0, if_pos hn1, if_pos hn2, if_pos hn3]
      simp only [if_neg (by omega : ¬ (m + 1 + 1 + 1 + 1 = 0)),
        if_neg (by omega : ¬ (m + 1 + 1 + 1 + 1 = 1)),
        if_neg (by omega : ¬ (m + 1 + 1 + 1 + 1 = 2)),
        if_neg (by omega : ¬ (m + 1 + 1 + 1 + 1 = 3)), add_zero]
      rw [show m + 1 + 1 + 1 + 1 - 0 = m + 4 by omega,
        show m + 1 + 1 + 1 + 1 - 1 = m + 3 by omega,
        show m + 1 + 1 + 1 + 1 - 2 = m + 2 by omega,
        show m + 1 + 1 + 1 + 1 - 3 = m + 1 by omega]
      have r1 := step_two (m + 2) (by omega)
      have r2 := step_two (m + 1) (by omega)
      rw [show m + 2 + 2 = m + 4 by omega] at r1
      rw [show m + 1 + 2 = m + 3 by omega] at r2
      linarith
  · -- closed form
    intro n hn
    rw [closed_form n hn]
    rcases n with _ | _ | m
    · omega
    · norm_num
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · rw [neven k, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
        have e : (-2 : ℚ) ^ (2 * k + 2) = (2 : ℚ) ^ (2 * k + 2) := by
          rw [show (-2 : ℚ) = (-1) * 2 by ring, mul_pow, neven k]; ring
        rw [e, show (2 : ℚ) ^ (1 + (2 * k + 2)) = 2 * (2 : ℚ) ^ (2 * k + 2) by rw [pow_add]; ring,
          show (2 : ℚ) ^ (2 * k + 2) = 2 * (2 : ℚ) ^ (2 * k + 1) by
            rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, pow_succ]; ring]
        ring
      · rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, nodd k,
          show 2 * k + 1 + 2 - 1 = 2 * k + 2 by omega]
        have e : (-2 : ℚ) ^ (2 * k + 3) = -(2 : ℚ) ^ (2 * k + 3) := by
          rw [show (-2 : ℚ) = (-1) * 2 by ring, mul_pow, nodd k]; ring
        rw [e, show (2 : ℚ) ^ (1 + (2 * k + 3)) = 2 * (2 : ℚ) ^ (2 * k + 3) by rw [pow_add]; ring,
          show (2 : ℚ) ^ (2 * k + 3) = 2 * (2 : ℚ) ^ (2 * k + 2) by
            rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]; ring]
        ring
  · -- recurrence
    intro n hn
    have r1 : (a ((n - 3) + 2) : ℚ) = 4 * (a (n - 3) : ℚ) + 3 := step_two (n - 3) (by omega)
    have r2 : (a ((n - 2) + 2) : ℚ) = 4 * (a (n - 2) : ℚ) + 3 := step_two (n - 2) (by omega)
    rw [show n - 3 + 2 = n - 1 by omega] at r1
    rw [show n - 2 + 2 = n by omega] at r2
    rw [r1, r2]
    ring
