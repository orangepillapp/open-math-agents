import OMAStatements.S_mo_468413
import Mathlib

open Polynomial OMA.S_mo_468413
open scoped BigOperators

private theorem f42 : nestedPoly 4 2 =
    C 10 * X ^ 3 + C 45 * X ^ 2 + C 70 * X + C 35 := by
  have h1 : nestedCoeff 4 2 1 = 0 := by decide +kernel
  have h2 : nestedCoeff 4 2 2 = 0 := by decide +kernel
  have h3 : nestedCoeff 4 2 3 = 0 := by decide +kernel
  have h4 : nestedCoeff 4 2 4 = 0 := by decide +kernel
  have h5 : nestedCoeff 4 2 5 = 10 := by decide +kernel
  have h6 : nestedCoeff 4 2 6 = 45 := by decide +kernel
  have h7 : nestedCoeff 4 2 7 = 70 := by decide +kernel
  have h8 : nestedCoeff 4 2 8 = 35 := by decide +kernel
  norm_num [nestedPoly, Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem shifted_coeff (t d i : ℕ) :
    (shifted t d).coeff i =
      ∑ k ∈ Finset.range (t * d), nestedCoeff t d (k + 1) *
        ((-1 : ℤ) ^ (t * d - (k + 1) - i) * ((t * d - (k + 1)).choose i : ℤ)) := by
  simp only [shifted, nestedPoly, sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

private theorem degree_shifted_le (t d n : ℕ)
    (h : ∀ k ∈ Finset.range (t * d), n < t * d - (k + 1) →
      nestedCoeff t d (k + 1) = 0) : (shifted t d).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [shifted_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hk' : n < t * d - (k + 1)
  · simp [h k hk hk']
  · simp [Nat.choose_eq_zero_of_lt (show t * d - (k + 1) < i by omega)]

private theorem h32_degree : (shifted 3 2).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply degree_shifted_le
    intro k hk hdeg
    have hkr := Finset.mem_range.mp hk
    interval_cases k <;> norm_num at hdeg <;> decide +kernel
  · rw [shifted_coeff]
    decide +kernel

private theorem h32_ends : (shifted 3 2).coeff 0 = 1 ∧ (shifted 3 2).coeff 2 = 6 := by
  simp only [shifted_coeff]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem h38_start : (shifted 3 8).coeff 0 = 1 ∧
    (shifted 3 8).coeff 1 = 140 ∧ (shifted 3 8).coeff 2 = 20485 := by
  simp only [shifted_coeff, nestedCoeff, Nat.choose_eq_fast_choose]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_468413.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let z : ℂ := ⟨-7 / 4, Real.sqrt 7 / 4⟩
    have hquad : (10 : ℂ) * z ^ 2 + 35 * z + 35 = 0 := by
      apply Complex.ext
      · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
        norm_num [z, pow_two, Complex.mul_re, Complex.mul_im]
        nlinarith
      · norm_num [z, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
    have he : ((nestedPoly 4 2).map (Int.castRingHom ℂ)).eval z =
        (z + 1) * ((10 : ℂ) * z ^ 2 + 35 * z + 35) := by
      rw [f42]
      norm_num [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X] <;> ring
    have hz : ((nestedPoly 4 2).map (Int.castRingHom ℂ)).IsRoot z := by
      change ((nestedPoly 4 2).map (Int.castRingHom ℂ)).eval z = 0
      rw [he, hquad, mul_zero]
    have him := h 4 2 (by decide) (by decide) ⟨2, by decide⟩ z hz
    have hp : 0 < z.im := by
      change 0 < Real.sqrt 7 / 4
      positivity
    exact hp.ne' him
  · intro h
    obtain ⟨h0, h2⟩ := h32_ends
    have hlo : (shifted 3 2).natTrailingDegree = 0 :=
      natTrailingDegree_eq_zero.mpr (.inr (by rw [h0]; decide))
    have he := h 3 2 (by decide) (by decide) 0 (Nat.zero_le _)
    norm_num [hlo, h32_degree, h0, h2] at he
  · intro h
    obtain ⟨h0, h1, h2⟩ := h38_start
    have hdeg : 2 ≤ (shifted 3 8).natDegree :=
      le_natDegree_of_ne_zero (by rw [h2]; decide)
    have hi : 1 < (shifted 3 8).natDegree := by omega
    have he := h 3 8 (by decide) (by decide) 1 (by decide) hi
    norm_num [h0, h1, h2] at he
