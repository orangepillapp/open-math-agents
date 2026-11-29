import OMAStatements.S_mo_460786
open Finset
open PowerSeries
open OMA.S_mo_460786

private noncomputable def F : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => derivative (R := ℚ) (rhs * F n)

private theorem coeff_F (n q : ℕ) :
    coeff q (F n) = (R n q : ℚ) / (q.factorial : ℚ) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [F, R]
    | succ q => simp [F, R]
  | succ n ih =>
    have hsplit : F (n + 1) =
        derivative (R := ℚ) (F n) +
          derivative (R := ℚ) (X * (F n * exp ℚ)) := by
      simp [F, rhs, add_mul, mul_assoc, mul_comm (exp ℚ) (F n)]
    rw [hsplit, map_add, coeff_derivative, coeff_derivative,
      coeff_succ_X_mul, ih (q + 1), coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => coeff j (F n) * coeff k (exp ℚ))]
    have hsum : ∑ j ∈ range (q + 1),
        coeff j (F n) * coeff (q - j) (exp ℚ) =
        (∑ j ∈ range (q + 1), (q.choose j : ℚ) * (R n j : ℚ)) /
          (q.factorial : ℚ) := by
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [ih j, coeff_exp]
      simp
      have hch : (q.choose j : ℚ) * (j.factorial : ℚ) * ((q - j).factorial : ℚ) =
          (q.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
      have hqfac : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hjfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hqjfac : ((q - j).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - j))
      field_simp
      rw [← hch]
      ring
    rw [hsum]
    have hqfac : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    simp only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    field_simp
    ring

private theorem iterate_deriv_A (A : PowerSeries ℚ) (hA0 : A.constantCoeff = 0)
    (hAd : derivative (R := ℚ) A = rhs.subst A) (n : ℕ) :
    (derivative (R := ℚ))^[n + 1] A = (rhs * F n).subst A := by
  induction n with
  | zero =>
    simp [F, hAd]
  | succ n ih =>
    have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
    rw [Function.iterate_succ_apply', ih, derivative_subst hA, hAd,
      ← subst_mul hA, mul_comm (rhs) (F (n + 1))]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_460786.main := by
  intro A hA0 hAd n
  have hiter := iterate_deriv_A A hA0 hAd n
  have hc := congrArg constantCoeff hiter
  rw [constantCoeff_iterate_derivative] at hc
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hsubst : ∀ g : PowerSeries ℚ, constantCoeff (g.subst A) = g.constantCoeff := by
    intro g
    have hsub : constantCoeff (g - C g.constantCoeff) = 0 := by
      rw [map_sub, constantCoeff_C, sub_self]
    have h0 : constantCoeff ((g - C g.constantCoeff).subst A) = 0 :=
      constantCoeff_subst_eq_zero hA0 _ hsub
    have hC : constantCoeff ((C g.constantCoeff).subst A) =
        g.constantCoeff := by
      rw [subst_C]
      exact constantCoeff_C g.constantCoeff
    have hg : g = C g.constantCoeff + (g - C g.constantCoeff) := by ring
    conv_lhs => rw [hg, subst_add hA, map_add, hC, h0, add_zero]
  rw [hsubst, map_mul] at hc
  have hrhs : constantCoeff rhs = 1 := by
    simp [rhs]
  have hFn : constantCoeff (F n) = (R n 0 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_F]
    simp
  rw [hrhs, hFn, one_mul] at hc
  exact hc.symm
