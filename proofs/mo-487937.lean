import OMAStatements.S_mo_487937
import Mathlib

-- Problem mo-487937: closed form for the coefficients of the recursively defined polynomials rho_n.
-- Upstream: statements/mo-487937.lean (declaration OMA.S_mo_487937.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- The coefficient of z^k in rho_n is C(n+k, 2k). Comparing coefficients in the recursion reduces this to
-- C(i+m+2, 2m+2) = sum_(j=0)^i (j+1) C(i-j+m, 2m), which follows from the hockey-stick identity.

open Polynomial OMA.S_mo_487937


private theorem rho_succ (i : ℕ) : rho (i + 1) =
    1 + ∑ j ∈ Finset.range (i + 1), C ((j : ℤ) + 1) * X * rho (i - j) := by
  rw [rho, Fin.sum_univ_eq_sum_range (fun j => C ((j : ℤ) + 1) * X * rho (i - j))]

private theorem hs (m : ℕ) : ∀ N : ℕ,
    ∑ t ∈ Finset.range (N + 1), (t + m).choose (2 * m) = (N + m + 1).choose (2 * m + 1)
  | 0 => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp only [zero_add, Finset.sum_range_one]
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | N + 1 => by
      rw [Finset.sum_range_succ, hs m N, show N + 1 + m + 1 = (N + m + 1) + 1 by ring,
        Nat.choose_succ_succ (N + m + 1) (2 * m), show N + 1 + m = N + m + 1 by ring]
      ring

private theorem gs (m : ℕ) : ∀ i : ℕ,
    ∑ t ∈ Finset.range (i + 1), (i + 1 - t) * (t + m).choose (2 * m) =
      (i + m + 2).choose (2 * m + 2)
  | 0 => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp only [zero_add, Finset.sum_range_one]
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | i + 1 => by
      have h : ∑ t ∈ Finset.range (i + 1 + 1), (i + 1 + 1 - t) * (t + m).choose (2 * m) =
          ∑ t ∈ Finset.range (i + 1 + 1), (i + 1 - t) * (t + m).choose (2 * m) +
            ∑ t ∈ Finset.range (i + 1 + 1), (t + m).choose (2 * m) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        rw [show i + 1 + 1 - t = (i + 1 - t) + 1 by omega]
        ring
      rw [h, Finset.sum_range_succ (fun t => (i + 1 - t) * (t + m).choose (2 * m)), gs m i,
        hs m (i + 1)]
      simp only [Nat.sub_self, zero_mul, add_zero]
      rw [show i + 1 + m + 2 = (i + m + 2) + 1 by ring,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ (i + m + 2) (2 * m + 1),
        show i + 1 + m + 1 = i + m + 2 by ring]
      ring

private theorem key (i m : ℕ) :
    ∑ j ∈ Finset.range (i + 1), (j + 1) * (i - j + m).choose (2 * m) =
      (i + m + 2).choose (2 * m + 2) := by
  rw [← gs m i, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show i + 1 - 1 - j = i - j by omega, show i - (i - j) = j by omega,
    show i - j + 1 = i + 1 - j by omega]

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k
  rcases n with _ | i
  · rcases k with _ | k
    · simp [rho]
    · rw [rho, coeff_one, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · rw [rho_succ]
    rcases k with _ | m
    · simp [coeff_one, mul_assoc]
    · simp only [coeff_add, coeff_one, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_mul]
      have hsum : ∑ j ∈ Finset.range (i + 1), ((j : ℤ) + 1) * (rho (i - j)).coeff m =
          ∑ j ∈ Finset.range (i + 1), (((j + 1) * (i - j + m).choose (2 * m) : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (i - j) (by omega) m]
        push_cast
        ring
      rw [hsum, ← Nat.cast_sum, key]
      rw [show i + 1 + (m + 1) = i + m + 2 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
      simp

