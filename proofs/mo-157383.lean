import OMAStatements.S_mo_157383
import Mathlib

open scoped BigOperators
open OMA.S_mo_157383

namespace Mo157383Proof

theorem fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

noncomputable def signed (x : ℂ) (f : ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ (n - k) * f k / ((x - (k : ℂ)) * (k.factorial : ℂ) * ((n - k).factorial : ℂ))

noncomputable def increment (f : ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ (n - k) * f k / ((k.factorial : ℂ) * ((n - k).factorial : ℂ))

theorem falling_succ (x : ℂ) (n : ℕ) :
    falling x (n + 1) = falling x n * (x - (n : ℂ)) :=
  Finset.prod_range_succ _ _

theorem newton_eq (x : ℂ) (hx : ∀ k : ℕ, x ≠ (k : ℂ)) (f : ℕ → ℂ) (n : ℕ) :
    newton x f n = falling x (n + 1) * ∑ k ∈ Finset.range (n + 1), signed x f n k := by
  induction n with
  | zero =>
    simp [newton, falling, signed]
    field_simp [show x ≠ 0 by simpa using hx 0]
  | succ n ih =>
    have hNext : newton x f (n + 1) = newton x f n +
        falling x (n + 1) * (∑ k ∈ Finset.range (n + 2), increment f (n + 1) k) := by
      unfold newton
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      calc
        _ = (((n + 1).factorial : ℂ) / ((n + 1).factorial : ℂ)) *
            (falling x (n + 1) * increment f (n + 1) k) := by
          unfold increment
          ring
        _ = _ := by rw [div_self (fact_ne (n + 1)), one_mul]
    have hTerm (k : ℕ) (hk : k ≤ n) :
        (x - ((n + 1 : ℕ) : ℂ)) * signed x f (n + 1) k =
          signed x f n k + increment f (n + 1) k := by
      have hShift : n + 1 - k = (n - k) + 1 := by omega
      have hSucc : ((n : ℂ) - (k : ℂ) + 1) ≠ 0 := by
        rw [← Nat.cast_sub hk, ← Nat.cast_succ]
        exact_mod_cast Nat.succ_ne_zero (n - k)
      simp only [signed, increment, hShift, pow_succ, Nat.factorial_succ, Nat.cast_succ,
        Nat.cast_mul, Nat.cast_sub hk]
      field_simp [sub_ne_zero.mpr (hx k), fact_ne, hSucc]
      ring
    have hLast : (x - ((n + 1 : ℕ) : ℂ)) * signed x f (n + 1) (n + 1) =
        increment f (n + 1) (n + 1) := by
      simp only [signed, increment, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero,
        Nat.cast_one, mul_one]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr (hx (n + 1)))]
    have hRec :
        (x - ((n + 1 : ℕ) : ℂ)) * (∑ k ∈ Finset.range (n + 2), signed x f (n + 1) k) =
          (∑ k ∈ Finset.range (n + 1), signed x f n k) +
          (∑ k ∈ Finset.range (n + 2), increment f (n + 1) k) := by
      rw [Finset.mul_sum, Finset.sum_range_succ
        (f := fun k => (x - ((n + 1 : ℕ) : ℂ)) * signed x f (n + 1) k),
        Finset.sum_range_succ (f := increment f (n + 1)), ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact hTerm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [hNext, ih, falling_succ x (n + 1), mul_assoc, hRec, mul_add]

theorem rational_eq (x : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    rationalSum x f n = falling x (n + 1) * ∑ k ∈ Finset.range (n + 1), signed x f n k := by
  unfold rationalSum
  rw [falling_succ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  calc
    _ = ((n.factorial : ℂ) / (n.factorial : ℂ)) *
        ((falling x n * (x - (n : ℂ))) * signed x f n k) := by
      unfold signed
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [div_self (fact_ne n), one_mul]

theorem newton_one (x : ℂ) (n : ℕ) : newton x (fun _ => 1) n = 1 := by
  have hInner (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1) ^ (m - k) * 1) =
        if m = 0 then 1 else 0 := by
    calc
      _ = (1 + (-1) : ℂ) ^ m := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_comm]
      _ = _ := by cases m <;> simp
  unfold newton
  rw [Finset.sum_eq_single 0]
  · simp [falling]
  · intro m _ hm
    rw [hInner, if_neg hm, mul_zero]
  · simp

theorem main :
    ∀ (f : ℕ → ℂ) (x : ℂ), (∀ k : ℕ, x ≠ (k : ℂ)) →
      ∀ n : ℕ, newton x f n = rationalSum x f n ∧
        rationalSum x f n = barycentric x f n := by
  intro f x hx n
  have h12 (g : ℕ → ℂ) : newton x g n = rationalSum x g n :=
    (newton_eq x hx g n).trans (rational_eq x g n).symm
  have hSign (k : ℕ) (hk : k ≤ n) :
      (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
    calc
      _ = (-1 : ℂ) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by
        rw [← mul_pow]
        norm_num
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  let C : ℂ := falling x (n + 1) * (-1) ^ n
  have hFactor (g : ℕ → ℂ) :
      rationalSum x g n = C * (∑ k ∈ Finset.range (n + 1), baryWeight x n k * g k) := by
    rw [rational_eq x, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [signed, hSign k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    unfold C baryWeight
    ring
  have hDen : C * (∑ k ∈ Finset.range (n + 1), baryWeight x n k) = 1 := by
    simpa only [mul_one] using
      (hFactor (fun _ => 1)).symm.trans ((h12 (fun _ => 1)).symm.trans (newton_one x n))
  refine ⟨h12 f, ?_⟩
  unfold barycentric
  have hDenNe : (∑ k ∈ Finset.range (n + 1), baryWeight x n k) ≠ 0 := by
    intro h
    simp [h] at hDen
  apply (eq_div_iff hDenNe).2
  rw [hFactor]
  calc
    _ = (C * (∑ k ∈ Finset.range (n + 1), baryWeight x n k)) *
        (∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k) := by ring
    _ = _ := by rw [hDen, one_mul]

end Mo157383Proof

theorem OMA.solution : type_of% @OMA.S_mo_157383.main := Mo157383Proof.main
