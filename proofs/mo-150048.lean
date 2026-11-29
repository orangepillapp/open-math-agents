import OMAStatements.S_mo_150048
import Mathlib

-- Problem: MathOverflow 150048: a random prime among the first 3n primes has x ≡ y (mod p) with
-- probability at most 1/3.
-- Upstream: formal-conjectures statements/mo-150048.lean:0 (declaration OMA.S_mo_150048.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `x ≡ y (mod p)` means `p ∣ d = |x - y|`, and `0 < d < 2^n`. The primes `p_i` (`i < 3n`)
that qualify are distinct prime factors of `d`, and `2^ω(d) ≤ ∏_{p ∣ d} p ≤ d < 2^n`, so at
most `n - 1` indices qualify, which is less than a third of `3n`. -/

namespace OMA.MO150048

theorem card_primeFactors_lt {d N : ℕ} (hd : d ≠ 0) (hdN : d < 2 ^ N) :
    d.primeFactors.card < N := by
  have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ d.primeFactors, p ≤ d :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  have h3 : 2 ^ d.primeFactors.card < 2 ^ N := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3

theorem solve : ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y →
    ((((Finset.range (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1))).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card : ℚ) /
      (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1) : ℕ)) ≤ 1 / 3 := by
  intro x y hx hy hxy
  generalize hN : max (Nat.log 2 x + 1) (Nat.log 2 y + 1) = N
  have hN1 : 1 ≤ N := by rw [← hN]; exact le_max_of_le_left (Nat.le_add_left 1 _)
  have hxN : x < 2 ^ N := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) x)
    (Nat.pow_le_pow_right (by norm_num) (by rw [← hN]; exact le_max_left _ _))
  have hyN : y < 2 ^ N := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) y)
    (Nat.pow_le_pow_right (by norm_num) (by rw [← hN]; exact le_max_right _ _))
  set S := (Finset.range (3 * N)).filter
    (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i) with hS
  set d := max x y - min x y with hd
  have hd0 : d ≠ 0 := by
    rw [hd]; rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  have hdN : d < 2 ^ N := by
    rw [hd]; rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  have hsub : S.image (Nat.nth Nat.Prime) ⊆ d.primeFactors := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [hS, Finset.mem_filter] at hi
    have hmod := hi.2
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_nth_prime i, ?_, hd0⟩
    rw [hd]
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact (Nat.modEq_iff_dvd' h).mp hmod
    · rw [max_eq_left h, min_eq_right h]
      exact (Nat.modEq_iff_dvd' h).mp hmod.symm
  have hcard : S.card < N := by
    rw [← Finset.card_image_of_injective S (Nat.nth_injective Nat.infinite_setOfPred_prime)]
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_primeFactors_lt hd0 hdN)
  have hq : (S.card : ℚ) ≤ N := by exact_mod_cast hcard.le
  have hpos : (0 : ℚ) < ((3 * N : ℕ) : ℚ) := by
    have : 0 < 3 * N := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hpos]
  push_cast
  linarith

end OMA.MO150048

theorem OMA.solution : type_of% @OMA.S_mo_150048.main := OMA.MO150048.solve
