import OMAStatements.S_oeis_a000232
import Mathlib

-- First solve: @SSmurf (#41926). Statement: @luciusacarr (#36126).
open OMA.S_oeis_a000232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := by
  intro h
  have primeOdd (k : ℕ) (hk : 2 ≤ k) : Odd (T 0 k) := by
    have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k - 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at ht
    exact ((Nat.prime_nth_prime (k - 1)).odd_of_ne_two (ne_of_gt ht)).natCast
  have par (n : ℕ) : Odd (T (n + 1) 1) ∧ ∀ k, 2 ≤ k → Even (T (n + 1) k) := by
    induction n with
    | zero =>
      refine ⟨by norm_num [T, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three], ?_⟩
      intro k hk
      rw [T, even_abs, Int.even_sub']
      simp [primeOdd k hk, primeOdd (k + 1) (by omega)]
    | succ n ih =>
      constructor
      · rw [T, odd_abs, Int.odd_sub']
        simp [ih.1, ih.2 2 le_rfl]
      · intro k hk
        rw [T, even_abs, Int.even_sub]
        simp [ih.2 k hk, ih.2 (k + 1) (by omega)]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have nonneg : 0 ≤ T (m + 1) 1 := abs_nonneg _
  have upper : T (m + 1) 1 ≤ 2 := by
    by_contra hc
    have := Nat.sInf_le (show 1 ∈ {k : ℕ | 1 ≤ k ∧ 2 < T (m + 1) k} from ⟨le_rfl, by omega⟩)
    have := h (m + 1) hn
    unfold a at this
    omega
  obtain ⟨c, hc⟩ := (par m).1
  omega
