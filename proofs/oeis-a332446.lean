import OMAStatements.S_oeis_a332446

/-! The binary recursion handles all numbers congruent to three modulo eight.
Primality is used only to identify the sum of the divisors. -/

open OMA.S_oeis_a332446

private theorem even_arg (n : ℕ) : A087808 (2 * n) = 2 * A087808 n := by
  conv_lhs => rw [A087808]
  split
  · have hn : n = 0 := by omega
    simp [hn, A087808]
  · simp

private theorem odd_arg (n : ℕ) : A087808 (2 * n + 1) = A087808 n + 1 := by
  conv_lhs => rw [A087808]
  simp [show (2 * n + 1) / 2 = n by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a332446.main := by
  intro p hp hr
  refine ⟨hp.pos, ?_⟩
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  set k := p / 8 with hk
  have left : 1 + p = 2 * (2 * (2 * k + 1)) := by omega
  have right : p = 2 * (2 * (2 * k) + 1) + 1 := by omega
  rw [left, even_arg, even_arg, odd_arg, even_arg, right, odd_arg, odd_arg, even_arg]
  omega
