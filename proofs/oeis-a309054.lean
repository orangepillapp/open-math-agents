import OMAStatements.S_oeis_a309054

open Finset OMA.S_oeis_a309054 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309054.main := by
  let S (m : ℕ) := ∑ n ∈ Ico (-(m : ℤ)) m, (aZ n + 1)
  -- Expanding the symmetric interval by one adds just its two endpoints.
  have step (m : ℕ) : S (m + 1) = S m + (a (m + 1) + 1) + (a m + 1) := by
    dsimp [S]
    rw [← sum_Ico_add_eq_sum_Ico_add_one (show -((m : ℤ) + 1) ≤ m by omega),
      ← insert_Ico_add_one_left_eq_Ico (show -((m : ℤ) + 1) < m by omega),
      sum_insert (by simp)]
    simp [aZ]
    rw [show (-1 + -(m : ℤ)).natAbs = m + 1 by omega]
    omega
  have a0 (m : ℕ) : a (3 * m) = 1 := by
    cases m with
    | zero => simp [a]
    | succ m => rw [show 3 * (m + 1) = 3 * m + 1 + 2 by omega, a, if_pos (by omega)]
  have a1 (m : ℕ) : a (3 * m + 1) = 2 * a (m + 1) := by
    cases m with
    | zero => simp [a]
    | succ m =>
      rw [show 3 * (m + 1) + 1 = 3 * m + 2 + 2 by omega, a, if_neg (by omega),
        if_neg (by omega)]
      congr 2
      omega
  have a2 (m : ℕ) : a (3 * m + 2) = 2 * a m := by
    rw [a, if_neg (by omega), if_pos (by omega)]
    congr 2
    omega
  -- The three consecutive expansions at 3 * m add four times the expansion at m.
  have scale (m : ℕ) : S (3 * m) = 4 * S m := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega, step, step, step, ih, step]
      simp only [show 3 * m + 1 + 1 + 1 = 3 * (m + 1) by omega,
        show 3 * m + 1 + 1 = 3 * m + 2 by omega, a0, a1, a2]
      omega
  intro m
  simpa only [S, Nat.cast_mul, Nat.cast_ofNat] using scale m
