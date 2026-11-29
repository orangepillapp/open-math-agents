import OMAStatements.S_oeis_a253238

-- At n = 102^2, factor the difference for squares. For odd exponents,
-- only the perfect power 7^3 can leave a prime difference.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253238.main) := by
  intro claim
  have subset : {q : ℕ | q < 10404 ∧ (∃ m k : ℕ, 2 ≤ m ∧ 2 ≤ k ∧ m ^ k = q) ∧
      (10404 - q).Prime} ⊆ {343} := by
    rintro q ⟨hq, ⟨m, k, hm, hk, rfl⟩, hp⟩
    have bound (x y : ℕ) (hx : x ≤ m) (hy : y ≤ k) : x ^ y < 10404 :=
      ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans_lt hq
    simp only [Set.mem_singleton_iff]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exfalso
      rw [show m ^ (j + j) = (m ^ j) ^ 2 by ring] at hq hp
      generalize m ^ j = x at hq hp
      rcases lt_or_eq_of_le (show x ≤ 101 by nlinarith) with small | rfl
      · change Nat.Prime ((102 : ℕ) ^ 2 - x ^ 2) at hp
        rw [Nat.sq_sub_sq, Nat.prime_mul_iff] at hp
        omega
      · norm_num at hp
    · have base : m ≤ 21 := by
        by_contra! large
        have := bound 22 3 large (by omega)
        norm_num at this
      have exp : j ≤ 6 := by
        by_contra! large
        have := bound 2 14 hm (by omega)
        norm_num at this
      have low : 1 ≤ j := by omega
      interval_cases m <;> interval_cases j <;> (revert hq hp; norm_num)
  have count := Set.ncard_le_ncard subset (Set.finite_singleton _)
  rw [Set.ncard_singleton] at count
  exact count.not_gt (claim 10404 (by decide))
