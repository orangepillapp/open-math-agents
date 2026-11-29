import FormalConjectures.ErdosProblems.«311»

/-! Multiplying by the least common multiple turns each nonzero difference into a nonzero integer. -/

-- Original proof by @ashnewmanjones.
open Finset

theorem OMA.solution : type_of% @Erdos311.delta_ge_inv_lcm := by
  intro N
  set L := (Icc 1 N).lcm id
  have hL : (0 : ℝ) < L := by
    exact_mod_cast Nat.pos_of_ne_zero (by simp [L, Finset.lcm_eq_zero_iff])
  unfold Erdos311.delta
  refine le_csInf ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩ ?_
  rintro x ⟨hx, A, hA, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = L * (1 - ∑ n ∈ A, (1 : ℝ) / n) := by
    refine ⟨L - ((∑ n ∈ A, L / n : ℕ) : ℤ), ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum, mul_sub, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    rw [Nat.cast_div_charZero (show n ∣ L from dvd_lcm (f := id) (hA hn))]
    ring
  rw [div_le_iff₀ hL, mul_comm, ← abs_of_pos hL, ← abs_mul, ← hk, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (by rintro rfl; exact hx (abs_eq_zero.2 (by simpa [hL.ne'] using hk.symm)))
