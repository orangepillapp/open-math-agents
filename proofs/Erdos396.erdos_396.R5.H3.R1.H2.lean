import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5.H3.R1
-- Credit: @futurum-dev

/-! Kummer: the p-adic valuation of C(2n, n) is the number of carry positions, and j is one of them. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H2 := by
  rintro n p hp ⟨j, hj1, hj⟩
  have key2 := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := max (Nat.log p (n + n) + 1) (j + 1)) hp (by omega)
  have hmem : j ∈ (Finset.Ico 1 (max (Nat.log p (n + n) + 1) (j + 1))).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by
      show p ^ j ≤ n % p ^ j + n % p ^ j
      omega⟩
  have hfac : 1 ≤ ((n + n).choose n).factorization p := by
    rw [key2]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (by omega)
