import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R4
-- Credit: @Hankyone

open Finset

namespace OMA.E396R1H2R4H1

/-- The central binomial recurrence `(n + 1) C(2n + 2, n + 1) = 2 (2n + 1) C(2n, n)` telescoped
over a block of length `L`. -/
theorem shift_identity (m : ℕ) : ∀ L : ℕ,
    (m + L).descFactorial L * (m + L).centralBinom =
      2 ^ L * (∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * m.centralBinom := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have e1 := Nat.succ_mul_centralBinom_succ (m + L)
    change (m + L + 1).descFactorial (L + 1) * (m + L + 1).centralBinom =
      2 ^ (L + 1) * (∏ i ∈ Finset.range (L + 1), (2 * (m + i) + 1)) * m.centralBinom
    rw [Nat.succ_descFactorial_succ, Finset.prod_range_succ, pow_succ]
    calc (m + L + 1) * (m + L).descFactorial L * (m + L + 1).centralBinom
        = (m + L).descFactorial L * ((m + L + 1) * (m + L + 1).centralBinom) := by ring
      _ = (m + L).descFactorial L * (2 * (2 * (m + L) + 1) * (m + L).centralBinom) := by rw [e1]
      _ = 2 * (2 * (m + L) + 1) * ((m + L).descFactorial L * (m + L).centralBinom) := by ring
      _ = 2 * (2 * (m + L) + 1) *
            (2 ^ L * (∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * m.centralBinom) := by rw [ih]
      _ = 2 ^ L * 2 * ((∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * (2 * (m + L) + 1)) *
            m.centralBinom := by ring

end OMA.E396R1H2R4H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H1 := by
  intro m L
  exact OMA.E396R1H2R4H1.shift_identity m L

