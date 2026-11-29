import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro n hn
  let a := padicValNat 2 n
  let m := n / 2 ^ a
  have hpow : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hdiv : (2 : ℕ) ^ a ∣ n := pow_padicValNat_dvd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hdiv) (by positivity)
  have heq : 2 ^ a * m = n := Nat.mul_div_cancel' hdiv
  have hsupport : n.primeFactors = (2 ^ a).primeFactors ∪ m.primeFactors := by
    rw [← heq, Nat.primeFactors_mul hpow hm.ne']
  have htwo : (2 ^ a).primeFactors.card ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.card_singleton]
  have hcard := Finset.card_union_le (2 ^ a).primeFactors m.primeFactors
  change n.primeFactors.card ≤ m.primeFactors.card + 1
  rw [hsupport]
  omega
