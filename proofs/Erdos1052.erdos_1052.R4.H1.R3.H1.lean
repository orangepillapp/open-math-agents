import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R3
-- Credit: @Hankyone
--
-- In a unitary perfect number n, the primes p = 2 mod 3 with odd exponent e are at most as many
-- as the exponent of 3 in n: each factor 1 + p^e of the product formula
-- prod (1 + p^e) = 2 n is divisible by 3, and 3 does not divide 2.
--
-- The product formula used here is the lemma balance_eq of the merged reduction
-- reductions/Erdos1052.erdos_1052.R4.lean (by @vsolano9), which this file's reduction imports.

namespace OMA.E1052R4H1R3H1

lemma three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, h4]
  exact Nat.dvd_of_mod_eq_zero (by omega)

end OMA.E1052R4H1R3H1

open OMA.E1052R4H1R3H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have h3 : ∀ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
      3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨-, hp2, hodd⟩ := Finset.mem_filter.mp hp
    exact three_dvd_one_add_pow hp2 hodd
  have hdvd : 3 ^ (n.primeFactors.filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h3).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne'] at hle
  have h32 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  omega

