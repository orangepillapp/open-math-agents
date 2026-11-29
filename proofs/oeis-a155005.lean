import OMAStatements.S_oeis_a155005
import Mathlib

/-!
Disproof of the conjecture a(5+5n) = 1125*10^n in OEIS A155005, at n = 3.

The divisors of 1125000 contained in its decimal representation are
1, 2, 5, 12, 25, 50, 125, 250, 500, 1125, 1250, 2500, 5000, 11250, 12500, 25000,
112500, 125000, 1125000: there are 19, not 20. Hence 1125000 is not in the set whose
infimum defines a(20), so a(20) is not 1125000 (if the set is empty its infimum is 0).
The count is checked by `decide` after splitting the divisors of 8 * 9 * 5^6.
-/

namespace OMA.A155005Disproof

open OMA.S_oeis_a155005 Pointwise

theorem c19 : count 1125000 = 19 := by
  unfold count
  rw [show (1125000 : ℕ) = 8 * 9 * 15625 by norm_num, Nat.divisors_mul, Nat.divisors_mul,
    show (15625 : ℕ) = 5 ^ 6 by norm_num, Nat.divisors_prime_pow (by norm_num)]
  decide +kernel

theorem a20 : a 20 ≠ 1125000 := by
  unfold a
  intro h
  by_cases hne : ({m : ℕ | 0 < m ∧ count m = 20} : Set ℕ).Nonempty
  · have hm := Nat.sInf_mem hne
    rw [h] at hm
    have := hm.2
    rw [c19] at this
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at h
    omega

end OMA.A155005Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a155005.main) := by
  intro h
  exact OMA.A155005Disproof.a20 (by simpa using h 3 (by norm_num))
