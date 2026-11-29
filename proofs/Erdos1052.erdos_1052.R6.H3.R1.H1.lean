import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Step Erdos1052.erdos_1052.R6.H3.R1.H1: an odd prime power that is 1 mod 3 is 1 mod 6 and at least 7, and for p = 2 mod 3 the exponent is even so 1 + p ^ e is twice an odd number

namespace OMA.P_Erdos1052_mod6shape

lemma two_pow_odd_mod (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [h]
    omega

-- An odd prime power that is 1 mod 3 is 1 mod 6 and at least 7; if p is 2 mod 3 its exponent is even, and then
-- 1 + p ^ e is twice an odd number.
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧
      p ^ n.factorization p % 6 = 1 ∧
      (p % 3 = 2 → Even (n.factorization p) ∧ 2 ≤ n.factorization p ∧
        (1 + p ^ n.factorization p).factorization 2 = 1) := by
  intro n _ _ _ h3 p hp
  have hp2 := (Finset.mem_erase.mp hp).1
  have hpm := (Finset.mem_erase.mp hp).2
  obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hpm
  have he1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn0 hpd
  have hx3 := h3 p hpm hp2
  obtain ⟨j, hj⟩ : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
  have hp3 : 2 ≤ p := hpp.two_le
  refine ⟨by omega, by omega, fun hmod => ?_⟩
  have hev : Even (n.factorization p) := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
    rw [hk, Nat.pow_mod, hmod, two_pow_odd_mod] at hx3
    omega
  obtain ⟨r, hr⟩ := hev
  obtain ⟨k, hk⟩ : Odd (p ^ r) := (hpp.odd_of_ne_two hp2).pow
  have hx : 1 + p ^ n.factorization p = 2 * (2 * (k * k + k) + 1) := by
    rw [hr, pow_add, hk]
    ring
  have hf : (2 * (2 * (k * k + k) + 1)).factorization 2 =
      1 + (2 * (k * k + k) + 1).factorization 2 := by
    rw [Nat.factorization_mul two_ne_zero (Nat.succ_ne_zero _), Finsupp.add_apply,
      Nat.prime_two.factorization_self]
  have hz : (2 * (k * k + k) + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  refine ⟨⟨r, hr⟩, by omega, ?_⟩
  rw [hx]
  omega

end OMA.P_Erdos1052_mod6shape

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H1 :=
  OMA.P_Erdos1052_mod6shape.step
