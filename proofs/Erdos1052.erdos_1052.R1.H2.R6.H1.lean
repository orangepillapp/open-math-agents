import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R6.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R6
-- Credit: @Hankyone
--
-- If an odd prime q divides a and 2^a + 1, then q^2 divides 2^a + 1.  Write a = q b.  By
-- Fermat's little theorem 2^a = (2^b)^q = 2^b modulo q, so q divides 2^b + 1.  Lifting the
-- exponent for (2^b)^q + 1^q (Mathlib's padicValNat.pow_add_pow) gives
-- v_q(2^a + 1) = v_q(2^b + 1) + v_q(q) >= 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H1 := by
  intro a q hq hq2 hqa hqd
  haveI := Fact.mk hq
  obtain ⟨b, rfl⟩ := hqa
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  -- q divides 2^b + 1
  have hb : q ∣ 2 ^ b + 1 := by
    have h0 : ((2 ^ (q * b) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h0 ⊢
    rw [mul_comm, pow_mul, ZMod.pow_card] at h0
    exact h0
  have hnd : ¬ q ∣ 2 ^ b := by
    intro h
    have h2 : q ∣ 2 := hq.dvd_of_dvd_pow h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have hval : padicValNat q ((2 ^ b) ^ q + 1 ^ q) =
      padicValNat q (2 ^ b + 1) + padicValNat q q :=
    padicValNat.pow_add_pow hqodd hb hnd hqodd
  have h1 : 1 ≤ padicValNat q (2 ^ b + 1) :=
    one_le_padicValNat_of_dvd (by positivity) hb
  have h2 : padicValNat q q = 1 := padicValNat_self
  have hge : 2 ≤ padicValNat q (2 ^ (q * b) + 1) := by
    have e : 2 ^ (q * b) + 1 = (2 ^ b) ^ q + 1 ^ q := by
      rw [one_pow, ← pow_mul, mul_comm]
    rw [e, hval, h2]
    omega
  exact (padicValNat_dvd_iff_le (by positivity)).mpr hge

