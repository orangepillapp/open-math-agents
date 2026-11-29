import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H2

1. `¬ Squarefree (n / 2 ^ a)` supplies an odd repeated prime in `S`.
2. Every prime of `2 ^ a + 1` is odd and divides `2 * n`, giving `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`.
3. Since `1 < 1 + 2 ^ (-a)`, the rational abundancy equation forces the odd abundancy product `< 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H1R3H2R3H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H2 := by
  intro n hn hnsq ha1 S hS hrat
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have hnot2_div : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
    intro hd
    have hpow1 : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rw [pow_succ]
      have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := Nat.mul_div_cancel' h2pow
      conv_rhs => rw [← hmul]
      exact Nat.mul_dvd_mul_left _ hd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
    rw [Nat.factorization_def n Nat.prime_two] at hle
    omega
  have hSne : S.Nonempty := by
    by_contra hnot
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnot2_div ((dvd_mul_right 2 2).trans hsq)
    have hpsq_n : p ^ 2 ∣ n := by
      have hsq' : p ^ 2 ∣ n / 2 ^ padicValNat 2 n := by simpa [pow_two] using hsq
      exact hsq'.trans (Nat.div_dvd_of_dvd h2pow)
    exact hnot ⟨p, (hS p).mpr ⟨hp, hp2, hpsq_n⟩⟩
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left
      (hqdvd.trans hdvd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn0⟩⟩
  have hpos_inv : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hrest_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_pos fun _ _ => by positivity
  have hlt2 : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 := by
    nlinarith only [hrat, hpos_inv, hrest_pos]
  exact ⟨hSne, hsub, hlt2⟩

end ProofR1H2R1H1R3H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H2 :=
  ProofR1H2R1H1R3H2R3H2.h2
