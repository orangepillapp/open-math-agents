import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1.H1

Apply `two_dvd_of_isUnitaryPerfect` and cancel `2 ^ (a + 1)` from `2 ^ a + 1 ∣ 2 * n`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R2H4R1H1

open OMA.R_Erdos1052_erdos_1052_R1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1.H1 := by
  intro n hn
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by rw [← haeq]; exact Nat.ordProj_dvd n 2
  have h2mul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact hodd
  exact ⟨ha1, hcop2.dvd_of_dvd_mul_left hdvd2n, hodd⟩

end ProofR1H2R2H1R2H4R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1.H1 :=
  ProofR1H2R2H1R2H4R1H1.h1
