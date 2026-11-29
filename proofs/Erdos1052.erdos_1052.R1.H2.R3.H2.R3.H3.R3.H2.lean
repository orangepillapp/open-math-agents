import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R3
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro n hn hprod
  have hdvd1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have : Even (1 + p ^ n.factorization p) := by
      rw [add_comm]; exact hodd.add_one
    exact even_iff_two_dvd.mp this
  have hdvd2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := hprod ▸ hdvd1.trans hdvd2
  have h2n : (2 * n) ≠ 0 := by omega
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp hdvd
  rw [Nat.factorization_mul (by norm_num) (by omega)] at hle
  simp [Nat.prime_two.factorization_self] at hle
  omega
