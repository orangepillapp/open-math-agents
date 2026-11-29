import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H2

1. `¬ Squarefree (n / 2 ^ a)` yields an odd repeated prime in `S`.
2. Every prime of `2 ^ a + 1` is odd and has `n.factorization q = 1`, embedding `(2 ^ a + 1).primeFactors`
   into `P` disjointly from `S`.
3. Summing the `≥ 1` 2-adic valuations over `n.primeFactors.erase 2` bounds `card + S.card ≤ a + 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H1R3H2R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro n hn hnsq ha1 S hS hsimp hsum2 hge1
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
  have hsubP : (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqf1 : n.factorization q = 1 := hsimp q hqpr hqdvd
    have hqpf : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    exact Finset.mem_filter.mpr ⟨hqpf, hq2, hqf1⟩
  have hdisj : Disjoint (2 ^ padicValNat 2 n + 1).primeFactors S := by
    refine Finset.disjoint_left.mpr fun q hq1 hqS => ?_
    have hqf1 := (Finset.mem_filter.mp (hsubP hq1)).2.2
    obtain ⟨hqpr, _, hsq⟩ := (hS q).mp hqS
    have hge2 := (hqpr.pow_dvd_iff_le_factorization hn0).mp hsq
    omega
  have hunion_sub : (2 ^ padicValNat 2 n + 1).primeFactors ∪ S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq1 | hqS
    · obtain ⟨hqpf, hq2, _⟩ := Finset.mem_filter.mp (hsubP hq1)
      exact Finset.mem_erase.mpr ⟨hq2, hqpf⟩
    · obtain ⟨hqpr, hq2, hsq⟩ := (hS q).mp hqS
      exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
        ⟨hqpr, (dvd_pow_self q (by decide)).trans hsq, hn0⟩⟩
  have hcard_le : (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 := by
    calc (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card
        = ((2 ^ padicValNat 2 n + 1).primeFactors ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (n.primeFactors.erase 2).card := Finset.card_le_card hunion_sub
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum hge1
      _ = padicValNat 2 n + 1 := hsum2.symm
  exact ⟨hSne, hsubP, hcard_le⟩

end ProofR1H2R1H1R3H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 :=
  ProofR1H2R1H1R3H2R2H2.h2
