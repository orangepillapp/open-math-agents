import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4
-- Credit: @weed1231
-- Uses the balance equation prod_eq_two_mul of the merged reduction Erdos1052.erdos_1052.R1.H2.R1
-- by adammcarter.

namespace OMA.Weed1052OddShifts

theorem three_le_ordCompl {p : ℕ} (hp : p + 1 ≠ 2 ^ (p + 1).factorization 2) :
    3 ≤ (p + 1) / 2 ^ (p + 1).factorization 2 := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hc := Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
  have h0 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; omega
  have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := by
    intro h1; rw [h1, mul_one] at h; exact hp h.symm
  have h2 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 2 := by
    intro h2; rw [h2] at hc; exact absurd hc (by decide)
  generalize (p + 1) / 2 ^ (p + 1).factorization 2 = k at h0 h1 h2 ⊢
  omega

theorem key {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    3 ^ (((n.primeFactors.erase 2) \ S).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ n / 2 ^ padicValNat 2 n := by
  set T := ((n.primeFactors.erase 2) \ S).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2) with hTdef
  have hn0 : n ≠ 0 := hn.2.ne'
  have hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p = 1 ∧
      p + 1 ≠ 2 ^ (p + 1).factorization 2 := by
    intro p hp
    rw [hTdef, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase] at hp
    obtain ⟨⟨⟨hp2, hpn⟩, hpS⟩, hpo⟩ := hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hge : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpn)
    have hlt : ¬ 2 ≤ n.factorization p := by
      intro h2
      exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    exact ⟨hpn, by omega, hpo⟩
  set o : ℕ → ℕ := fun p => (p + 1) / 2 ^ (p + 1).factorization 2 with hodef
  have hdvd1 : ∏ p ∈ T, o p ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [(hT p hp).2.1, pow_one, add_comm]
    exact Nat.ordCompl_dvd _ _
  have hsub : T ⊆ n.primeFactors := fun p hp => (hT p hp).1
  have hdvd2 : ∏ p ∈ T, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hsplit : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 2) (n := n))]
    ring
  have hcop : Nat.Coprime (∏ p ∈ T, o p) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    intro p _
    exact (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm
  have hdm : ∏ p ∈ T, o p ∣ n / 2 ^ padicValNat 2 n := by
    have := hdvd1.trans hdvd2
    rw [hsplit] at this
    exact hcop.dvd_of_dvd_mul_left this
  have hpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)
  calc 3 ^ T.card = ∏ _p ∈ T, 3 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ T, o p :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => three_le_ordCompl (hT p hp).2.2)
    _ ≤ n / 2 ^ padicValNat 2 n := Nat.le_of_dvd hpos hdm

end OMA.Weed1052OddShifts

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H1 := by
  intro n hn S hS
  exact OMA.Weed1052OddShifts.key hn hS
