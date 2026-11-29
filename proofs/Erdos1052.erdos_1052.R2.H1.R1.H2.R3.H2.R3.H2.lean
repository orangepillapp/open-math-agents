import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3
import Mathlib

/-!
# Combined Unitary-Perfect Euler Balance, 2-Adic, 3-Adic, and Cross-Divisibility Library
-/

-- Credit: @DPS0340 (Euler product adapted from reductions/Erdos1052.erdos_1052.R1.lean, @adammcarter)

namespace Scratch1052Wave9

open Finset
open scoped BigOperators

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem euler_balance :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n ⟨hs, hpos⟩
  refine ⟨hpos, ?_⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

private lemma pow_mod_four_eq_one {p e : ℕ} (hp_odd : p % 2 = 1)
    (hcond : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases hcond with ⟨m, rfl⟩ | hp4
  · have hsq : (p ^ 2) % 4 = 1 := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · rw [sq, Nat.mul_mod, h1]
      · rw [sq, Nat.mul_mod, h3]
    have hpow : p ^ (m + m) = (p ^ 2) ^ m := by ring
    rw [hpow, Nat.pow_mod, hsq, one_pow]
    rfl
  · rw [Nat.pow_mod, hp4, one_pow]
    rfl

theorem v2_eq_one :
    ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
      (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 hcond
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    have h1 := pow_mod_four_eq_one hp_odd hcond
    omega
  set q := (1 + p ^ e) / 2
  have hmul : 1 + p ^ e = 2 * q := by omega
  have hq_odd : ¬ 2 ∣ q := by omega
  have hq0 : q ≠ 0 := by omega
  rw [hmul, Nat.factorization_mul (by norm_num) hq0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hq_odd]

private lemma dvd_three_of_mod3_two_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  rcases he with ⟨k, rfl⟩
  have hsq : (p ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hp3]
  have hpow : p ^ (2 * k + 1) = (p ^ 2) ^ k * p := by ring
  have hmod : (1 + p ^ (2 * k + 1)) % 3 = 0 := by
    rw [hpow, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]
    rfl
  exact Nat.dvd_of_mod_eq_zero hmod

theorem mod3_dichotomy :
    ∀ p e : ℕ,
      (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  refine ⟨fun ⟨hp3, he⟩ => dvd_three_of_mod3_two_odd hp3 he, ?_⟩
  rintro (hp1 | ⟨hp2, ⟨k, rfl⟩⟩) hdvd
  · have hm : (1 + p ^ e) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod, hp1, one_pow]
      rfl
    have hm0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · have hsq : (p ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hp2]
    have hpow : p ^ (k + k) = (p ^ 2) ^ k := by ring
    have hm : (1 + p ^ (k + k)) % 3 = 2 := by
      rw [hpow, Nat.add_mod, Nat.pow_mod, hsq, one_pow]
      rfl
    have hm0 := Nat.mod_eq_zero_of_dvd hdvd
    omega

theorem mod3_class_card_le :
    ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  calc
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
        = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hp3, he⟩ := Finset.mem_filter.mp hp
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
        (dvd_three_of_mod3_two_odd hp3 he)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)

theorem self_coprime_unitary :
    ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e
  refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
  obtain ⟨u, hu⟩ := hr1
  obtain ⟨v, hv⟩ := hr2
  exact hr.not_dvd_one ⟨u - v, by rw [Nat.mul_sub]; omega⟩

theorem odd_prime_count_le_v2 :
    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
      (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hpos hbal
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have hv2_rhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hv2_lhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply]
  have hle_sum : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
        have h2dvd : 2 ∣ 1 + p ^ n.factorization p := by
          have : p ^ n.factorization p % 2 = 1 := by
            rw [Nat.pow_mod, hp_odd, one_pow]
            rfl
          omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hsub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
  have hv2_eq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    rw [← hv2_lhs, hbal, hv2_rhs]
  omega

end Scratch1052Wave9

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R3.H2 := Scratch1052Wave9.odd_prime_count_le_v2
