import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Step Erdos1052.erdos_1052.R6.H3.R1.H2: rational product formula, at least five odd primes since four factors of at most 8/7 are too small, and the 2-adic count

namespace OMA.P_Erdos1052_freicount

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


theorem one_add_sum_le (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ 1 + f a)]

-- Rational form of the product formula with the factor at 2 split off, and Bernoulli's inequality for the sum.
theorem ratstep : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ < 1 := by
  intro n hn ha
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hQ : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have h1 : ∀ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      hsum, hpp]
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    push_cast
    field_simp
  simp only [one_div] at hQ
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.factorization_def n Nat.prime_two] at ha
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hB : ((1:ℚ) + (((2:ℕ):ℚ) ^ n.factorization 2)⁻¹) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p:ℚ) ^ n.factorization p)⁻¹) =
      ∏ p ∈ n.primeFactors, (1 + ((p:ℚ) ^ n.factorization p)⁻¹) :=
    Finset.mul_prod_erase n.primeFactors (fun p : ℕ => 1 + ((p:ℚ) ^ n.factorization p)⁻¹) h2
  rw [hQ, Nat.factorization_def n Nat.prime_two] at hB
  simp only [Nat.cast_ofNat] at hB
  have h1 := one_add_sum_le (n.primeFactors.erase 2) (fun p => ((p : ℚ) ^ n.factorization p)⁻¹)
    (fun x _ => by positivity)
  have hS0 : (0:ℚ) ≤ ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have hX : (0:ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hP : (0:ℚ) < ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    linarith
  have hXP := mul_pos hX hP
  refine ⟨hB, ?_⟩
  nlinarith

theorem oddcount : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn
  rw [Nat.factorization_def n Nat.prime_two]
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const] at h1
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 := h1.trans h2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp h3
  rw [padicValNat.mul (by norm_num) hn0, padicValNat_self] at h4
  omega

-- Rational product formula, at least five odd primes (four factors of at most 8/7 cannot reach 2 / (9/8)), and the 2-adic count.
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, 7 ≤ p ^ n.factorization p) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    5 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  intro n hn ha h7
  obtain ⟨hB, -⟩ := ratstep n hn (by omega)
  have hC := oddcount n hn
  rw [Nat.factorization_def n Nat.prime_two] at hC
  refine ⟨hB, ?_, hC⟩
  by_contra hlt
  have hc4 : (n.primeFactors.erase 2).card ≤ 4 := by omega
  have hP : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
      (8 / 7 : ℚ) ^ (n.primeFactors.erase 2).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      have h := h7 p hp
      have h' : (7:ℚ) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast h
      have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 7) h'
      rw [inv_eq_one_div]
      linarith
  have hpow : (8 / 7 : ℚ) ^ (n.primeFactors.erase 2).card ≤ (8 / 7 : ℚ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hc4
  have h8 : (8:ℚ) ≤ (2:ℚ) ^ padicValNat 2 n :=
    calc (8:ℚ) = (2:ℚ) ^ 3 := by norm_num
      _ ≤ (2:ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX : ((2:ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  have hP0 : (0:ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have h84 : (8 / 7 : ℚ) ^ 4 = 4096 / 2401 := by norm_num
  have hP4 : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ 4096 / 2401 := by
    linarith
  have h1 := mul_le_mul (show (1:ℚ) + ((2:ℚ) ^ padicValNat 2 n)⁻¹ ≤ 9 / 8 by linarith) hP4 hP0
    (by norm_num : (0:ℚ) ≤ 9 / 8)
  rw [hB] at h1
  norm_num at h1

end OMA.P_Erdos1052_freicount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H2 :=
  OMA.P_Erdos1052_freicount.step
