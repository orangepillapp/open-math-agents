import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An odd abundant multiple of 45 and 19 whose prime factors all lie in {3, 5, 19, 89}
and which is divisible by 89 is a multiple of one of three pseudoperfect numbers. -/

namespace Band89

open ArithmeticFunction

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e + p ^ (e + 1)

theorem powSum_eq (p e : ℕ) : powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, Finset.sum_range_succ, ih]

theorem powSum_closed (p e : ℕ) (hp : 1 ≤ p) : powSum p e * (p - 1) = p ^ (e + 1) - 1 := by
  simpa [powSum_eq] using geom_sum_mul_of_one_le hp (e + 1)

theorem powSum_eq_of_closed {p e v : ℕ} (hp : 1 < p) (hv : v * (p - 1) = p ^ (e + 1) - 1) :
    powSum p e = v := by
  have h := powSum_closed p e (le_of_lt hp)
  have : powSum p e * (p - 1) = v * (p - 1) := by rw [h, hv]
  exact Nat.mul_right_cancel (by omega : 0 < p - 1) this

def N (a b c e : ℕ) : ℕ := 3 ^ a * 5 ^ b * 19 ^ c * 89 ^ e

def S (a b c e : ℕ) : ℕ := powSum 3 a * powSum 5 b * powSum 19 c * powSum 89 e

theorem sigma_pow {p e : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply_prime_pow hp, powSum_eq]

theorem prime_five : Nat.Prime 5 := by norm_num

theorem prime_nineteen : Nat.Prime 19 := by norm_num

theorem prime_eighty_nine : Nat.Prime 89 := by norm_num

theorem sigma_N (a b c e : ℕ) : ArithmeticFunction.sigma 1 (N a b c e) = S a b c e := by
  unfold N S
  have h3 := sigma_pow (p := 3) (e := a) Nat.prime_three
  have h5 := sigma_pow (p := 5) (e := b) prime_five
  have h19 := sigma_pow (p := 19) (e := c) prime_nineteen
  have h89 := sigma_pow (p := 89) (e := e) prime_eighty_nine
  have c35 := Nat.coprime_pow_primes a b Nat.prime_three prime_five (by norm_num)
  have c319 := Nat.coprime_pow_primes a c Nat.prime_three prime_nineteen (by norm_num)
  have c519 := Nat.coprime_pow_primes b c prime_five prime_nineteen (by norm_num)
  have c389 := Nat.coprime_pow_primes a e Nat.prime_three prime_eighty_nine (by norm_num)
  have c589 := Nat.coprime_pow_primes b e prime_five prime_eighty_nine (by norm_num)
  have c1989 := Nat.coprime_pow_primes c e prime_nineteen prime_eighty_nine (by norm_num)
  have cm19 : Nat.Coprime (3 ^ a * 5 ^ b) (19 ^ c) := c319.mul_left c519
  have cm89 : Nat.Coprime (3 ^ a * 5 ^ b * 19 ^ c) (89 ^ e) :=
    (c389.mul_left c589).mul_left c1989
  have hsigma89 :
      ArithmeticFunction.sigma 1 ((3 ^ a * 5 ^ b * 19 ^ c) * 89 ^ e) =
        ArithmeticFunction.sigma 1 (3 ^ a * 5 ^ b * 19 ^ c) *
          ArithmeticFunction.sigma 1 (89 ^ e) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cm89
  have hsigma19 :
      ArithmeticFunction.sigma 1 ((3 ^ a * 5 ^ b) * 19 ^ c) =
        ArithmeticFunction.sigma 1 (3 ^ a * 5 ^ b) * ArithmeticFunction.sigma 1 (19 ^ c) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cm19
  have hsigma35 :
      ArithmeticFunction.sigma 1 (3 ^ a * 5 ^ b) =
        ArithmeticFunction.sigma 1 (3 ^ a) * ArithmeticFunction.sigma 1 (5 ^ b) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c35
  have hassoc : 3 ^ a * 5 ^ b * 19 ^ c * 89 ^ e = (3 ^ a * 5 ^ b * 19 ^ c) * 89 ^ e := by ac_rfl
  have hassoc2 : 3 ^ a * 5 ^ b * 19 ^ c = (3 ^ a * 5 ^ b) * 19 ^ c := by ac_rfl
  rw [hassoc, hsigma89, hassoc2, hsigma19, hsigma35, h3, h5, h19, h89]

theorem index_closed {p e : ℕ} (hp : 1 < p) :
    (powSum p e : ℚ) / (p : ℚ) ^ e =
      ((p : ℚ) ^ (e + 1) - 1) / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
  have h := powSum_closed p e (le_of_lt hp)
  have hcast : (powSum p e : ℚ) * ((p - 1 : ℕ) : ℚ) = ((p ^ (e + 1) - 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  have hden : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hnum : ((p ^ (e + 1) - 1 : ℕ) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < p)), Nat.cast_one, Nat.cast_pow]
  have hden0 : ((p : ℚ) - 1) * (p : ℚ) ^ e ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp.ne')) (by positivity)
  have hpow0 : (p : ℚ) ^ e ≠ 0 := by positivity
  rw [div_eq_div_iff hpow0 hden0]
  calc (powSum p e : ℚ) * (((p : ℚ) - 1) * (p : ℚ) ^ e)
      = (powSum p e : ℚ) * ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ e := by rw [← hden]; ring
    _ = ((p ^ (e + 1) - 1 : ℕ) : ℚ) * (p : ℚ) ^ e := by rw [hcast]
    _ = ((p : ℚ) ^ (e + 1) - 1) * (p : ℚ) ^ e := by rw [hnum]

theorem index_le_limit {p e : ℕ} (hp : 1 < p) :
    (powSum p e : ℚ) / (p : ℚ) ^ e ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  rw [powSum_eq]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem powSum_step (p e : ℕ) (hp : 1 < p) :
    powSum p e * p ^ (e + 1) ≤ powSum p (e + 1) * p ^ e := by
  have hle : powSum p e * (p - 1) ≤ p ^ (e + 1) := by
    rw [powSum_closed p e (le_of_lt hp)]
    exact Nat.sub_le _ _
  have hle' : powSum p e * (p - 1) * p ^ e ≤ p ^ (e + 1) * p ^ e :=
    Nat.mul_le_mul_right _ hle
  have hsplit : p ^ e * p = (p - 1) * p ^ e + p ^ e := by
    have hp' : p = p - 1 + 1 := by omega
    conv_lhs => arg 2; rw [hp']
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p ^ e) (p - 1)]
  calc powSum p e * p ^ (e + 1)
      = powSum p e * (p ^ e * p) := by rw [pow_succ]
    _ = powSum p e * ((p - 1) * p ^ e + p ^ e) := by rw [hsplit]
    _ = powSum p e * (p - 1) * p ^ e + powSum p e * p ^ e := by ring
    _ ≤ p ^ (e + 1) * p ^ e + powSum p e * p ^ e := Nat.add_le_add_right hle' _
    _ = powSum p (e + 1) * p ^ e := by rw [powSum, Nat.add_mul, Nat.add_comm]

theorem index_succ {p e : ℕ} (hp : 1 < p) :
    (powSum p e : ℚ) / (p : ℚ) ^ e ≤ (powSum p (e + 1) : ℚ) / (p : ℚ) ^ (e + 1) := by
  have hmul := powSum_step p e hp
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have h0 : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp0 _
  have h1 : (0 : ℚ) < (p : ℚ) ^ (e + 1) := pow_pos hp0 _
  rw [div_le_div_iff₀ h0 h1]
  exact_mod_cast hmul

theorem index_mono {p e e' : ℕ} (hp : 1 < p) (h : e ≤ e') :
    (powSum p e : ℚ) / (p : ℚ) ^ e ≤ (powSum p e' : ℚ) / (p : ℚ) ^ e' := by
  induction e' with
  | zero =>
    obtain rfl : e = 0 := by omega
    exact le_rfl
  | succ e' ih =>
    by_cases hle : e ≤ e'
    · exact (ih hle).trans (index_succ hp)
    · have : e = e' + 1 := by omega
      simp [this]

theorem index_nonneg (p e : ℕ) (hp : 1 ≤ p) : 0 ≤ (powSum p e : ℚ) / (p : ℚ) ^ e :=
  div_nonneg (by exact_mod_cast Nat.zero_le _) (by positivity)

theorem abundancy_eq (a b c e : ℕ) :
    (N a b c e).abundancyIndex =
      (powSum 3 a : ℚ) / 3 ^ a * ((powSum 5 b : ℚ) / 5 ^ b) *
        ((powSum 19 c : ℚ) / 19 ^ c) * ((powSum 89 e : ℚ) / 89 ^ e) := by
  have hσ : (ArithmeticFunction.sigma 1 (N a b c e) : ℚ) = S a b c e := by exact_mod_cast sigma_N a b c e
  rw [Nat.abundancyIndex, ← sigma_one_apply, hσ]
  unfold S N
  push_cast
  field_simp

theorem not_abundant_of_le {a b c e : ℕ} (h : (N a b c e).abundancyIndex ≤ 2) :
    ¬ (N a b c e).Abundant := by
  rw [Nat.abundant_iff_two_lt_abundancyIndex]
  exact not_lt.mpr h

theorem abundancy_le_four {a b c e : ℕ} {A B C E : ℚ}
    (ha : (powSum 3 a : ℚ) / 3 ^ a ≤ A) (hb : (powSum 5 b : ℚ) / 5 ^ b ≤ B)
    (hc : (powSum 19 c : ℚ) / 19 ^ c ≤ C) (he : (powSum 89 e : ℚ) / 89 ^ e ≤ E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (_hE : 0 ≤ E) (hcap : A * B * C * E ≤ 2) :
    (N a b c e).abundancyIndex ≤ 2 := by
  rw [abundancy_eq]
  have i5 := index_nonneg 5 b (by norm_num)
  have i19 := index_nonneg 19 c (by norm_num)
  have i89 := index_nonneg 89 e (by norm_num)
  have hAB := mul_le_mul ha hb i5 hA
  have hABC := mul_le_mul hAB hc i19 (mul_nonneg hA hB)
  exact (mul_le_mul hABC he i89 (mul_nonneg (mul_nonneg hA hB) hC)).trans hcap

theorem limit_eq_three : (3 : ℚ) / ((3 : ℚ) - 1) = 3 / 2 := by norm_num

theorem limit_eq_five : (5 : ℚ) / ((5 : ℚ) - 1) = 5 / 4 := by norm_num

theorem limit_eq_nineteen : (19 : ℚ) / ((19 : ℚ) - 1) = 19 / 18 := by norm_num

theorem limit_eq_eighty_nine : (89 : ℚ) / ((89 : ℚ) - 1) = 89 / 88 := by norm_num

theorem not_abundant_few_three {a b c e : ℕ} (ha : a ≤ 5) : ¬ (N a b c e).Abundant := by
  apply not_abundant_of_le
  have h3 : (powSum 3 a : ℚ) / 3 ^ a ≤ (364 : ℚ) / 243 := by
    calc (powSum 3 a : ℚ) / 3 ^ a ≤ (powSum 3 5 : ℚ) / 3 ^ 5 := index_mono (by norm_num) ha
      _ = ((3 : ℚ) ^ 6 - 1) / (((3 : ℚ) - 1) * 3 ^ 5) := index_closed (by norm_num)
      _ = 364 / 243 := by norm_num
  have h5 : (powSum 5 b : ℚ) / 5 ^ b ≤ (5 : ℚ) / 4 := by
    rw [← limit_eq_five]; exact index_le_limit (by norm_num)
  have h19 : (powSum 19 c : ℚ) / 19 ^ c ≤ (19 : ℚ) / 18 := by
    rw [← limit_eq_nineteen]; exact index_le_limit (by norm_num)
  have h89 : (powSum 89 e : ℚ) / 89 ^ e ≤ (89 : ℚ) / 88 := by
    rw [← limit_eq_eighty_nine]; exact index_le_limit (by norm_num)
  exact abundancy_le_four h3 h5 h19 h89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem not_abundant_few_five {a b c e : ℕ} (hb : b ≤ 3) : ¬ (N a b c e).Abundant := by
  apply not_abundant_of_le
  have h3 : (powSum 3 a : ℚ) / 3 ^ a ≤ (3 : ℚ) / 2 := by
    rw [← limit_eq_three]; exact index_le_limit (by norm_num)
  have h5 : (powSum 5 b : ℚ) / 5 ^ b ≤ (156 : ℚ) / 125 := by
    calc (powSum 5 b : ℚ) / 5 ^ b ≤ (powSum 5 3 : ℚ) / 5 ^ 3 := index_mono (by norm_num) hb
      _ = ((5 : ℚ) ^ 4 - 1) / (((5 : ℚ) - 1) * 5 ^ 3) := index_closed (by norm_num)
      _ = 156 / 125 := by norm_num
  have h19 : (powSum 19 c : ℚ) / 19 ^ c ≤ (19 : ℚ) / 18 := by
    rw [← limit_eq_nineteen]; exact index_le_limit (by norm_num)
  have h89 : (powSum 89 e : ℚ) / 89 ^ e ≤ (89 : ℚ) / 88 := by
    rw [← limit_eq_eighty_nine]; exact index_le_limit (by norm_num)
  exact abundancy_le_four h3 h5 h19 h89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem not_abundant_few_nineteen {a b c e : ℕ} (hc : c ≤ 1) : ¬ (N a b c e).Abundant := by
  apply not_abundant_of_le
  have h3 : (powSum 3 a : ℚ) / 3 ^ a ≤ (3 : ℚ) / 2 := by
    rw [← limit_eq_three]; exact index_le_limit (by norm_num)
  have h5 : (powSum 5 b : ℚ) / 5 ^ b ≤ (5 : ℚ) / 4 := by
    rw [← limit_eq_five]; exact index_le_limit (by norm_num)
  have h19 : (powSum 19 c : ℚ) / 19 ^ c ≤ (20 : ℚ) / 19 := by
    calc (powSum 19 c : ℚ) / 19 ^ c ≤ (powSum 19 1 : ℚ) / 19 := index_mono (by norm_num) hc
      _ = ((19 : ℚ) ^ 2 - 1) / (((19 : ℚ) - 1) * 19) := index_closed (by norm_num)
      _ = 20 / 19 := by norm_num
  have h89 : (powSum 89 e : ℚ) / 89 ^ e ≤ (89 : ℚ) / 88 := by
    rw [← limit_eq_eighty_nine]; exact index_le_limit (by norm_num)
  exact abundancy_le_four h3 h5 h19 h89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem not_abundant_c_two {e : ℕ} : ¬ (N 6 4 2 e).Abundant := by
  apply not_abundant_of_le
  have h3s : powSum 3 6 = 1093 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h5s : powSum 5 4 = 781 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h19s : powSum 19 2 = 381 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h3 : (powSum 3 6 : ℚ) / 3 ^ 6 = (1093 : ℚ) / 729 := by rw [h3s]; norm_num
  have h5 : (powSum 5 4 : ℚ) / 5 ^ 4 = (781 : ℚ) / 625 := by rw [h5s]; norm_num
  have h19 : (powSum 19 2 : ℚ) / 19 ^ 2 = (381 : ℚ) / 361 := by rw [h19s]; norm_num
  have h89 : (powSum 89 e : ℚ) / 89 ^ e ≤ (89 : ℚ) / 88 := by
    rw [← limit_eq_eighty_nine]; exact index_le_limit (by norm_num)
  exact abundancy_le_four (le_of_eq h3) (le_of_eq h5) (le_of_eq h19) h89
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem not_abundant_e_one {c : ℕ} : ¬ (N 6 4 c 1).Abundant := by
  apply not_abundant_of_le
  have h3s : powSum 3 6 = 1093 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h5s : powSum 5 4 = 781 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h89s : powSum 89 1 = 90 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h3 : (powSum 3 6 : ℚ) / 3 ^ 6 = (1093 : ℚ) / 729 := by rw [h3s]; norm_num
  have h5 : (powSum 5 4 : ℚ) / 5 ^ 4 = (781 : ℚ) / 625 := by rw [h5s]; norm_num
  have h19 : (powSum 19 c : ℚ) / 19 ^ c ≤ (19 : ℚ) / 18 := by
    rw [← limit_eq_nineteen]; exact index_le_limit (by norm_num)
  have h89 : (powSum 89 1 : ℚ) / 89 ^ 1 = (90 : ℚ) / 89 := by rw [h89s]; norm_num
  exact abundancy_le_four (le_of_eq h3) (le_of_eq h5) h19 (le_of_eq h89)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem dvd_and_lt {d k n : ℕ} (hd : 0 < d) (hk : 1 < k) (heq : d * k = n) : d ∣ n ∧ d < n := by
  refine ⟨⟨k, heq.symm⟩, ?_⟩
  calc d = d * 1 := by rw [Nat.mul_one]
    _ < d * k := Nat.mul_lt_mul_of_pos_left hk hd
    _ = n := heq

theorem sum_nodup_toFinset {ds : List ℕ} (hnd : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hd), List.sum_cons, ih hnd]

theorem excess_pseudoperfect {n : ℕ} {ds : List ℕ} (hn : 0 < n) (hnd : ds.Nodup)
    (hdiv : ∀ d ∈ ds, d ∣ n ∧ d < n) (hσ : ArithmeticFunction.sigma 1 n = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hsum : ∑ d ∈ ds.toFinset, d = ds.sum := sum_nodup_toFinset hnd
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [hsum] at hdiff
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at hsplit
  omega

theorem pseudoperfect_multiple {d n : ℕ} (hdvd : d ∣ n) (hn : 0 < n) (h : d.Pseudoperfect) :
    n.Pseudoperfect := by
  rcases h with ⟨_hd, s, hs, hsum⟩
  obtain ⟨k, hk⟩ := hdvd
  subst hk
  have hk0 : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    simp [this] at hn
  refine ⟨hn, s.image (fun y => y * k), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hydvd, hylt⟩ := Nat.mem_properDivisors.mp (hs hy)
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · exact Nat.mul_dvd_mul_right hydvd k
    · exact Nat.mul_lt_mul_of_pos_right hylt hk0
  · have himg : ∑ x ∈ s.image (fun y => y * k), x = ∑ y ∈ s, y * k := by
      classical
      apply Finset.sum_image
      intro a _ b _ hab
      exact mul_left_injective₀ hk0.ne' hab
    have hmul : ∑ y ∈ s, y * k = (∑ y ∈ s, y) * k := (Finset.sum_mul s (fun y => y) k).symm
    rw [himg, hmul, hsum]

theorem N_pos (a b c e : ℕ) : 0 < N a b c e := by
  unfold N
  positivity

theorem N_dvd_of_le {a0 b0 c0 e0 a b c e : ℕ} (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
    (he : e0 ≤ e) : N a0 b0 c0 e0 ∣ N a b c e := by
  refine ⟨3 ^ (a - a0) * 5 ^ (b - b0) * 19 ^ (c - c0) * 89 ^ (e - e0), ?_⟩
  unfold N
  calc
    3 ^ a * 5 ^ b * 19 ^ c * 89 ^ e
      = 3 ^ (a0 + (a - a0)) * 5 ^ (b0 + (b - b0)) * 19 ^ (c0 + (c - c0)) *
          89 ^ (e0 + (e - e0)) := by
        rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb, Nat.add_sub_of_le hc, Nat.add_sub_of_le he]
    _ = 3 ^ a0 * 3 ^ (a - a0) * (5 ^ b0 * 5 ^ (b - b0)) * (19 ^ c0 * 19 ^ (c - c0)) *
          (89 ^ e0 * 89 ^ (e - e0)) := by
        rw [pow_add, pow_add, pow_add, pow_add]
    _ = 3 ^ a0 * 5 ^ b0 * 19 ^ c0 * 89 ^ e0 *
          (3 ^ (a - a0) * 5 ^ (b - b0) * 19 ^ (c - c0) * 89 ^ (e - e0)) := by ac_rfl

theorem pp_6432 : (N 6 4 3 2).Pseudoperfect := by
  let ds : List ℕ := [2060272125, 7229025, 27075, 135, 9, 1]
  have h3 : powSum 3 6 = 1093 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h5 : powSum 5 4 = 781 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h19 : powSum 19 3 = 7240 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h89 : powSum 89 2 = 8011 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have hσ : ArithmeticFunction.sigma 1 (N 6 4 3 2) = 2 * N 6 4 3 2 + ds.sum := by
    rw [sigma_N 6 4 3 2]
    unfold S
    rw [h3, h5, h19, h89]
    unfold N
    simp only [ds]
    norm_num
  have hdiv : ∀ d ∈ ds, d ∣ N 6 4 3 2 ∧ d < N 6 4 3 2 := by
    intro d hd
    simp [ds] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : 2060272125 * (3 ^ 3 * 5 * 89) = N 6 4 3 2 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 7229025 * (3 ^ 4 * 5 ^ 2 * 19 * 89) = N 6 4 3 2 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 27075 * (3 ^ 5 * 5 ^ 2 * 19 * 89 ^ 2) = N 6 4 3 2 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 135 * (3 ^ 3 * 5 ^ 3 * 19 ^ 3 * 89 ^ 2) = N 6 4 3 2 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 9 * (3 ^ 4 * 5 ^ 4 * 19 ^ 3 * 89 ^ 2) = N 6 4 3 2 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 1 * N 6 4 3 2 = N 6 4 3 2 := by rw [Nat.one_mul]
      exact dvd_and_lt (by norm_num) (by unfold N; norm_num) heq
  have hnd : ds.Nodup := by
    simp [ds, List.nodup_cons]
  exact excess_pseudoperfect (N_pos _ _ _ _) hnd hdiv hσ

theorem pp_6521 : (N 6 5 2 1).Pseudoperfect := by
  let ds : List ℕ := [4809375, 289161, 2025, 9]
  have h3 : powSum 3 6 = 1093 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h5 : powSum 5 5 = 3906 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h19 : powSum 19 2 = 381 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h89 : powSum 89 1 = 90 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have hσ : ArithmeticFunction.sigma 1 (N 6 5 2 1) = 2 * N 6 5 2 1 + ds.sum := by
    rw [sigma_N 6 5 2 1]
    unfold S
    rw [h3, h5, h19, h89]
    unfold N
    simp only [ds]
    norm_num
  have hdiv : ∀ d ∈ ds, d ∣ N 6 5 2 1 ∧ d < N 6 5 2 1 := by
    intro d hd
    simp [ds] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · have heq : 4809375 * (3 ^ 2 * 19 * 89) = N 6 5 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 289161 * (3 ^ 4 * 5 ^ 5) = N 6 5 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 2025 * (3 ^ 2 * 5 ^ 3 * 19 ^ 2 * 89) = N 6 5 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 9 * (3 ^ 4 * 5 ^ 5 * 19 ^ 2 * 89) = N 6 5 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
  have hnd : ds.Nodup := by
    simp [ds, List.nodup_cons]
  exact excess_pseudoperfect (N_pos _ _ _ _) hnd hdiv hσ

theorem pp_7421 : (N 7 4 2 1).Pseudoperfect := by
  let ds : List ℕ := [7229025, 115425, 8455, 513, 27, 5]
  have h3 : powSum 3 7 = 3280 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h5 : powSum 5 4 = 781 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h19 : powSum 19 2 = 381 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have h89 : powSum 89 1 = 90 := powSum_eq_of_closed (by norm_num) (by norm_num)
  have hσ : ArithmeticFunction.sigma 1 (N 7 4 2 1) = 2 * N 7 4 2 1 + ds.sum := by
    rw [sigma_N 7 4 2 1]
    unfold S
    rw [h3, h5, h19, h89]
    unfold N
    simp only [ds]
    norm_num
  have hdiv : ∀ d ∈ ds, d ∣ N 7 4 2 1 ∧ d < N 7 4 2 1 := by
    intro d hd
    simp [ds] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : 7229025 * (3 ^ 5 * 5 ^ 2) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 115425 * (3 ^ 2 * 5 ^ 2 * 19 * 89) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 8455 * (3 ^ 7 * 5 ^ 3 * 19) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 513 * (3 ^ 4 * 5 ^ 4 * 19 * 89) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 27 * (3 ^ 4 * 5 ^ 4 * 19 ^ 2 * 89) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
    · have heq : 5 * (3 ^ 7 * 5 ^ 3 * 19 ^ 2 * 89) = N 7 4 2 1 := by unfold N; norm_num
      exact dvd_and_lt (by norm_num) (by norm_num) heq
  have hnd : ds.Nodup := by
    simp [ds, List.nodup_cons]
  exact excess_pseudoperfect (N_pos _ _ _ _) hnd hdiv hσ

def fourPrimes : Finset ℕ := insert 3 (insert 5 (insert 19 {89}))

theorem primes_subset {n : ℕ}
    (hleast89 : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → 89 ≤ r)
    (hsmall : ∀ r ∈ n.primeFactors, r ≤ 89) :
    n.primeFactors ⊆ fourPrimes := by
  intro r hr
  by_cases h3 : r = 3
  · simp [h3, fourPrimes]
  by_cases h5 : r = 5
  · simp [h5, fourPrimes]
  by_cases h19r : r = 19
  · simp [h19r, fourPrimes]
  have hge := hleast89 r hr h3 h5 h19r
  have hle := hsmall r hr
  have : r = 89 := by omega
  simp [this, fourPrimes]

theorem factor_form {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ fourPrimes) :
    n = N (n.factorization 3) (n.factorization 5) (n.factorization 19) (n.factorization 89) := by
  have hfour : ∏ p ∈ fourPrimes, p ^ n.factorization p =
      N (n.factorization 3) (n.factorization 5) (n.factorization 19) (n.factorization 89) := by
    unfold N fourPrimes
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_singleton]
    ac_rfl
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
      ∏ p ∈ fourPrimes, p ^ n.factorization p := by
    refine Finset.prod_subset hsub ?_
    intro p hp hnot
    have hnd : ¬ p ∣ n := by
      intro hd
      apply hnot
      have hp' : p.Prime := by
        simp [fourPrimes] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Nat.prime_three
        · exact prime_five
        · exact prime_nineteen
        · exact prime_eighty_nine
      exact Nat.mem_primeFactors.mpr ⟨hp', hd, hn⟩
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hself
  exact ((hprod.trans hfour).symm.trans hself).symm

end Band89

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hodd hab _hcard h45 h19 _hleast h89 hleast89 hsmall
  have hn0 : n ≠ 0 := hodd.pos.ne'
  have hsub := Band89.primes_subset hleast89 hsmall
  have hn := Band89.factor_form hn0 hsub
  set a := n.factorization 3
  set b := n.factorization 5
  set c := n.factorization 19
  set e := n.factorization 89
  have ha2 : 2 ≤ a := by
    have h9 : 3 ^ 2 ∣ n := Nat.dvd_trans (by norm_num : 9 ∣ 45) h45
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
  have hb1 : 1 ≤ b :=
    (Band89.prime_five.pow_dvd_iff_le_factorization hn0).mp (Nat.dvd_trans (by norm_num : 5 ∣ 45) h45)
  have hc1 : 1 ≤ c := (Band89.prime_nineteen.pow_dvd_iff_le_factorization hn0).mp h19
  have he1 : 1 ≤ e := (Band89.prime_eighty_nine.pow_dvd_iff_le_factorization hn0).mp h89
  have habN : (Band89.N a b c e).Abundant := by simpa [hn] using hab
  have ha6 : 6 ≤ a := by
    by_contra hlt
    exact Band89.not_abundant_few_three (by omega : a ≤ 5) habN
  have hb4 : 4 ≤ b := by
    by_contra hlt
    exact Band89.not_abundant_few_five (by omega : b ≤ 3) habN
  have hc2 : 2 ≤ c := by
    by_contra hlt
    exact Band89.not_abundant_few_nineteen (by omega : c ≤ 1) habN
  have hpp : (Band89.N a b c e).Pseudoperfect := by
    by_cases ha : a = 6
    · by_cases hb : b = 4
      · by_cases hc : c = 2
        · exact absurd habN (by simpa [ha, hb, hc] using Band89.not_abundant_c_two (e := e))
        · have hc3 : 3 ≤ c := by omega
          by_cases he : e = 1
          · exact absurd habN (by simpa [ha, hb, he] using Band89.not_abundant_e_one (c := c))
          · have he2 : 2 ≤ e := by omega
            have hdvd := Band89.N_dvd_of_le (a0 := 6) (b0 := 4) (c0 := 3) (e0 := 2)
              (by omega) (by omega) hc3 he2
            simpa [ha, hb] using Band89.pseudoperfect_multiple hdvd (Band89.N_pos a b c e) Band89.pp_6432
      · have hb5 : 5 ≤ b := by omega
        have hdvd := Band89.N_dvd_of_le (a0 := 6) (b0 := 5) (c0 := 2) (e0 := 1)
          (by omega) hb5 hc2 he1
        simpa [ha] using Band89.pseudoperfect_multiple hdvd (Band89.N_pos a b c e) Band89.pp_6521
    · have ha7 : 7 ≤ a := by omega
      have hdvd := Band89.N_dvd_of_le (a0 := 7) (b0 := 4) (c0 := 2) (e0 := 1) ha7 hb4 hc2 he1
      exact Band89.pseudoperfect_multiple hdvd (Band89.N_pos a b c e) Band89.pp_7421
  simpa [hn] using hpp
