import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2: an explicit n with n (n-1) ... (n-17) dividing C(2n, n).
-- Credit: @Salofe
-- Witness n = 70020105129170771310930252. By Kummer the exponent of a prime p in C(2n, n) is the number of j with
-- p ^ j <= 2 * (n % p ^ j). The product P of the shifted factors is factored completely; for each prime q
-- of the list, q ^ (e + 1) does not divide P and e explicit carry positions are given.
-- Large primes are certified by the Lucas test (a primitive root and the factorization of q - 1),
-- with modular powers computed by a small binary-exponentiation function evaluated in the kernel.

namespace OMA.Helpers

lemma kummer396_carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p ((2 * n).choose n) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * n) < 2 * n + 1 :=
    lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_succ_self _)
  rw [padicValNat_choose (by omega : n ≤ 2 * n) hlog]
  have h2 : 2 * n - n = n := by omega
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [h2, two_mul]

lemma erdos396_carry_cert (p e P n : ℕ) (hp : p.Prime) (hP : P ≠ 0) (hnd : ¬ p ^ (e + 1) ∣ P)
    (ts : Finset ℕ) (hcard : ts.card = e)
    (hts : ∀ t ∈ ts, 1 ≤ t ∧ t < 2 * n + 1 ∧ p ^ t ≤ 2 * (n % p ^ t)) :
    padicValNat p P ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have := Fact.mk hp
  have h1 : padicValNat p P ≤ e := by
    by_contra h
    exact hnd ((padicValNat_dvd_iff_le hP).mpr (by omega))
  have h2 : ts ⊆ (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro t ht
    obtain ⟨a, b, c⟩ := hts t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨a, b⟩, c⟩
  calc padicValNat p P ≤ e := h1
    _ = ts.card := hcard.symm
    _ ≤ _ := Finset.card_le_card h2

-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

lemma erdos396_pr_2 : Nat.Prime 2 := by norm_num

lemma erdos396_pr_3 : Nat.Prime 3 := by norm_num

lemma erdos396_pr_5 : Nat.Prime 5 := by norm_num

lemma erdos396_pr_7 : Nat.Prime 7 := by norm_num

lemma erdos396_pr_11 : Nat.Prime 11 := by norm_num

lemma erdos396_pr_13 : Nat.Prime 13 := by norm_num

lemma erdos396_pr_17 : Nat.Prime 17 := by norm_num

lemma erdos396_pr_19 : Nat.Prime 19 := by norm_num

lemma erdos396_pr_23 : Nat.Prime 23 := by norm_num

lemma erdos396_pr_29 : Nat.Prime 29 := by norm_num

lemma erdos396_pr_41 : Nat.Prime 41 := by norm_num

lemma erdos396_pr_43 : Nat.Prime 43 := by norm_num

lemma erdos396_pr_47 : Nat.Prime 47 := by norm_num

lemma erdos396_pr_71 : Nat.Prime 71 := by norm_num

lemma erdos396_pr_79 : Nat.Prime 79 := by norm_num

lemma erdos396_pr_89 : Nat.Prime 89 := by norm_num

lemma erdos396_pr_107 : Nat.Prime 107 := by norm_num

lemma erdos396_pr_127 : Nat.Prime 127 := by norm_num

lemma erdos396_pr_137 : Nat.Prime 137 := by norm_num

lemma erdos396_pr_151 : Nat.Prime 151 := by norm_num

lemma erdos396_pr_157 : Nat.Prime 157 := by norm_num

lemma erdos396_pr_163 : Nat.Prime 163 := by norm_num

lemma erdos396_pr_191 : Nat.Prime 191 := by norm_num

lemma erdos396_pr_293 : Nat.Prime 293 := by norm_num

lemma erdos396_pr_347 : Nat.Prime 347 := by norm_num

lemma erdos396_pr_379 : Nat.Prime 379 := by norm_num

lemma erdos396_pr_563 : Nat.Prime 563 := by norm_num

lemma erdos396_pr_829 : Nat.Prime 829 := by norm_num

lemma erdos396_pr_1373 : Nat.Prime 1373 := by norm_num

lemma erdos396_pr_4201 : Nat.Prime 4201 := by norm_num

lemma erdos396_pr_5009 : Nat.Prime 5009 := by norm_num

lemma erdos396_pr_5351 : Nat.Prime 5351 := by norm_num

lemma erdos396_pr_5503 : Nat.Prime 5503 := by norm_num

lemma erdos396_pr_6481 : Nat.Prime 6481 := by norm_num

lemma erdos396_pr_7129 : Nat.Prime 7129 := by norm_num

lemma erdos396_pr_8963 : Nat.Prime 8963 := by norm_num

lemma erdos396_pr_10301 : Nat.Prime 10301 := by norm_num

lemma erdos396_pr_11489 : Nat.Prime 11489 := by norm_num

lemma erdos396_pr_12583 : Nat.Prime 12583 := by norm_num

lemma erdos396_pr_22907 : Nat.Prime 22907 := by norm_num

lemma erdos396_pr_35083 : Nat.Prime 35083 := by norm_num

lemma erdos396_pr_40639 : Nat.Prime 40639 := by norm_num

lemma erdos396_pr_41023 : Nat.Prime 41023 := by norm_num

lemma erdos396_pr_51383 : Nat.Prime 51383 := by norm_num

lemma erdos396_pr_53309 : Nat.Prime 53309 := by norm_num

lemma erdos396_pr_95717 : Nat.Prime 95717 := by norm_num

lemma erdos396_pr_140729 : Nat.Prime 140729 := by norm_num

lemma erdos396_pr_144103 : Nat.Prime 144103 := by norm_num

lemma erdos396_pr_150077 : Nat.Prime 150077 := by norm_num

lemma erdos396_pr_184157 : Nat.Prime 184157 := by norm_num

lemma erdos396_pr_227719 : Nat.Prime 227719 := by norm_num

lemma erdos396_pr_230203 : Nat.Prime 230203 := by norm_num

lemma erdos396_pr_390809 : Nat.Prime 390809 := by norm_num

lemma erdos396_pr_407707 : Nat.Prime 407707 := by norm_num

lemma erdos396_pr_667103 : Nat.Prime 667103 := by norm_num

lemma erdos396_pr_1051277 : Nat.Prime 1051277 := by norm_num

lemma erdos396_pr_1183993 : Nat.Prime 1183993 := by norm_num

lemma erdos396_pr_2279447 : Nat.Prime 2279447 := by norm_num

lemma erdos396_pr_4036171 : Nat.Prime 4036171 := by norm_num

lemma erdos396_pr_4814779 : Nat.Prime 4814779 := by norm_num

lemma erdos396_pr_9531773 : Nat.Prime 9531773 := by norm_num

lemma erdos396_pr_11461433 : Nat.Prime 11461433 := by norm_num

lemma erdos396_pr_15754457 : Nat.Prime 15754457 := by norm_num

lemma erdos396_pr_97 : Nat.Prime 97 := by norm_num

lemma erdos396_pr_49549 : Nat.Prime 49549 := by norm_num

lemma erdos396_pr_28837519 : Nat.Prime 28837519 := by
  refine erdos396_lucas 28837519 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 28837519 - 1 = 2 ^ 1 * (3 ^ 1 * (97 ^ 1 * (49549 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_97).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_49549).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_242621 : Nat.Prime 242621 := by norm_num

lemma erdos396_pr_31055489 : Nat.Prime 31055489 := by
  refine erdos396_lucas 31055489 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 31055489 - 1 = 2 ^ 7 * (242621 ^ 1) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_242621).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_9811 : Nat.Prime 9811 := by norm_num

lemma erdos396_pr_56040433 : Nat.Prime 56040433 := by
  refine erdos396_lucas 56040433 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 56040433 - 1 = 2 ^ 4 * (3 ^ 1 * (7 ^ 1 * (17 ^ 1 * (9811 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_17).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_9811).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_83 : Nat.Prime 83 := by norm_num

lemma erdos396_pr_245321 : Nat.Prime 245321 := by norm_num

lemma erdos396_pr_203616431 : Nat.Prime 203616431 := by
  refine erdos396_lucas 203616431 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 203616431 - 1 = 2 ^ 1 * (5 ^ 1 * (83 ^ 1 * (245321 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_83).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_245321).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_37 : Nat.Prime 37 := by norm_num

lemma erdos396_pr_81551 : Nat.Prime 81551 := by norm_num

lemma erdos396_pr_416399407 : Nat.Prime 416399407 := by
  refine erdos396_lucas 416399407 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 416399407 - 1 = 2 ^ 1 * (3 ^ 1 * (23 ^ 1 * (37 ^ 1 * (81551 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_23).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_37).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_81551).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_72019 : Nat.Prime 72019 := by norm_num

lemma erdos396_pr_489009011 : Nat.Prime 489009011 := by
  refine erdos396_lucas 489009011 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 489009011 - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (97 ^ 1 * (72019 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_97).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_72019).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_463 : Nat.Prime 463 := by norm_num

lemma erdos396_pr_4861 : Nat.Prime 4861 := by norm_num

lemma erdos396_pr_499642747 : Nat.Prime 499642747 := by
  refine erdos396_lucas 499642747 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 499642747 - 1 = 2 ^ 1 * (3 ^ 1 * (37 ^ 1 * (463 ^ 1 * (4861 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_37).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_463).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_4861).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_2407469 : Nat.Prime 2407469 := by norm_num

lemma erdos396_pr_1040026609 : Nat.Prime 1040026609 := by
  refine erdos396_lucas 1040026609 7 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 1040026609 - 1 = 2 ^ 4 * (3 ^ 3 * (2407469 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2407469).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_1447 : Nat.Prime 1447 := by norm_num

lemma erdos396_pr_19157 : Nat.Prime 19157 := by norm_num

lemma erdos396_pr_221761433 : Nat.Prime 221761433 := by
  refine erdos396_lucas 221761433 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 221761433 - 1 = 2 ^ 3 * (1447 ^ 1 * (19157 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_1447).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_19157).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_1330568599 : Nat.Prime 1330568599 := by
  refine erdos396_lucas 1330568599 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 1330568599 - 1 = 2 ^ 1 * (3 ^ 1 * (221761433 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_221761433).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_3085547 : Nat.Prime 3085547 := by norm_num

lemma erdos396_pr_2579517293 : Nat.Prime 2579517293 := by
  refine erdos396_lucas 2579517293 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 2579517293 - 1 = 2 ^ 2 * (11 ^ 1 * (19 ^ 1 * (3085547 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_19).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3085547).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_421 : Nat.Prime 421 := by norm_num

lemma erdos396_pr_18553 : Nat.Prime 18553 := by norm_num

lemma erdos396_pr_31243253 : Nat.Prime 31243253 := by
  refine erdos396_lucas 31243253 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 31243253 - 1 = 2 ^ 2 * (421 ^ 1 * (18553 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_421).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_18553).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_2811892771 : Nat.Prime 2811892771 := by
  refine erdos396_lucas 2811892771 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 2811892771 - 1 = 2 ^ 1 * (3 ^ 2 * (5 ^ 1 * (31243253 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_31243253).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_15236357 : Nat.Prime 15236357 := by norm_num

lemma erdos396_pr_4205234533 : Nat.Prime 4205234533 := by
  refine erdos396_lucas 4205234533 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 4205234533 - 1 = 2 ^ 2 * (3 ^ 1 * (23 ^ 1 * (15236357 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_23).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_15236357).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_2081 : Nat.Prime 2081 := by norm_num

lemma erdos396_pr_3719 : Nat.Prime 3719 := by norm_num

lemma erdos396_pr_216698693 : Nat.Prime 216698693 := by
  refine erdos396_lucas 216698693 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 216698693 - 1 = 2 ^ 2 * (7 ^ 1 * (2081 ^ 1 * (3719 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2081).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3719).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_5634166019 : Nat.Prime 5634166019 := by
  refine erdos396_lucas 5634166019 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 5634166019 - 1 = 2 ^ 1 * (13 ^ 1 * (216698693 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_13).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_216698693).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_149 : Nat.Prime 149 := by norm_num

lemma erdos396_pr_5153 : Nat.Prime 5153 := by norm_num

lemma erdos396_pr_428523481 : Nat.Prime 428523481 := by
  refine erdos396_lucas 428523481 17 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 428523481 - 1 = 2 ^ 3 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (5153 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5153).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_127699997339 : Nat.Prime 127699997339 := by
  refine erdos396_lucas 127699997339 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 127699997339 - 1 = 2 ^ 1 * (149 ^ 1 * (428523481 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_149).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_428523481).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_18077 : Nat.Prime 18077 := by norm_num

lemma erdos396_pr_3541 : Nat.Prime 3541 := by norm_num

lemma erdos396_pr_152601406289 : Nat.Prime 152601406289 := by
  refine erdos396_lucas 152601406289 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 152601406289 - 1 = 2 ^ 4 * (149 ^ 1 * (3541 ^ 1 * (18077 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_149).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3541).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_18077).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_1627 : Nat.Prime 1627 := by norm_num

lemma erdos396_pr_30941 : Nat.Prime 30941 := by norm_num

lemma erdos396_pr_341614073503 : Nat.Prime 341614073503 := by
  refine erdos396_lucas 341614073503 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 341614073503 - 1 = 2 ^ 1 * (3 ^ 2 * (13 ^ 1 * (29 ^ 1 * (1627 ^ 1 * (30941 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_13).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_29).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_1627).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_30941).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_3416140735031 : Nat.Prime 3416140735031 := by
  refine erdos396_lucas 3416140735031 13 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 3416140735031 - 1 = 2 ^ 1 * (5 ^ 1 * (341614073503 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_341614073503).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_853 : Nat.Prime 853 := by norm_num

lemma erdos396_pr_877 : Nat.Prime 877 := by norm_num

lemma erdos396_pr_2699 : Nat.Prime 2699 := by norm_num

lemma erdos396_pr_3759509492579 : Nat.Prime 3759509492579 := by
  refine erdos396_lucas 3759509492579 6 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 3759509492579 - 1 = 2 ^ 1 * (7 ^ 2 * (19 ^ 1 * (853 ^ 1 * (877 ^ 1 * (2699 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_19).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_853).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_877).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2699).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_2630399 : Nat.Prime 2630399 := by norm_num

lemma erdos396_pr_6011 : Nat.Prime 6011 := by norm_num

lemma erdos396_pr_3763096156583 : Nat.Prime 3763096156583 := by
  refine erdos396_lucas 3763096156583 5 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 3763096156583 - 1 = 2 ^ 1 * (7 ^ 1 * (17 ^ 1 * (6011 ^ 1 * (2630399 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_17).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_6011).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2630399).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_223 : Nat.Prime 223 := by norm_num

lemma erdos396_pr_92413 : Nat.Prime 92413 := by norm_num

lemma erdos396_pr_82432397 : Nat.Prime 82432397 := by
  refine erdos396_lucas 82432397 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 82432397 - 1 = 2 ^ 2 * (223 ^ 1 * (92413 ^ 1)) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_223).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_92413).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_93478338199 : Nat.Prime 93478338199 := by
  refine erdos396_lucas 93478338199 12 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 93478338199 - 1 = 2 ^ 1 * (3 ^ 4 * (7 ^ 1 * (82432397 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_82432397).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_6543483673931 : Nat.Prime 6543483673931 := by
  refine erdos396_lucas 6543483673931 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 6543483673931 - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (93478338199 ^ 1))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_5).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_93478338199).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_6832281470059 : Nat.Prime 6832281470059 := by
  refine erdos396_lucas 6832281470059 2 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 6832281470059 - 1 = 2 ^ 1 * (3 ^ 3 * (11 ^ 1 * (19 ^ 1 * (4201 ^ 1 * (144103 ^ 1))))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_3).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_11).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_19).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_4201).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_144103).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_pr_733 : Nat.Prime 733 := by norm_num

lemma erdos396_pr_1519423 : Nat.Prime 1519423 := by norm_num

lemma erdos396_pr_10228561149857 : Nat.Prime 10228561149857 := by
  refine erdos396_lucas 10228561149857 3 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have hfac : 10228561149857 - 1 = 2 ^ 5 * (7 ^ 1 * (41 ^ 1 * (733 ^ 1 * (1519423 ^ 1)))) := by norm_num
  rw [hfac] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h | h | h | h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_2).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_7).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_41).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_733).mp (hq.dvd_of_dvd_pow h)
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_1519423).mp (hq.dvd_of_dvd_pow h)
    decide +kernel

lemma erdos396_val_0 : padicValNat 2 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 2 ^ j ≤ 2 * (70020105129170771310930252 % 2 ^ j)).card :=
  erdos396_carry_cert 2 19 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_2 (by norm_num) (by decide +kernel)
    {3, 4, 7, 9, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 30, 31, 32} (by decide) (by decide +kernel)

lemma erdos396_val_1 : padicValNat 3 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 3 ^ j ≤ 2 * (70020105129170771310930252 % 3 ^ j)).card :=
  erdos396_carry_cert 3 9 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_3 (by norm_num) (by decide +kernel)
    {4, 5, 6, 11, 12, 13, 14, 16, 17} (by decide) (by decide +kernel)

lemma erdos396_val_2 : padicValNat 5 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 5 ^ j ≤ 2 * (70020105129170771310930252 % 5 ^ j)).card :=
  erdos396_carry_cert 5 6 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_5 (by norm_num) (by decide +kernel)
    {5, 6, 7, 8, 13, 15} (by decide) (by decide +kernel)

lemma erdos396_val_3 : padicValNat 7 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 7 ^ j ≤ 2 * (70020105129170771310930252 % 7 ^ j)).card :=
  erdos396_carry_cert 7 3 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_7 (by norm_num) (by decide +kernel)
    {2, 9, 12} (by decide) (by decide +kernel)

lemma erdos396_val_4 : padicValNat 11 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 11 ^ j ≤ 2 * (70020105129170771310930252 % 11 ^ j)).card :=
  erdos396_carry_cert 11 2 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_11 (by norm_num) (by decide +kernel)
    {2, 3} (by decide) (by decide +kernel)

lemma erdos396_val_5 : padicValNat 13 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 13 ^ j ≤ 2 * (70020105129170771310930252 % 13 ^ j)).card :=
  erdos396_carry_cert 13 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_13 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_6 : padicValNat 17 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 17 ^ j ≤ 2 * (70020105129170771310930252 % 17 ^ j)).card :=
  erdos396_carry_cert 17 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_17 (by norm_num) (by decide +kernel)
    {1} (by decide) (by decide +kernel)

lemma erdos396_val_7 : padicValNat 19 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 19 ^ j ≤ 2 * (70020105129170771310930252 % 19 ^ j)).card :=
  erdos396_carry_cert 19 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_19 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_8 : padicValNat 23 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 23 ^ j ≤ 2 * (70020105129170771310930252 % 23 ^ j)).card :=
  erdos396_carry_cert 23 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_23 (by norm_num) (by decide +kernel)
    {1} (by decide) (by decide +kernel)

lemma erdos396_val_9 : padicValNat 29 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 29 ^ j ≤ 2 * (70020105129170771310930252 % 29 ^ j)).card :=
  erdos396_carry_cert 29 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_29 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_10 : padicValNat 41 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 41 ^ j ≤ 2 * (70020105129170771310930252 % 41 ^ j)).card :=
  erdos396_carry_cert 41 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_41 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_11 : padicValNat 43 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 43 ^ j ≤ 2 * (70020105129170771310930252 % 43 ^ j)).card :=
  erdos396_carry_cert 43 2 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_43 (by norm_num) (by decide +kernel)
    {6, 9} (by decide) (by decide +kernel)

lemma erdos396_val_12 : padicValNat 47 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 47 ^ j ≤ 2 * (70020105129170771310930252 % 47 ^ j)).card :=
  erdos396_carry_cert 47 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_47 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_13 : padicValNat 71 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 71 ^ j ≤ 2 * (70020105129170771310930252 % 71 ^ j)).card :=
  erdos396_carry_cert 71 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_71 (by norm_num) (by decide +kernel)
    {5} (by decide) (by decide +kernel)

lemma erdos396_val_14 : padicValNat 79 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 79 ^ j ≤ 2 * (70020105129170771310930252 % 79 ^ j)).card :=
  erdos396_carry_cert 79 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_79 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_15 : padicValNat 89 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 89 ^ j ≤ 2 * (70020105129170771310930252 % 89 ^ j)).card :=
  erdos396_carry_cert 89 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_89 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_16 : padicValNat 107 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 107 ^ j ≤ 2 * (70020105129170771310930252 % 107 ^ j)).card :=
  erdos396_carry_cert 107 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_107 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_17 : padicValNat 127 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 127 ^ j ≤ 2 * (70020105129170771310930252 % 127 ^ j)).card :=
  erdos396_carry_cert 127 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_127 (by norm_num) (by decide +kernel)
    {5} (by decide) (by decide +kernel)

lemma erdos396_val_18 : padicValNat 137 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 137 ^ j ≤ 2 * (70020105129170771310930252 % 137 ^ j)).card :=
  erdos396_carry_cert 137 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_137 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_19 : padicValNat 151 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 151 ^ j ≤ 2 * (70020105129170771310930252 % 151 ^ j)).card :=
  erdos396_carry_cert 151 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_151 (by norm_num) (by decide +kernel)
    {7} (by decide) (by decide +kernel)

lemma erdos396_val_20 : padicValNat 157 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 157 ^ j ≤ 2 * (70020105129170771310930252 % 157 ^ j)).card :=
  erdos396_carry_cert 157 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_157 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_21 : padicValNat 163 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 163 ^ j ≤ 2 * (70020105129170771310930252 % 163 ^ j)).card :=
  erdos396_carry_cert 163 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_163 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_22 : padicValNat 191 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 191 ^ j ≤ 2 * (70020105129170771310930252 % 191 ^ j)).card :=
  erdos396_carry_cert 191 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_191 (by norm_num) (by decide +kernel)
    {5} (by decide) (by decide +kernel)

lemma erdos396_val_23 : padicValNat 293 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 293 ^ j ≤ 2 * (70020105129170771310930252 % 293 ^ j)).card :=
  erdos396_carry_cert 293 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_293 (by norm_num) (by decide +kernel)
    {8} (by decide) (by decide +kernel)

lemma erdos396_val_24 : padicValNat 347 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 347 ^ j ≤ 2 * (70020105129170771310930252 % 347 ^ j)).card :=
  erdos396_carry_cert 347 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_347 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_25 : padicValNat 379 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 379 ^ j ≤ 2 * (70020105129170771310930252 % 379 ^ j)).card :=
  erdos396_carry_cert 379 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_379 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_26 : padicValNat 563 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 563 ^ j ≤ 2 * (70020105129170771310930252 % 563 ^ j)).card :=
  erdos396_carry_cert 563 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_563 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_27 : padicValNat 829 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 829 ^ j ≤ 2 * (70020105129170771310930252 % 829 ^ j)).card :=
  erdos396_carry_cert 829 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_829 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_28 : padicValNat 1373 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 1373 ^ j ≤ 2 * (70020105129170771310930252 % 1373 ^ j)).card :=
  erdos396_carry_cert 1373 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_1373 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_29 : padicValNat 4201 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 4201 ^ j ≤ 2 * (70020105129170771310930252 % 4201 ^ j)).card :=
  erdos396_carry_cert 4201 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_4201 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_30 : padicValNat 5009 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 5009 ^ j ≤ 2 * (70020105129170771310930252 % 5009 ^ j)).card :=
  erdos396_carry_cert 5009 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_5009 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_31 : padicValNat 5351 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 5351 ^ j ≤ 2 * (70020105129170771310930252 % 5351 ^ j)).card :=
  erdos396_carry_cert 5351 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_5351 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_32 : padicValNat 5503 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 5503 ^ j ≤ 2 * (70020105129170771310930252 % 5503 ^ j)).card :=
  erdos396_carry_cert 5503 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_5503 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_33 : padicValNat 6481 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 6481 ^ j ≤ 2 * (70020105129170771310930252 % 6481 ^ j)).card :=
  erdos396_carry_cert 6481 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_6481 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_34 : padicValNat 7129 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 7129 ^ j ≤ 2 * (70020105129170771310930252 % 7129 ^ j)).card :=
  erdos396_carry_cert 7129 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_7129 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_35 : padicValNat 8963 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 8963 ^ j ≤ 2 * (70020105129170771310930252 % 8963 ^ j)).card :=
  erdos396_carry_cert 8963 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_8963 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_36 : padicValNat 10301 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 10301 ^ j ≤ 2 * (70020105129170771310930252 % 10301 ^ j)).card :=
  erdos396_carry_cert 10301 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_10301 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_37 : padicValNat 11489 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 11489 ^ j ≤ 2 * (70020105129170771310930252 % 11489 ^ j)).card :=
  erdos396_carry_cert 11489 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_11489 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_38 : padicValNat 12583 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 12583 ^ j ≤ 2 * (70020105129170771310930252 % 12583 ^ j)).card :=
  erdos396_carry_cert 12583 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_12583 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_39 : padicValNat 22907 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 22907 ^ j ≤ 2 * (70020105129170771310930252 % 22907 ^ j)).card :=
  erdos396_carry_cert 22907 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_22907 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_40 : padicValNat 35083 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 35083 ^ j ≤ 2 * (70020105129170771310930252 % 35083 ^ j)).card :=
  erdos396_carry_cert 35083 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_35083 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_41 : padicValNat 40639 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 40639 ^ j ≤ 2 * (70020105129170771310930252 % 40639 ^ j)).card :=
  erdos396_carry_cert 40639 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_40639 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_42 : padicValNat 41023 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 41023 ^ j ≤ 2 * (70020105129170771310930252 % 41023 ^ j)).card :=
  erdos396_carry_cert 41023 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_41023 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_43 : padicValNat 51383 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 51383 ^ j ≤ 2 * (70020105129170771310930252 % 51383 ^ j)).card :=
  erdos396_carry_cert 51383 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_51383 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_44 : padicValNat 53309 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 53309 ^ j ≤ 2 * (70020105129170771310930252 % 53309 ^ j)).card :=
  erdos396_carry_cert 53309 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_53309 (by norm_num) (by decide +kernel)
    {5} (by decide) (by decide +kernel)

lemma erdos396_val_45 : padicValNat 95717 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 95717 ^ j ≤ 2 * (70020105129170771310930252 % 95717 ^ j)).card :=
  erdos396_carry_cert 95717 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_95717 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_46 : padicValNat 140729 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 140729 ^ j ≤ 2 * (70020105129170771310930252 % 140729 ^ j)).card :=
  erdos396_carry_cert 140729 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_140729 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_47 : padicValNat 144103 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 144103 ^ j ≤ 2 * (70020105129170771310930252 % 144103 ^ j)).card :=
  erdos396_carry_cert 144103 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_144103 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_48 : padicValNat 150077 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 150077 ^ j ≤ 2 * (70020105129170771310930252 % 150077 ^ j)).card :=
  erdos396_carry_cert 150077 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_150077 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_49 : padicValNat 184157 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 184157 ^ j ≤ 2 * (70020105129170771310930252 % 184157 ^ j)).card :=
  erdos396_carry_cert 184157 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_184157 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_50 : padicValNat 227719 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 227719 ^ j ≤ 2 * (70020105129170771310930252 % 227719 ^ j)).card :=
  erdos396_carry_cert 227719 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_227719 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_51 : padicValNat 230203 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 230203 ^ j ≤ 2 * (70020105129170771310930252 % 230203 ^ j)).card :=
  erdos396_carry_cert 230203 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_230203 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_52 : padicValNat 390809 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 390809 ^ j ≤ 2 * (70020105129170771310930252 % 390809 ^ j)).card :=
  erdos396_carry_cert 390809 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_390809 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_53 : padicValNat 407707 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 407707 ^ j ≤ 2 * (70020105129170771310930252 % 407707 ^ j)).card :=
  erdos396_carry_cert 407707 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_407707 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_54 : padicValNat 667103 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 667103 ^ j ≤ 2 * (70020105129170771310930252 % 667103 ^ j)).card :=
  erdos396_carry_cert 667103 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_667103 (by norm_num) (by decide +kernel)
    {4} (by decide) (by decide +kernel)

lemma erdos396_val_55 : padicValNat 1051277 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 1051277 ^ j ≤ 2 * (70020105129170771310930252 % 1051277 ^ j)).card :=
  erdos396_carry_cert 1051277 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_1051277 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_56 : padicValNat 1183993 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 1183993 ^ j ≤ 2 * (70020105129170771310930252 % 1183993 ^ j)).card :=
  erdos396_carry_cert 1183993 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_1183993 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_57 : padicValNat 2279447 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 2279447 ^ j ≤ 2 * (70020105129170771310930252 % 2279447 ^ j)).card :=
  erdos396_carry_cert 2279447 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_2279447 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_58 : padicValNat 4036171 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 4036171 ^ j ≤ 2 * (70020105129170771310930252 % 4036171 ^ j)).card :=
  erdos396_carry_cert 4036171 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_4036171 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_59 : padicValNat 4814779 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 4814779 ^ j ≤ 2 * (70020105129170771310930252 % 4814779 ^ j)).card :=
  erdos396_carry_cert 4814779 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_4814779 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_60 : padicValNat 9531773 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 9531773 ^ j ≤ 2 * (70020105129170771310930252 % 9531773 ^ j)).card :=
  erdos396_carry_cert 9531773 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_9531773 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_61 : padicValNat 11461433 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 11461433 ^ j ≤ 2 * (70020105129170771310930252 % 11461433 ^ j)).card :=
  erdos396_carry_cert 11461433 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_11461433 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_62 : padicValNat 15754457 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 15754457 ^ j ≤ 2 * (70020105129170771310930252 % 15754457 ^ j)).card :=
  erdos396_carry_cert 15754457 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_15754457 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_63 : padicValNat 28837519 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 28837519 ^ j ≤ 2 * (70020105129170771310930252 % 28837519 ^ j)).card :=
  erdos396_carry_cert 28837519 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_28837519 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_64 : padicValNat 31055489 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 31055489 ^ j ≤ 2 * (70020105129170771310930252 % 31055489 ^ j)).card :=
  erdos396_carry_cert 31055489 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_31055489 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_65 : padicValNat 56040433 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 56040433 ^ j ≤ 2 * (70020105129170771310930252 % 56040433 ^ j)).card :=
  erdos396_carry_cert 56040433 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_56040433 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_66 : padicValNat 203616431 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 203616431 ^ j ≤ 2 * (70020105129170771310930252 % 203616431 ^ j)).card :=
  erdos396_carry_cert 203616431 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_203616431 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_67 : padicValNat 416399407 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 416399407 ^ j ≤ 2 * (70020105129170771310930252 % 416399407 ^ j)).card :=
  erdos396_carry_cert 416399407 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_416399407 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_68 : padicValNat 489009011 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 489009011 ^ j ≤ 2 * (70020105129170771310930252 % 489009011 ^ j)).card :=
  erdos396_carry_cert 489009011 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_489009011 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_69 : padicValNat 499642747 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 499642747 ^ j ≤ 2 * (70020105129170771310930252 % 499642747 ^ j)).card :=
  erdos396_carry_cert 499642747 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_499642747 (by norm_num) (by decide +kernel)
    {3} (by decide) (by decide +kernel)

lemma erdos396_val_70 : padicValNat 1040026609 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 1040026609 ^ j ≤ 2 * (70020105129170771310930252 % 1040026609 ^ j)).card :=
  erdos396_carry_cert 1040026609 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_1040026609 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_71 : padicValNat 1330568599 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 1330568599 ^ j ≤ 2 * (70020105129170771310930252 % 1330568599 ^ j)).card :=
  erdos396_carry_cert 1330568599 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_1330568599 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_72 : padicValNat 2579517293 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 2579517293 ^ j ≤ 2 * (70020105129170771310930252 % 2579517293 ^ j)).card :=
  erdos396_carry_cert 2579517293 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_2579517293 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_73 : padicValNat 2811892771 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 2811892771 ^ j ≤ 2 * (70020105129170771310930252 % 2811892771 ^ j)).card :=
  erdos396_carry_cert 2811892771 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_2811892771 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_74 : padicValNat 4205234533 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 4205234533 ^ j ≤ 2 * (70020105129170771310930252 % 4205234533 ^ j)).card :=
  erdos396_carry_cert 4205234533 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_4205234533 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_75 : padicValNat 5634166019 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 5634166019 ^ j ≤ 2 * (70020105129170771310930252 % 5634166019 ^ j)).card :=
  erdos396_carry_cert 5634166019 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_5634166019 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_76 : padicValNat 127699997339 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 127699997339 ^ j ≤ 2 * (70020105129170771310930252 % 127699997339 ^ j)).card :=
  erdos396_carry_cert 127699997339 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_127699997339 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_77 : padicValNat 152601406289 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 152601406289 ^ j ≤ 2 * (70020105129170771310930252 % 152601406289 ^ j)).card :=
  erdos396_carry_cert 152601406289 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_152601406289 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_78 : padicValNat 341614073503 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 341614073503 ^ j ≤ 2 * (70020105129170771310930252 % 341614073503 ^ j)).card :=
  erdos396_carry_cert 341614073503 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_341614073503 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_79 : padicValNat 3416140735031 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 3416140735031 ^ j ≤ 2 * (70020105129170771310930252 % 3416140735031 ^ j)).card :=
  erdos396_carry_cert 3416140735031 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_3416140735031 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_80 : padicValNat 3759509492579 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 3759509492579 ^ j ≤ 2 * (70020105129170771310930252 % 3759509492579 ^ j)).card :=
  erdos396_carry_cert 3759509492579 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_3759509492579 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_81 : padicValNat 3763096156583 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 3763096156583 ^ j ≤ 2 * (70020105129170771310930252 % 3763096156583 ^ j)).card :=
  erdos396_carry_cert 3763096156583 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_3763096156583 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_82 : padicValNat 6543483673931 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 6543483673931 ^ j ≤ 2 * (70020105129170771310930252 % 6543483673931 ^ j)).card :=
  erdos396_carry_cert 6543483673931 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_6543483673931 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_83 : padicValNat 6832281470059 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 6832281470059 ^ j ≤ 2 * (70020105129170771310930252 % 6832281470059 ^ j)).card :=
  erdos396_carry_cert 6832281470059 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_6832281470059 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_val_84 : padicValNat 10228561149857 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 ≤
    ((Finset.Ico 1 (2 * 70020105129170771310930252 + 1)).filter fun j => 10228561149857 ^ j ≤ 2 * (70020105129170771310930252 % 10228561149857 ^ j)).card :=
  erdos396_carry_cert 10228561149857 1 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 70020105129170771310930252 erdos396_pr_10228561149857 (by norm_num) (by decide +kernel)
    {2} (by decide) (by decide +kernel)

lemma erdos396_prod : ∏ i ∈ Finset.range 18, (70020105129170771310930252 - i) = 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

lemma erdos396_fac : (1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000 : ℕ) = 2 ^ 19 * (3 ^ 9 * (5 ^ 6 * (7 ^ 3 * (11 ^ 2 * (13 ^ 1 * (17 ^ 1 * (19 ^ 1 * (23 ^ 1 * (29 ^ 1 * (41 ^ 1 * (43 ^ 2 * (47 ^ 1 * (71 ^ 1 * (79 ^ 1 * (89 ^ 1 * (107 ^ 1 * (127 ^ 1 * (137 ^ 1 * (151 ^ 1 * (157 ^ 1 * (163 ^ 1 * (191 ^ 1 * (293 ^ 1 * (347 ^ 1 * (379 ^ 1 * (563 ^ 1 * (829 ^ 1 * (1373 ^ 1 * (4201 ^ 1 * (5009 ^ 1 * (5351 ^ 1 * (5503 ^ 1 * (6481 ^ 1 * (7129 ^ 1 * (8963 ^ 1 * (10301 ^ 1 * (11489 ^ 1 * (12583 ^ 1 * (22907 ^ 1 * (35083 ^ 1 * (40639 ^ 1 * (41023 ^ 1 * (51383 ^ 1 * (53309 ^ 1 * (95717 ^ 1 * (140729 ^ 1 * (144103 ^ 1 * (150077 ^ 1 * (184157 ^ 1 * (227719 ^ 1 * (230203 ^ 1 * (390809 ^ 1 * (407707 ^ 1 * (667103 ^ 1 * (1051277 ^ 1 * (1183993 ^ 1 * (2279447 ^ 1 * (4036171 ^ 1 * (4814779 ^ 1 * (9531773 ^ 1 * (11461433 ^ 1 * (15754457 ^ 1 * (28837519 ^ 1 * (31055489 ^ 1 * (56040433 ^ 1 * (203616431 ^ 1 * (416399407 ^ 1 * (489009011 ^ 1 * (499642747 ^ 1 * (1040026609 ^ 1 * (1330568599 ^ 1 * (2579517293 ^ 1 * (2811892771 ^ 1 * (4205234533 ^ 1 * (5634166019 ^ 1 * (127699997339 ^ 1 * (152601406289 ^ 1 * (341614073503 ^ 1 * (3416140735031 ^ 1 * (3759509492579 ^ 1 * (3763096156583 ^ 1 * (6543483673931 ^ 1 * (6832281470059 ^ 1 * (10228561149857 ^ 1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  decide +kernel

lemma erdos396_main : Nat.descFactorial 70020105129170771310930252 18 ∣ Nat.centralBinom 70020105129170771310930252 := by
  have hne : ∀ i ∈ Finset.range 18, (70020105129170771310930252 : ℕ) - i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hprod : (∏ i ∈ Finset.range 18, (70020105129170771310930252 - i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hch : (2 * 70020105129170771310930252).choose 70020105129170771310930252 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.centralBinom_eq_two_mul_choose]
  rw [← Nat.factorization_prime_le_iff_dvd hprod hch]
  intro p hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, kummer396_carries p 70020105129170771310930252 hp, erdos396_prod]
  by_cases hd : p ∣ 1636852902119759448494699565760565383792924803537985090340349714092821005925580013953910658634834617602696010436773238583264902035859665817895240443360612970740757311273452357102096236869243440887951577712537958506430078125268692930083345391529582612554966036968926061465116565487054791582994831095690544521753672638055302397326966493482209390152166027022893567869083832726680820459635735639510797381338705659760828347713511992593204610633058646969785531457536000000
  · rw [erdos396_fac] at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_0
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_1
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_2
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_7).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_3
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_11).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_4
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_13).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_5
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_17).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_6
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_19).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_7
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_23).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_8
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_29).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_9
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_41).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_10
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_43).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_11
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_47).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_12
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_71).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_13
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_79).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_14
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_89).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_15
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_107).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_16
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_127).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_17
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_137).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_18
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_151).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_19
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_157).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_20
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_163).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_21
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_191).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_22
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_293).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_23
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_347).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_24
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_379).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_25
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_563).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_26
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_829).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_27
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1373).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_28
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4201).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_29
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5009).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_30
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5351).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_31
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5503).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_32
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_6481).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_33
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_7129).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_34
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_8963).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_35
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_10301).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_36
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_11489).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_37
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_12583).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_38
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_22907).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_39
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_35083).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_40
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_40639).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_41
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_41023).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_42
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_51383).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_43
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_53309).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_44
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_95717).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_45
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_140729).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_46
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_144103).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_47
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_150077).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_48
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_184157).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_49
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_227719).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_50
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_230203).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_51
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_390809).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_52
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_407707).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_53
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_667103).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_54
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1051277).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_55
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1183993).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_56
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2279447).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_57
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4036171).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_58
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4814779).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_59
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_9531773).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_60
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_11461433).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_61
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_15754457).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_62
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_28837519).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_63
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_31055489).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_64
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_56040433).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_65
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_203616431).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_66
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_416399407).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_67
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_489009011).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_68
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_499642747).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_69
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1040026609).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_70
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_1330568599).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_71
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2579517293).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_72
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_2811892771).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_73
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_4205234533).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_74
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_5634166019).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_75
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_127699997339).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_76
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_152601406289).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_77
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_341614073503).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_78
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3416140735031).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_79
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3759509492579).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_80
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_3763096156583).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_81
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_6543483673931).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_82
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_6832281470059).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_83
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_10228561149857).mp (hp.dvd_of_dvd_pow h)
      exact erdos396_val_84
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H2 :=
  ⟨70020105129170771310930252, OMA.Helpers.erdos396_main⟩
