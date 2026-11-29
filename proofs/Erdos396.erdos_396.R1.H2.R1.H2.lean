import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

-- Credit: @Salofe for the witness, its factorization, and the Lucas primality certificates.
-- The 85 prime powers are recorded once. A single verifier counts the first
-- 32 possible carries at every listed prime and checks the required divisibility bound.

namespace OMA.Helpers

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

private abbrev Row := Nat.Primes × ℕ
private def factorProduct (rows : List Row) : ℕ :=
  (rows.map fun r => r.1.val ^ r.2).prod

private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (rows : List Row)
    (hd : p ∣ factorProduct rows) : ∃ r ∈ rows, r.1.val = p := by
  induction rows with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a rows ih =>
    change p ∣ a.1.val ^ a.2 * factorProduct rows at hd
    obtain h | h := hp.dvd_mul.mp hd
    · exact ⟨a, .head _, ((Nat.prime_dvd_prime_iff_eq hp a.1.property).mp
        (hp.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨r, hr, heq⟩ := ih h
      exact ⟨r, .tail _ hr, heq⟩

private def primePower {p : ℕ} (hp : p.Prime) (e : ℕ) : Row := (⟨p, hp⟩, e)

private theorem prime_of_factor_certificate {p : ℕ} (a : ℕ) (rows : List Row)
    (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64) (hf : p - 1 = factorProduct rows)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hc : ∀ r ∈ rows, erdos396_pm p a 64 ((p - 1) / r.1.val) ≠ 1) : p.Prime := by
  refine erdos396_lucas p a hp1 hp2 ha ?_
  intro q hq hd
  obtain ⟨r, hr, heq⟩ := mem_of_dvd_product hq rows (hf ▸ hd)
  simpa only [heq] using hc r hr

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
  apply prime_of_factor_certificate 7 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 1, primePower erdos396_pr_97 1, primePower erdos396_pr_49549 1] <;> decide +kernel

lemma erdos396_pr_242621 : Nat.Prime 242621 := by norm_num

lemma erdos396_pr_31055489 : Nat.Prime 31055489 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 7, primePower erdos396_pr_242621 1] <;> decide +kernel

lemma erdos396_pr_9811 : Nat.Prime 9811 := by norm_num

lemma erdos396_pr_56040433 : Nat.Prime 56040433 := by
  apply prime_of_factor_certificate 5 [primePower erdos396_pr_2 4, primePower erdos396_pr_3 1, primePower erdos396_pr_7 1, primePower erdos396_pr_17 1, primePower erdos396_pr_9811 1] <;> decide +kernel

lemma erdos396_pr_83 : Nat.Prime 83 := by norm_num

lemma erdos396_pr_245321 : Nat.Prime 245321 := by norm_num

lemma erdos396_pr_203616431 : Nat.Prime 203616431 := by
  apply prime_of_factor_certificate 7 [primePower erdos396_pr_2 1, primePower erdos396_pr_5 1, primePower erdos396_pr_83 1, primePower erdos396_pr_245321 1] <;> decide +kernel

lemma erdos396_pr_37 : Nat.Prime 37 := by norm_num

lemma erdos396_pr_81551 : Nat.Prime 81551 := by norm_num

lemma erdos396_pr_416399407 : Nat.Prime 416399407 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 1, primePower erdos396_pr_23 1, primePower erdos396_pr_37 1, primePower erdos396_pr_81551 1] <;> decide +kernel

lemma erdos396_pr_72019 : Nat.Prime 72019 := by norm_num

lemma erdos396_pr_489009011 : Nat.Prime 489009011 := by
  apply prime_of_factor_certificate 7 [primePower erdos396_pr_2 1, primePower erdos396_pr_5 1, primePower erdos396_pr_7 1, primePower erdos396_pr_97 1, primePower erdos396_pr_72019 1] <;> decide +kernel

lemma erdos396_pr_463 : Nat.Prime 463 := by norm_num

lemma erdos396_pr_4861 : Nat.Prime 4861 := by norm_num

lemma erdos396_pr_499642747 : Nat.Prime 499642747 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 1, primePower erdos396_pr_37 1, primePower erdos396_pr_463 1, primePower erdos396_pr_4861 1] <;> decide +kernel

lemma erdos396_pr_2407469 : Nat.Prime 2407469 := by norm_num

lemma erdos396_pr_1040026609 : Nat.Prime 1040026609 := by
  apply prime_of_factor_certificate 7 [primePower erdos396_pr_2 4, primePower erdos396_pr_3 3, primePower erdos396_pr_2407469 1] <;> decide +kernel

lemma erdos396_pr_1447 : Nat.Prime 1447 := by norm_num

lemma erdos396_pr_19157 : Nat.Prime 19157 := by norm_num

lemma erdos396_pr_221761433 : Nat.Prime 221761433 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 3, primePower erdos396_pr_1447 1, primePower erdos396_pr_19157 1] <;> decide +kernel

lemma erdos396_pr_1330568599 : Nat.Prime 1330568599 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 1, primePower erdos396_pr_221761433 1] <;> decide +kernel

lemma erdos396_pr_3085547 : Nat.Prime 3085547 := by norm_num

lemma erdos396_pr_2579517293 : Nat.Prime 2579517293 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 2, primePower erdos396_pr_11 1, primePower erdos396_pr_19 1, primePower erdos396_pr_3085547 1] <;> decide +kernel

lemma erdos396_pr_421 : Nat.Prime 421 := by norm_num

lemma erdos396_pr_18553 : Nat.Prime 18553 := by norm_num

lemma erdos396_pr_31243253 : Nat.Prime 31243253 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 2, primePower erdos396_pr_421 1, primePower erdos396_pr_18553 1] <;> decide +kernel

lemma erdos396_pr_2811892771 : Nat.Prime 2811892771 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 2, primePower erdos396_pr_5 1, primePower erdos396_pr_31243253 1] <;> decide +kernel

lemma erdos396_pr_15236357 : Nat.Prime 15236357 := by norm_num

lemma erdos396_pr_4205234533 : Nat.Prime 4205234533 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 2, primePower erdos396_pr_3 1, primePower erdos396_pr_23 1, primePower erdos396_pr_15236357 1] <;> decide +kernel

lemma erdos396_pr_2081 : Nat.Prime 2081 := by norm_num

lemma erdos396_pr_3719 : Nat.Prime 3719 := by norm_num

lemma erdos396_pr_216698693 : Nat.Prime 216698693 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 2, primePower erdos396_pr_7 1, primePower erdos396_pr_2081 1, primePower erdos396_pr_3719 1] <;> decide +kernel

lemma erdos396_pr_5634166019 : Nat.Prime 5634166019 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 1, primePower erdos396_pr_13 1, primePower erdos396_pr_216698693 1] <;> decide +kernel

lemma erdos396_pr_149 : Nat.Prime 149 := by norm_num

lemma erdos396_pr_5153 : Nat.Prime 5153 := by norm_num

lemma erdos396_pr_428523481 : Nat.Prime 428523481 := by
  apply prime_of_factor_certificate 17 [primePower erdos396_pr_2 3, primePower erdos396_pr_3 3, primePower erdos396_pr_5 1, primePower erdos396_pr_7 1, primePower erdos396_pr_11 1, primePower erdos396_pr_5153 1] <;> decide +kernel

lemma erdos396_pr_127699997339 : Nat.Prime 127699997339 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 1, primePower erdos396_pr_149 1, primePower erdos396_pr_428523481 1] <;> decide +kernel

lemma erdos396_pr_18077 : Nat.Prime 18077 := by norm_num

lemma erdos396_pr_3541 : Nat.Prime 3541 := by norm_num

lemma erdos396_pr_152601406289 : Nat.Prime 152601406289 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 4, primePower erdos396_pr_149 1, primePower erdos396_pr_3541 1, primePower erdos396_pr_18077 1] <;> decide +kernel

lemma erdos396_pr_1627 : Nat.Prime 1627 := by norm_num

lemma erdos396_pr_30941 : Nat.Prime 30941 := by norm_num

lemma erdos396_pr_341614073503 : Nat.Prime 341614073503 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 2, primePower erdos396_pr_13 1, primePower erdos396_pr_29 1, primePower erdos396_pr_1627 1, primePower erdos396_pr_30941 1] <;> decide +kernel

lemma erdos396_pr_3416140735031 : Nat.Prime 3416140735031 := by
  apply prime_of_factor_certificate 13 [primePower erdos396_pr_2 1, primePower erdos396_pr_5 1, primePower erdos396_pr_341614073503 1] <;> decide +kernel

lemma erdos396_pr_853 : Nat.Prime 853 := by norm_num

lemma erdos396_pr_877 : Nat.Prime 877 := by norm_num

lemma erdos396_pr_2699 : Nat.Prime 2699 := by norm_num

lemma erdos396_pr_3759509492579 : Nat.Prime 3759509492579 := by
  apply prime_of_factor_certificate 6 [primePower erdos396_pr_2 1, primePower erdos396_pr_7 2, primePower erdos396_pr_19 1, primePower erdos396_pr_853 1, primePower erdos396_pr_877 1, primePower erdos396_pr_2699 1] <;> decide +kernel

lemma erdos396_pr_2630399 : Nat.Prime 2630399 := by norm_num

lemma erdos396_pr_6011 : Nat.Prime 6011 := by norm_num

lemma erdos396_pr_3763096156583 : Nat.Prime 3763096156583 := by
  apply prime_of_factor_certificate 5 [primePower erdos396_pr_2 1, primePower erdos396_pr_7 1, primePower erdos396_pr_17 1, primePower erdos396_pr_6011 1, primePower erdos396_pr_2630399 1] <;> decide +kernel

lemma erdos396_pr_223 : Nat.Prime 223 := by norm_num

lemma erdos396_pr_92413 : Nat.Prime 92413 := by norm_num

lemma erdos396_pr_82432397 : Nat.Prime 82432397 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 2, primePower erdos396_pr_223 1, primePower erdos396_pr_92413 1] <;> decide +kernel

lemma erdos396_pr_93478338199 : Nat.Prime 93478338199 := by
  apply prime_of_factor_certificate 12 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 4, primePower erdos396_pr_7 1, primePower erdos396_pr_82432397 1] <;> decide +kernel

lemma erdos396_pr_6543483673931 : Nat.Prime 6543483673931 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 1, primePower erdos396_pr_5 1, primePower erdos396_pr_7 1, primePower erdos396_pr_93478338199 1] <;> decide +kernel

lemma erdos396_pr_6832281470059 : Nat.Prime 6832281470059 := by
  apply prime_of_factor_certificate 2 [primePower erdos396_pr_2 1, primePower erdos396_pr_3 3, primePower erdos396_pr_11 1, primePower erdos396_pr_19 1, primePower erdos396_pr_4201 1, primePower erdos396_pr_144103 1] <;> decide +kernel

lemma erdos396_pr_733 : Nat.Prime 733 := by norm_num

lemma erdos396_pr_1519423 : Nat.Prime 1519423 := by norm_num

lemma erdos396_pr_10228561149857 : Nat.Prime 10228561149857 := by
  apply prime_of_factor_certificate 3 [primePower erdos396_pr_2 5, primePower erdos396_pr_7 1, primePower erdos396_pr_41 1, primePower erdos396_pr_733 1, primePower erdos396_pr_1519423 1] <;> decide +kernel

private def carryCount (n p b : ℕ) : ℕ :=
  ((Finset.Ico 1 b).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

private theorem divides_of_cert {n k b : ℕ} (rows : List Row) (hb : b ≤ 2 * n + 1)
    (hf : n.descFactorial k = factorProduct rows) (hpos : factorProduct rows ≠ 0)
    (hc : ∀ r ∈ rows, ¬ r.1.val ^ (carryCount n r.1.val b + 1) ∣ factorProduct rows) :
    n.descFactorial k ∣ n.centralBinom := by
  rw [hf, ← Nat.factorization_prime_le_iff_dvd hpos (Nat.centralBinom_ne_zero _)]
  intro p hp
  by_cases hd : p ∣ factorProduct rows
  · obtain ⟨r, hr, heq⟩ := mem_of_dvd_product hp rows hd
    have hcap := hc r hr
    rw [heq, hp.pow_dvd_iff_le_factorization hpos] at hcap
    have hlow : (factorProduct rows).factorization p ≤ carryCount n p b := by omega
    refine hlow.trans ?_
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_of_le (Nat.log_le_self p (n+n)))]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hcj⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨?_, by simpa only [two_mul] using hcj⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨hj1, by omega⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private abbrev witness : ℕ := 70020105129170771310930252

private def factorRows : List Row := [
  primePower erdos396_pr_2 19,
  primePower erdos396_pr_3 9,
  primePower erdos396_pr_5 6,
  primePower erdos396_pr_7 3,
  primePower erdos396_pr_11 2,
  primePower erdos396_pr_13 1,
  primePower erdos396_pr_17 1,
  primePower erdos396_pr_19 1,
  primePower erdos396_pr_23 1,
  primePower erdos396_pr_29 1,
  primePower erdos396_pr_41 1,
  primePower erdos396_pr_43 2,
  primePower erdos396_pr_47 1,
  primePower erdos396_pr_71 1,
  primePower erdos396_pr_79 1,
  primePower erdos396_pr_89 1,
  primePower erdos396_pr_107 1,
  primePower erdos396_pr_127 1,
  primePower erdos396_pr_137 1,
  primePower erdos396_pr_151 1,
  primePower erdos396_pr_157 1,
  primePower erdos396_pr_163 1,
  primePower erdos396_pr_191 1,
  primePower erdos396_pr_293 1,
  primePower erdos396_pr_347 1,
  primePower erdos396_pr_379 1,
  primePower erdos396_pr_563 1,
  primePower erdos396_pr_829 1,
  primePower erdos396_pr_1373 1,
  primePower erdos396_pr_4201 1,
  primePower erdos396_pr_5009 1,
  primePower erdos396_pr_5351 1,
  primePower erdos396_pr_5503 1,
  primePower erdos396_pr_6481 1,
  primePower erdos396_pr_7129 1,
  primePower erdos396_pr_8963 1,
  primePower erdos396_pr_10301 1,
  primePower erdos396_pr_11489 1,
  primePower erdos396_pr_12583 1,
  primePower erdos396_pr_22907 1,
  primePower erdos396_pr_35083 1,
  primePower erdos396_pr_40639 1,
  primePower erdos396_pr_41023 1,
  primePower erdos396_pr_51383 1,
  primePower erdos396_pr_53309 1,
  primePower erdos396_pr_95717 1,
  primePower erdos396_pr_140729 1,
  primePower erdos396_pr_144103 1,
  primePower erdos396_pr_150077 1,
  primePower erdos396_pr_184157 1,
  primePower erdos396_pr_227719 1,
  primePower erdos396_pr_230203 1,
  primePower erdos396_pr_390809 1,
  primePower erdos396_pr_407707 1,
  primePower erdos396_pr_667103 1,
  primePower erdos396_pr_1051277 1,
  primePower erdos396_pr_1183993 1,
  primePower erdos396_pr_2279447 1,
  primePower erdos396_pr_4036171 1,
  primePower erdos396_pr_4814779 1,
  primePower erdos396_pr_9531773 1,
  primePower erdos396_pr_11461433 1,
  primePower erdos396_pr_15754457 1,
  primePower erdos396_pr_28837519 1,
  primePower erdos396_pr_31055489 1,
  primePower erdos396_pr_56040433 1,
  primePower erdos396_pr_203616431 1,
  primePower erdos396_pr_416399407 1,
  primePower erdos396_pr_489009011 1,
  primePower erdos396_pr_499642747 1,
  primePower erdos396_pr_1040026609 1,
  primePower erdos396_pr_1330568599 1,
  primePower erdos396_pr_2579517293 1,
  primePower erdos396_pr_2811892771 1,
  primePower erdos396_pr_4205234533 1,
  primePower erdos396_pr_5634166019 1,
  primePower erdos396_pr_127699997339 1,
  primePower erdos396_pr_152601406289 1,
  primePower erdos396_pr_341614073503 1,
  primePower erdos396_pr_3416140735031 1,
  primePower erdos396_pr_3759509492579 1,
  primePower erdos396_pr_3763096156583 1,
  primePower erdos396_pr_6543483673931 1,
  primePower erdos396_pr_6832281470059 1,
  primePower erdos396_pr_10228561149857 1]

theorem erdos396_main : witness.descFactorial 18 ∣ witness.centralBinom := by
  apply divides_of_cert (b := 33) factorRows <;> decide +kernel

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H2 :=
  ⟨_, OMA.Helpers.erdos396_main⟩
