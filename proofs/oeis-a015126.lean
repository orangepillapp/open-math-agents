import OMAStatements.S_oeis_a015126
namespace Trial015126


def target : ℕ := 75058848464896
def oddWitness : ℕ := 151221503489655
def evenWitness : ℕ := 150126286864384

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma prime17477 : Nat.Prime 17477 := by norm_num

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma evenWitness_totient : Nat.totient evenWitness = target := by
  have hc : Nat.Coprime ((2 : ℕ) ^ 33) 17477 := by norm_num
  rw [show evenWitness = (2 : ℕ) ^ 33 * 17477 by norm_num [evenWitness]]
  rw [Nat.totient_mul hc, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega),
    Nat.totient_prime prime17477]
  norm_num [target]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma oddWitness_totient : Nat.totient oddWitness = target := by
  rw [show oddWitness = (((3 * 5 * 17 * 137) * 257 ^ 2) * 65537 : ℕ) by norm_num [oddWitness]]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17 * 137 * 257 ^ 2) 65537)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17 * 137) (257 ^ 2))]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17) 137)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5) 17)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime 3 5)]
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 257) (by omega)]
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 17),
    Nat.totient_prime (by norm_num : Nat.Prime 137),
    Nat.totient_prime (by norm_num : Nat.Prime 65537)]
  norm_num [target]



def tp (p e : ℕ) : ℕ := if e = 0 then 1 else p ^ (e - 1) * (p - 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma exponent_bound {n p t b : ℕ} (hn : n ≠ 0)
    (hphi : Nat.totient n = t) (hnot : ¬ p ^ b ∣ t) : n.factorization p ≤ b := by
  by_contra h
  have he : b + 1 ≤ n.factorization p := by omega
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors
    (Finsupp.mem_support_iff.2 (by omega : n.factorization p ≠ 0))
  have hd : p ^ (b + 1) ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 he
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hp, hphi] at ht
  exact hnot (dvd_trans (dvd_mul_right _ _) ht)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma prod_repr {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : n.factorization.support ⊆ s) :
    n = ∏ p ∈ s, p ^ n.factorization p := by
  exact (Nat.prod_factorization_pow_eq_self hn).symm.trans
    (Finsupp.prod_of_support_subset _ hs (fun p e => p ^ e) (by simp))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma totient_repr {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : n.factorization.support ⊆ s) :
    Nat.totient n = ∏ p ∈ s, tp p (n.factorization p) := by
  rw [Nat.totient_eq_prod_factorization hn]
  calc
    _ = n.factorization.prod tp := by
      apply Finsupp.prod_congr
      intro p hp
      simp only [Finsupp.mem_support_iff] at hp
      simp [tp, hp]
    _ = _ := Finsupp.prod_of_support_subset _ hs _ (by simp [tp])
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma finite_certificate : ∀ (a b : Fin 2) (c : Fin 3) (d : Fin 2) (e : Fin 3)
    (f g h i : Fin 2),
    tp 3 a * tp 5 b * tp 17 c * tp 137 d * tp 257 e *
      tp 17477 f * tp 65537 g * tp 557057 h * tp 2281701377 i = 75058848464896 →
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 1 ∧ e.val = 2 ∧
      f.val = 0 ∧ g.val = 1 ∧ h.val = 0 ∧ i.val = 0) := by
  decide +kernel


/- An elementary complete divisor decomposition of the target totient. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma divisor_target_form {d : ℕ} (hd : d ∣ 75058848464896) :
    ∃ a b c : ℕ, a ≤ 34 ∧ (b = 1 ∨ b = 17) ∧ (c = 1 ∨ c = 257) ∧
      d = 2^a*b*c := by
  have hd' : d ∣ (2^34 * 17) * 257 := by norm_num at ⊢; exact hd
  obtain ⟨x, c, hx, hc, hdc⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
  obtain ⟨u, b, hu, hb, hxb⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨a, ha, hua⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  refine ⟨a, b, c, ha, (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hb,
    (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hc, ?_⟩
  rw [hdc, hxb, hua]

/- Complete list of odd primes whose predecessor divides the target.
Composite branches carry explicit proper divisors, checked by `norm_num`.
No primality oracle or native computation is used. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
theorem prime_predecessor_dvd_target {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hd : p - 1 ∣ 75058848464896) :
    p ∈ ({3, 5, 17, 137, 257, 17477, 65537, 557057, 2281701377} : Finset ℕ) := by
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := divisor_target_form hd
  have hpos := hp.one_lt
  have heq' : p = 2^a*b*c+1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · interval_cases a
    · -- a = 0; b = 1; c = 1; candidate 2
      norm_num at heq'
      subst p
      exact (hp2 rfl).elim
    · -- a = 1; b = 1; c = 1; candidate 3
      norm_num at heq'
      subst p
      norm_num
    · -- a = 2; b = 1; c = 1; candidate 5
      norm_num at heq'
      subst p
      norm_num
    · -- a = 3; b = 1; c = 1; candidate 9
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 4; b = 1; c = 1; candidate 17
      norm_num at heq'
      subst p
      norm_num
    · -- a = 5; b = 1; c = 1; candidate 33
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 6; b = 1; c = 1; candidate 65
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 7; b = 1; c = 1; candidate 129
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 8; b = 1; c = 1; candidate 257
      norm_num at heq'
      subst p
      norm_num
    · -- a = 9; b = 1; c = 1; candidate 513
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 10; b = 1; c = 1; candidate 1025
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 11; b = 1; c = 1; candidate 2049
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 12; b = 1; c = 1; candidate 4097
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 13; b = 1; c = 1; candidate 8193
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 14; b = 1; c = 1; candidate 16385
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 15; b = 1; c = 1; candidate 32769
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 16; b = 1; c = 1; candidate 65537
      norm_num at heq'
      subst p
      norm_num
    · -- a = 17; b = 1; c = 1; candidate 131073
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 18; b = 1; c = 1; candidate 262145
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 19; b = 1; c = 1; candidate 524289
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 20; b = 1; c = 1; candidate 1048577
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 21; b = 1; c = 1; candidate 2097153
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 22; b = 1; c = 1; candidate 4194305
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 23; b = 1; c = 1; candidate 8388609
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 24; b = 1; c = 1; candidate 16777217
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 25; b = 1; c = 1; candidate 33554433
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 26; b = 1; c = 1; candidate 67108865
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 27; b = 1; c = 1; candidate 134217729
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 28; b = 1; c = 1; candidate 268435457
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 29; b = 1; c = 1; candidate 536870913
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 30; b = 1; c = 1; candidate 1073741825
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 31; b = 1; c = 1; candidate 2147483649
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 32; b = 1; c = 1; candidate 4294967297
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 33; b = 1; c = 1; candidate 8589934593
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 34; b = 1; c = 1; candidate 17179869185
      norm_num at heq'
      subst p
      norm_num at hp
  · interval_cases a
    · -- a = 0; b = 1; c = 257; candidate 258
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 1; b = 1; c = 257; candidate 515
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 2; b = 1; c = 257; candidate 1029
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 3; b = 1; c = 257; candidate 2057
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 4; b = 1; c = 257; candidate 4113
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 5; b = 1; c = 257; candidate 8225
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 6; b = 1; c = 257; candidate 16449
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 7; b = 1; c = 257; candidate 32897
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 8; b = 1; c = 257; candidate 65793
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 9; b = 1; c = 257; candidate 131585
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 10; b = 1; c = 257; candidate 263169
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 11; b = 1; c = 257; candidate 526337
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 12; b = 1; c = 257; candidate 1052673
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 13; b = 1; c = 257; candidate 2105345
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 14; b = 1; c = 257; candidate 4210689
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 15; b = 1; c = 257; candidate 8421377
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 16; b = 1; c = 257; candidate 16842753
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 17; b = 1; c = 257; candidate 33685505
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 18; b = 1; c = 257; candidate 67371009
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 19; b = 1; c = 257; candidate 134742017
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 20; b = 1; c = 257; candidate 269484033
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 21; b = 1; c = 257; candidate 538968065
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 22; b = 1; c = 257; candidate 1077936129
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 23; b = 1; c = 257; candidate 2155872257
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 24; b = 1; c = 257; candidate 4311744513
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 25; b = 1; c = 257; candidate 8623489025
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 26; b = 1; c = 257; candidate 17246978049
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 27; b = 1; c = 257; candidate 34493956097
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 28; b = 1; c = 257; candidate 68987912193
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 29; b = 1; c = 257; candidate 137975824385
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 30; b = 1; c = 257; candidate 275951648769
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 31; b = 1; c = 257; candidate 551903297537
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 32; b = 1; c = 257; candidate 1103806595073
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 33; b = 1; c = 257; candidate 2207613190145
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 34; b = 1; c = 257; candidate 4415226380289
      norm_num at heq'
      subst p
      norm_num at hp
  · interval_cases a
    · -- a = 0; b = 17; c = 1; candidate 18
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 1; b = 17; c = 1; candidate 35
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 2; b = 17; c = 1; candidate 69
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 3; b = 17; c = 1; candidate 137
      norm_num at heq'
      subst p
      norm_num
    · -- a = 4; b = 17; c = 1; candidate 273
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 5; b = 17; c = 1; candidate 545
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 6; b = 17; c = 1; candidate 1089
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 7; b = 17; c = 1; candidate 2177
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 8; b = 17; c = 1; candidate 4353
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 9; b = 17; c = 1; candidate 8705
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 10; b = 17; c = 1; candidate 17409
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 11; b = 17; c = 1; candidate 34817
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 12; b = 17; c = 1; candidate 69633
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 13; b = 17; c = 1; candidate 139265
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 14; b = 17; c = 1; candidate 278529
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 15; b = 17; c = 1; candidate 557057
      norm_num at heq'
      subst p
      norm_num
    · -- a = 16; b = 17; c = 1; candidate 1114113
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 17; b = 17; c = 1; candidate 2228225
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 18; b = 17; c = 1; candidate 4456449
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 19; b = 17; c = 1; candidate 8912897
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 20; b = 17; c = 1; candidate 17825793
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 21; b = 17; c = 1; candidate 35651585
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 22; b = 17; c = 1; candidate 71303169
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 23; b = 17; c = 1; candidate 142606337
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 24; b = 17; c = 1; candidate 285212673
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 25; b = 17; c = 1; candidate 570425345
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 26; b = 17; c = 1; candidate 1140850689
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 27; b = 17; c = 1; candidate 2281701377
      norm_num at heq'
      subst p
      norm_num
    · -- a = 28; b = 17; c = 1; candidate 4563402753
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 29; b = 17; c = 1; candidate 9126805505
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 30; b = 17; c = 1; candidate 18253611009
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 31; b = 17; c = 1; candidate 36507222017
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 32; b = 17; c = 1; candidate 73014444033
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 33; b = 17; c = 1; candidate 146028888065
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 34; b = 17; c = 1; candidate 292057776129
      norm_num at heq'
      subst p
      norm_num at hp
  · interval_cases a
    · -- a = 0; b = 17; c = 257; candidate 4370
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 1; b = 17; c = 257; candidate 8739
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 2; b = 17; c = 257; candidate 17477
      norm_num at heq'
      subst p
      norm_num
    · -- a = 3; b = 17; c = 257; candidate 34953
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 4; b = 17; c = 257; candidate 69905
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 5; b = 17; c = 257; candidate 139809
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 6; b = 17; c = 257; candidate 279617
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 7; b = 17; c = 257; candidate 559233
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 8; b = 17; c = 257; candidate 1118465
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 9; b = 17; c = 257; candidate 2236929
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 10; b = 17; c = 257; candidate 4473857
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 11; b = 17; c = 257; candidate 8947713
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 12; b = 17; c = 257; candidate 17895425
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 13; b = 17; c = 257; candidate 35790849
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 14; b = 17; c = 257; candidate 71581697
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 15; b = 17; c = 257; candidate 143163393
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 16; b = 17; c = 257; candidate 286326785
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 17; b = 17; c = 257; candidate 572653569
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 18; b = 17; c = 257; candidate 1145307137
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 19; b = 17; c = 257; candidate 2290614273
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 20; b = 17; c = 257; candidate 4581228545
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 21; b = 17; c = 257; candidate 9162457089
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 22; b = 17; c = 257; candidate 18324914177
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 23; b = 17; c = 257; candidate 36649828353
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 24; b = 17; c = 257; candidate 73299656705
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 25; b = 17; c = 257; candidate 146599313409
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 26; b = 17; c = 257; candidate 293198626817
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 27; b = 17; c = 257; candidate 586397253633
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 28; b = 17; c = 257; candidate 1172794507265
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 29; b = 17; c = 257; candidate 2345589014529
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 30; b = 17; c = 257; candidate 4691178029057
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 31; b = 17; c = 257; candidate 9382356058113
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 32; b = 17; c = 257; candidate 18764712116225
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 33; b = 17; c = 257; candidate 37529424232449
      norm_num at heq'
      subst p
      norm_num at hp
    · -- a = 34; b = 17; c = 257; candidate 75058848464897
      norm_num at heq'
      subst p
      norm_num at hp


def eligible : Finset ℕ := {3, 5, 17, 137, 257, 17477, 65537, 557057, 2281701377}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma odd_inverse_support {n : ℕ} (hodd : Odd n) (hphi : Nat.totient n = target) :
    n.factorization.support ⊆ eligible := by
  intro p hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hd := Nat.dvd_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have he : Even n := even_iff_two_dvd.mpr hd
    exact (Nat.not_even_iff_odd.mpr hodd) he
  have hpred := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp, hphi] at hpred
  exact prime_predecessor_dvd_target hp hp2 hpred

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma unique_odd_inverse {n : ℕ} (hodd : Odd n) (hphi : Nat.totient n = target) :
    n = oddWitness := by
  have hn : n ≠ 0 := by intro h; subst n; norm_num at hodd
  have hs := odd_inverse_support hodd hphi
  have h3 := exponent_bound hn hphi (by norm_num [target] : ¬ (3 : ℕ)^1 ∣ target)
  have h5 := exponent_bound hn hphi (by norm_num [target] : ¬ (5 : ℕ)^1 ∣ target)
  have h17 := exponent_bound hn hphi (by norm_num [target] : ¬ (17 : ℕ)^2 ∣ target)
  have h137 := exponent_bound hn hphi (by norm_num [target] : ¬ (137 : ℕ)^1 ∣ target)
  have h257 := exponent_bound hn hphi (by norm_num [target] : ¬ (257 : ℕ)^2 ∣ target)
  have h17477 := exponent_bound hn hphi (by norm_num [target] : ¬ (17477 : ℕ)^1 ∣ target)
  have h65537 := exponent_bound hn hphi (by norm_num [target] : ¬ (65537 : ℕ)^1 ∣ target)
  have h557057 := exponent_bound hn hphi (by norm_num [target] : ¬ (557057 : ℕ)^1 ∣ target)
  have h2281701377 := exponent_bound hn hphi (by norm_num [target] : ¬ (2281701377 : ℕ)^1 ∣ target)
  have ht := (totient_repr hn hs).symm.trans hphi
  simp [eligible] at ht
  have hcert := finite_certificate
    ⟨n.factorization 3, by omega⟩ ⟨n.factorization 5, by omega⟩
    ⟨n.factorization 17, by omega⟩ ⟨n.factorization 137, by omega⟩
    ⟨n.factorization 257, by omega⟩ ⟨n.factorization 17477, by omega⟩
    ⟨n.factorization 65537, by omega⟩ ⟨n.factorization 557057, by omega⟩
    ⟨n.factorization 2281701377, by omega⟩ (by simpa only [mul_assoc, target] using ht)
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := hcert
  simp only [Fin.val_mk] at ha hb hc hd he hf hg hh hi
  have hnprod := prod_repr hn hs
  norm_num [eligible, ha,hb,hc,hd,he,hf,hg,hh,hi] at hnprod
  change n = 151221503489655
  exact hnprod


end Trial015126

open Trial015126

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a015126.main) := by
  intro hall
  have ho := hall oddWitness (by norm_num [oddWitness] : Odd oddWitness)
  have hf : Nat.totient (OMA.S_oeis_a015126.aSeq oddWitness) = Nat.totient oddWitness :=
    Nat.find_spec (⟨oddWitness, rfl⟩ : ∃ k : ℕ, Nat.totient k = Nat.totient oddWitness)
  have hu := unique_odd_inverse ho (hf.trans oddWitness_totient)
  have hle : OMA.S_oeis_a015126.aSeq oddWitness ≤ evenWitness :=
    Nat.find_min' (⟨oddWitness, rfl⟩ : ∃ k : ℕ, Nat.totient k = Nat.totient oddWitness)
      (evenWitness_totient.trans oddWitness_totient.symm)
  rw [hu] at hle
  norm_num [oddWitness, evenWitness] at hle
