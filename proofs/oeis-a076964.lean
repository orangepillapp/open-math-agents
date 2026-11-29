import OMAStatements.S_oeis_a076964
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of OEIS A076964

Let `L(m) = sInf {k : ℕ | 0 < k ∧ k.divisors.card = m}` (OEIS A005179).
We prove that `a(2) = 9` and for every `n ≥ 2`, `a(n + 1) = L(a(n))`.

The key phenomenon is that along this trajectory, `L(a(n))` NEVER merges prime
factors of `a(n)`: writing `a(n) = ∏_{j < r_n} p_j^{e_j}` with all `e_j ≥ 1`
(for `n ≥ 3`), the unmerged candidate `K_0(a(n)) = ∏_{i < t_n} p_i^{q_i - 1}`
(where `q_0 ≥ q_1 ≥ ... ≥ q_{t_n - 1}` are the prime factors of `a(n)` with
multiplicity) is ALWAYS the unique minimizer `L(a(n))`.

1. **Zero-merge criterion**: In an optimal `k_min = ∏_{i < s} p_i^{d_i - 1}`
   with antitone `d_0 ≥ ... ≥ d_{s-1} ≥ 2`, if `i_0` is the first index where
   `d_{i_0}` is composite, then `d_{i_0} ≥ q_{i_0}` and `s + 1 ≤ t`. Splitting
   `d_{i_0} = u * v` (with `v = d_{i_0}.minFac ≤ u`, `u^2 ≥ q_{i_0}`) strictly
   decreases `k_min` whenever `p(t - 1) < p(i_0)^u` (and for `i_0 = 0`, an
   explicit swap with `d_1 ≥ q_0` handles `n = 4, 5, 6`).
2. **Automatic divisibility**: Whenever two consecutive steps are unmerged
   (`es_{n+1} = nextExps es_n`, `es_{n+2} = nextExps es_{n+1}` with positive
   entries), elementary order-statistic bounds give
   `es_{n+1}[j] ≤ p(r_{n+1} - 1 - j) - 1 ≤ es_{n+2}[j]` for all `j < r_{n+1}`,
   so `a(n) ∣ K_0(a(n)) = L(a(n))`, forcing `a(n + 1) = L(a(n))`.
3. **Pure-`ℕ` induction for `n ≥ 9`**: Using Mathlib's Chebyshev bounds
   (`2^x ≤ (x + 1) * x^{π(x)}` giving `p_k < 2 L (k + 2)` and
   `primorial(x) ≤ 4^x` giving `p_m^{I + 1 - m} ≤ 4^{p_I}`), the three-line
   invariant `r_n ≥ 16384`, `5 * e_0(n) ≤ r_n`, `12 * L(r_n) * r_n ≤ r_{n+1}`
   propagates for all `n ≥ 9` and implies the zero-merge condition at every step.
-/

namespace OMA.A076964Proof

open OMA.S_oeis_a076964

/-! ## Section 0: Small list and multiset helpers -/

lemma list_sum_eq_finset_sum (l : List ℕ) :
    l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, List.sum_cons]
    rw [ih, add_comm]

lemma list_map_fst_zipIdx (l : List ℕ) (off : ℕ) :
    (l.zipIdx off).map Prod.fst = l := by
  induction l generalizing off with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, ih]

lemma list_map_snd_zipIdx (l : List ℕ) (off : ℕ) :
    (l.zipIdx off).map Prod.snd = List.range' off l.length := by
  induction l generalizing off with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, List.range'_succ, ih]

lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).prod = (l.map (fun x => (f x).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma multiset_card_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

lemma multiset_filter_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

lemma multiset_card_filter_le {α : Type*} (m : Multiset α) (P : α → Prop) [DecidablePred P] :
    (m.filter P).card ≤ m.card :=
  Multiset.card_le_card (Multiset.filter_le P m)

/-! ## Section 1: Prime indexing and pure-`ℕ` Chebyshev bounds -/

noncomputable abbrev p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma p_prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

lemma p_pos (i : ℕ) : 0 < p i := (p_prime i).pos

lemma p_two_le (i : ℕ) : 2 ≤ p i := (p_prime i).two_le

lemma p_strictMono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma p_mono : Monotone p := p_strictMono.monotone

lemma p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

lemma p_one : p 1 = 3 := Nat.nth_prime_one_eq_three

lemma p_two : p 2 = 5 := Nat.nth_prime_two_eq_five

lemma p_odd {i : ℕ} (hi : 1 ≤ i) : p i % 2 = 1 := by
  have hlt : 2 < p i := by
    rw [← p_zero]; exact p_strictMono (by omega)
  rcases (p_prime i).eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

lemma two_mul_add_one_le_p {i : ℕ} (hi : 1 ≤ i) : 2 * i + 1 ≤ p i := by
  induction i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [p_one]
    | succ m =>
      have hk := ih (by omega)
      have hlt : p (m + 1) < p (m + 2) := p_strictMono (by omega)
      have hodd1 : p (m + 1) % 2 = 1 := p_odd (by omega)
      have hodd2 : p (m + 2) % 2 = 1 := p_odd (by omega)
      change 2 * (m + 2) + 1 ≤ p (m + 2)
      omega

lemma two_mul_le_p_sub_one (i : ℕ) : 2 * i ≤ p i - 1 := by
  cases i with
  | zero => simp
  | succ k =>
    have := two_mul_add_one_le_p (i := k + 1) (by omega)
    omega

lemma p_mod_six {i : ℕ} (hi : 2 ≤ i) : p i % 6 = 1 ∨ p i % 6 = 5 := by
  have h5 : 5 ≤ p i := by
    rw [← p_two]; exact p_mono hi
  have hp := p_prime i
  have h2 : ¬ 2 ∣ p i := by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p i := by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  omega

lemma p_add_two_ge {i : ℕ} (hi : 2 ≤ i) : p i + 6 ≤ p (i + 2) := by
  have h1 := p_mod_six hi
  have h2 := p_mod_six (i := i + 1) (by omega)
  have h3 := p_mod_six (i := i + 2) (by omega)
  have hl1 : p i < p (i + 1) := p_strictMono (by omega)
  have hl2 : p (i + 1) < p (i + 2) := p_strictMono (by omega)
  omega

lemma card_primesLE_p (k : ℕ) : (p k).primesLE.card = k + 1 := by
  rw [Nat.primesLE_eq_filter_range, ← Nat.count_eq_card_filter_range, Nat.count_succ,
      if_pos (p_prime k), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k]

lemma two_pow_gt_two_mul_add_one {u : ℕ} (hu : 3 ≤ u) : 2 * u + 1 < 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

/-- Pure-`ℕ` Chebyshev upper bound: if `3 ≤ L` and `k + 2 ≤ 2 ^ L`, then `p k < 2 * L * (k + 2)`. -/
lemma p_upper_bound (k L : ℕ) (hL : 3 ≤ L) (hk : k + 2 ≤ 2 ^ L) :
    p k < 2 * L * (k + 2) := by
  by_contra hge
  push Not at hge
  set y := p k
  have hy_pos : 0 < y := p_pos k
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hlcm_le : y.lcmUpto ≤ y ^ (k + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc ∏ q ∈ y.primesLE, q ^ Nat.log q y
        ≤ ∏ _q ∈ y.primesLE, y := by
          apply Finset.prod_le_prod'
          intro q _
          exact Nat.pow_log_le_self q hy_ne
      _ = y ^ y.primesLE.card := by rw [Finset.prod_const]
      _ = y ^ (k + 1) := by rw [card_primesLE_p]
  have hcheb : 2 ^ y ≤ (y + 1) ^ (k + 2) := by
    calc 2 ^ y ≤ (y + 1) * y.lcmUpto := Chebyshev.two_pow_le_mul_lcmUpto y
      _ ≤ (y + 1) * y ^ (k + 1) := Nat.mul_le_mul_left _ hlcm_le
      _ ≤ (y + 1) * (y + 1) ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ y) _)
      _ = (y + 1) ^ (k + 2) := by ring
  set m := y / (k + 2)
  have hm_ge : 2 * L ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hge)
  have hmy : m * (k + 2) ≤ y := Nat.div_mul_le_self y (k + 2)
  have hy_lt : y < (m + 1) * (k + 2) := by
    have hlt := Nat.lt_div_mul_add (a := y) (b := k + 2) (by omega)
    change y < m * (k + 2) + (k + 2) at hlt
    linarith
  have hy1_le : y + 1 ≤ (m + 1) * (k + 2) := hy_lt
  set u := m - L
  have hu3 : 3 ≤ u := by omega
  have hm_le : m + 1 ≤ 2 * u + 1 := by omega
  have h2u : m + 1 < 2 ^ u := lt_of_le_of_lt hm_le (two_pow_gt_two_mul_add_one hu3)
  have h2m : y + 1 < 2 ^ m := by
    have hsplit : m = u + L := by omega
    calc y + 1 ≤ (m + 1) * (k + 2) := hy1_le
      _ < 2 ^ u * (k + 2) := Nat.mul_lt_mul_of_pos_right h2u (by omega)
      _ ≤ 2 ^ u * 2 ^ L := Nat.mul_le_mul_left _ hk
      _ = 2 ^ m := by rw [← pow_add, ← hsplit]
  have hcontra : (y + 1) ^ (k + 2) < 2 ^ y := by
    calc (y + 1) ^ (k + 2)
        < (2 ^ m) ^ (k + 2) := Nat.pow_lt_pow_left h2m (by omega)
      _ = 2 ^ (m * (k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hmy
  omega

/-- Pure-`ℕ` primorial lower bound: `p m ^ (I + 1 - m) ≤ 4 ^ (p I)`. -/
lemma p_lower_primorial (m I : ℕ) (_hmI : m ≤ I) : p m ^ (I + 1 - m) ≤ 4 ^ (p I) := by
  have hsub : (Finset.Icc m I).image p ⊆ (Finset.range (p I + 1)).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (p_mono hj.2), p_prime j⟩
  have hprod_le : ∏ j ∈ Finset.Icc m I, p j ≤ primorial (p I) := by
    have hinj : Set.InjOn p (Finset.Icc m I : Set ℕ) :=
      fun a _ b _ h => p_strictMono.injective h
    have himg : ∏ j ∈ Finset.Icc m I, p j = ∏ q ∈ (Finset.Icc m I).image p, q :=
      (Finset.prod_image (f := id) hinj).symm
    rw [himg, primorial]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun q hq _ => by
      rw [Finset.mem_filter] at hq; exact hq.2.one_le)
  have hpow_le : p m ^ (I + 1 - m) ≤ ∏ j ∈ Finset.Icc m I, p j := by
    calc p m ^ (I + 1 - m)
        = p m ^ (Finset.Icc m I).card := by rw [Nat.card_Icc]
      _ = ∏ _j ∈ Finset.Icc m I, p m := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ Finset.Icc m I, p j := by
          apply Finset.prod_le_prod'
          intro j hj
          exact p_mono (Finset.mem_Icc.mp hj).1
  exact le_trans (le_trans hpow_le hprod_le) (primorial_le_four_pow (p I))

/-! ## Section 2: Computable prime verification for `p 0..55`, `p 149 = 863`, `p 593 = 4349` -/

def smallPrimes19 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => if n % q == 0 then n == q else checkDivs n qs

def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false else checkDivs n smallPrimes19

lemma checkDivs_iff (n : ℕ) (qs : List ℕ) (hp : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup) :
    checkDivs n qs = true ↔ (n ∈ qs ∨ ∀ q ∈ qs, ¬ q ∣ n) := by
  induction qs with
  | nil => simp [checkDivs]
  | cons q qs ih =>
    have hqp : q.Prime := hp q List.mem_cons_self
    have hq_not_mem : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hqs_p : ∀ r ∈ qs, r.Prime := fun r hr => hp r (List.mem_cons_of_mem q hr)
    have hqs_nd : qs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [checkDivs]
    by_cases hmod : n % q = 0
    · have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      simp only [beq_iff_eq, hmod, ↓reduceIte]
      constructor
      · intro h; left; subst h; exact List.mem_cons_self
      · rintro (hmem | hnone)
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · rfl
          · have hnp : n.Prime := hqs_p n hmem'
            exact ((Nat.prime_dvd_prime_iff_eq hqp hnp).mp hdvd).symm
        · exact absurd hdvd (hnone q List.mem_cons_self)
    · have hndvd : ¬ q ∣ n := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      have hne : n ≠ q := fun h => hndvd (h ▸ dvd_refl q)
      have hbf : (n % q == 0) = false := beq_false_of_ne hmod
      rw [hbf, if_neg Bool.false_ne_true, ih hqs_p hqs_nd]
      constructor
      · rintro (hmem | hnone)
        · left; exact List.mem_cons_of_mem q hmem
        · right
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hndvd
          · exact hnone r hr'
      · rintro (hmem | hnone)
        · left
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd rfl hne
          · exact hmem'
        · right; intro r hr; exact hnone r (List.mem_cons_of_mem q hr)

lemma smallPrimes19_prime : ∀ q ∈ smallPrimes19, q.Prime := by decide

lemma smallPrimes19_nodup : smallPrimes19.Nodup := by decide

lemma prime_lt_71_mem : ∀ q < 71, q.Prime → q ∈ smallPrimes19 := by decide

lemma isPrimeSmall_iff {n : ℕ} (hn : n < 5041) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  constructor
  · intro h
    by_cases h2 : n < 2
    · simp [h2] at h
    · simp only [h2, ↓reduceIte] at h
      rcases (checkDivs_iff n smallPrimes19 smallPrimes19_prime smallPrimes19_nodup).mp h with
        hmem | hnone
      · exact smallPrimes19_prime n hmem
      · by_contra hnp
        have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hmf_lt : n.minFac < 71 := by nlinarith
        exact hnone n.minFac (prime_lt_71_mem n.minFac hmf_lt hmf_prime) (Nat.minFac_dvd n)
  · intro hp
    have h2 : ¬ n < 2 := by have := hp.two_le; omega
    simp only [h2, ↓reduceIte]
    rw [checkDivs_iff n smallPrimes19 smallPrimes19_prime smallPrimes19_nodup]
    by_cases hmem : n ∈ smallPrimes19
    · left; exact hmem
    · right
      intro q hq hdvd
      have hqp : q.Prime := smallPrimes19_prime q hq
      have heq : q = n := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd
      exact hmem (heq ▸ hq)

def countPow2 (lo : ℕ) : ℕ → ℕ
  | 0 => if isPrimeSmall lo then 1 else 0
  | k + 1 => countPow2 lo k + countPow2 (lo + 2 ^ k) k

def countBits (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => countPow2 lo k + countBits (lo + 2 ^ k) ks

def bitsSum : List ℕ → ℕ
  | [] => 0
  | k :: ks => 2 ^ k + bitsSum ks

lemma countPow2_eq_sub (lo k : ℕ) (h : lo + 2 ^ k ≤ 5041) :
    countPow2 lo k + Nat.count Nat.Prime lo = Nat.count Nat.Prime (lo + 2 ^ k) := by
  induction k generalizing lo with
  | zero =>
    simp only [countPow2, pow_zero, Nat.count_succ]
    have hlt : lo < 5041 := by omega
    by_cases hp : lo.Prime
    · have ht : isPrimeSmall lo = true := (isPrimeSmall_iff hlt).mpr hp
      simp [ht, hp]; omega
    · have hf : isPrimeSmall lo = false := by
        cases h0 : isPrimeSmall lo
        · rfl
        · exact absurd ((isPrimeSmall_iff hlt).mp h0) hp
      simp [hf, hp]
  | succ k ih =>
    simp only [countPow2]
    have h1 : lo + 2 ^ k ≤ 5041 := by rw [pow_succ] at h; omega
    have h2 : lo + 2 ^ k + 2 ^ k ≤ 5041 := by rw [pow_succ] at h; omega
    have ih1 := ih lo h1
    have ih2 := ih (lo + 2 ^ k) h2
    have hpow : lo + 2 ^ (k + 1) = lo + 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    rw [hpow]
    omega

lemma countBits_eq_sub (lo : ℕ) (ks : List ℕ) (h : lo + bitsSum ks ≤ 5041) :
    countBits lo ks + Nat.count Nat.Prime lo = Nat.count Nat.Prime (lo + bitsSum ks) := by
  induction ks generalizing lo with
  | nil => simp [countBits, bitsSum]
  | cons k ks ih =>
    simp only [countBits, bitsSum] at h ⊢
    have h1 := countPow2_eq_sub lo k (by omega)
    have h2 := ih (lo + 2 ^ k) (by omega)
    rw [show lo + (2 ^ k + bitsSum ks) = lo + 2 ^ k + bitsSum ks by omega]
    omega

lemma count_863 : countBits 0 [9, 8, 6, 4, 3, 2, 1, 0] = 149 := by decide
lemma count_4349 : countBits 0 [12, 7, 6, 5, 4, 3, 2, 0] = 593 := by decide
lemma prime_863_bool : isPrimeSmall 863 = true := by decide
lemma prime_4349_bool : isPrimeSmall 4349 = true := by decide

lemma p_149 : p 149 = 863 := by
  have hc := countBits_eq_sub 0 [9, 8, 6, 4, 3, 2, 1, 0] (by decide)
  rw [count_863, show bitsSum [9, 8, 6, 4, 3, 2, 1, 0] = 863 by decide, zero_add] at hc
  simp only [Nat.count_zero, add_zero] at hc
  have hp : (863 : ℕ).Prime := (isPrimeSmall_iff (by decide)).mp prime_863_bool
  rw [hc]
  exact Nat.nth_count hp

lemma p_593 : p 593 = 4349 := by
  have hc := countBits_eq_sub 0 [12, 7, 6, 5, 4, 3, 2, 0] (by decide)
  rw [count_4349, show bitsSum [12, 7, 6, 5, 4, 3, 2, 0] = 4349 by decide, zero_add] at hc
  simp only [Nat.count_zero, add_zero] at hc
  have hp : (4349 : ℕ).Prime := (isPrimeSmall_iff (by decide)).mp prime_4349_bool
  rw [hc]
  exact Nat.nth_count hp

def primes56 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263]

lemma filter_264_eq_primes56 : (List.range 264).filter isPrimeSmall = primes56 := by decide

lemma primes56_len : primes56.length = 56 := by decide

lemma p_eq_primes56 : ∀ i < 56, p i = primes56.getD i 0 := by
  have hcnt : ∀ n ≤ 264, ((List.range n).filter isPrimeSmall).length = Nat.count Nat.Prime n := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
          Nat.count_succ]
      have hlt : m < 5041 := by omega
      by_cases hp : m.Prime
      · have ht : isPrimeSmall m = true := (isPrimeSmall_iff hlt).mpr hp
        simp [ht, hp]
      · have hf : isPrimeSmall m = false := by
          cases h0 : isPrimeSmall m
          · rfl
          · exact absurd ((isPrimeSmall_iff hlt).mp h0) hp
        simp [hf, hp]
  have hprefix : ∀ (N : ℕ) (i : ℕ), i < ((List.range N).filter isPrimeSmall).length →
      ((List.range (((List.range N).filter isPrimeSmall).getD i 0)).filter isPrimeSmall).length = i := by
    intro N
    induction N with
    | zero => intro i hi; simp at hi
    | succ m ih =>
      intro i hi
      rw [List.range_succ, List.filter_append] at hi ⊢
      by_cases hm : isPrimeSmall m = true
      · simp only [List.filter_cons, hm, ↓reduceIte, List.filter_nil] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < ((List.range m).filter isPrimeSmall).length
        · have hget : (((List.range m).filter isPrimeSmall) ++ [m]).getD i 0 =
              ((List.range m).filter isPrimeSmall).getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hilt]
          rw [hget]
          exact ih i hilt
        · have hieq : i = ((List.range m).filter isPrimeSmall).length := by omega
          have hget : (((List.range m).filter isPrimeSmall) ++ [m]).getD i 0 = m := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hieq,
                Nat.sub_self]
            simp
          rw [hget, hieq]
      · have hmf : isPrimeSmall m = false := Bool.eq_false_iff.mpr hm
        simp only [List.filter_cons, hmf, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.append_nil] at hi ⊢
        exact ih i hi
  intro i hi
  have hi' : i < ((List.range 264).filter isPrimeSmall).length := by
    rw [filter_264_eq_primes56, primes56_len]; exact hi
  set v := ((List.range 264).filter isPrimeSmall).getD i 0
  have hv_mem : v ∈ (List.range 264).filter isPrimeSmall := by
    dsimp only [v]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact List.getElem_mem hi'
  rw [List.mem_filter, List.mem_range] at hv_mem
  have hv_lt : v < 264 := hv_mem.1
  have hv_prime : v.Prime := (isPrimeSmall_iff (by omega)).mp hv_mem.2
  have hv_cnt : Nat.count Nat.Prime v = i := by
    rw [← hcnt v (by omega)]
    exact hprefix 264 i hi'
  have hpv : p i = v := by
    rw [← hv_cnt]; exact Nat.nth_count hv_prime
  rw [hpv]
  dsimp only [v]
  rw [filter_264_eq_primes56]

lemma p_9 : p 9 = 29 := by rw [p_eq_primes56 9 (by decide)]; decide
lemma p_10 : p 10 = 31 := by rw [p_eq_primes56 10 (by decide)]; decide

lemma three_mul_le_p {i : ℕ} (hi : 9 ≤ i) : 3 * i ≤ p i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 9 := ⟨i - 9, by omega⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [p_9]
    | 1 => simp [p_10]
    | m + 2 =>
      have hprev := ih m (by omega)
      have hstep := p_add_two_ge (i := m + 9) (by omega)
      have heq : m + 2 + 9 = (m + 9) + 2 := by omega
      rw [heq]
      omega

/-! ## Section 3: Prime-power products, `nextExps`, and automatic divisibility -/

noncomputable def prodPrimes (es : List ℕ) : ℕ :=
  ∏ i ∈ Finset.range es.length, p i ^ es.getD i 0

lemma prodPrimes_pos (es : List ℕ) : 0 < prodPrimes es :=
  Finset.prod_pos (fun i _ => pow_pos (p_pos i) _)

lemma prodPrimes_ne_zero (es : List ℕ) : prodPrimes es ≠ 0 := (prodPrimes_pos es).ne'

lemma factorization_prodPrimes (es : List ℕ) (q : ℕ) :
    (prodPrimes es).factorization q =
      if h : ∃ i < es.length, p i = q then es.getD h.choose 0 else 0 := by
  unfold prodPrimes
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (p_pos i).ne')]
  simp only [Finsupp.finsetSum_apply, Nat.Prime.factorization_pow (p_prime _),
    Finsupp.single_apply]
  split_ifs with h
  · have hcopy := h
    obtain ⟨i₀, hi₀, rfl⟩ := hcopy
    have hch : h.choose = i₀ := p_strictMono.injective h.choose_spec.2
    rw [hch]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hjne
      have : p j ≠ p i₀ := fun heq => hjne (p_strictMono.injective heq)
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi₀) hnot
  · apply Finset.sum_eq_zero
    intro j hj
    have hne : p j ≠ q := fun heq => h ⟨j, Finset.mem_range.mp hj, heq⟩
    simp [hne]

lemma primeFactors_prodPrimes_subset (es : List ℕ) :
    (prodPrimes es).primeFactors ⊆ (Finset.range es.length).image p := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  have h1 : 1 ≤ (prodPrimes es).factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hq.1 hq.2.2).mp hq.2.1
  have hnz : (prodPrimes es).factorization q ≠ 0 := by omega
  rw [factorization_prodPrimes] at hnz
  split_ifs at hnz with h
  · obtain ⟨i, hi, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  · exact absurd rfl hnz

lemma divisors_card_prodPrimes (es : List ℕ) :
    (prodPrimes es).divisors.card = ∏ i ∈ Finset.range es.length, (es.getD i 0 + 1) := by
  rw [Nat.card_divisors (prodPrimes_ne_zero es)]
  have hsub := primeFactors_prodPrimes_subset es
  have h1 : ∏ q ∈ (prodPrimes es).primeFactors, ((prodPrimes es).factorization q + 1) =
      ∏ q ∈ (Finset.range es.length).image p, ((prodPrimes es).factorization q + 1) := by
    apply Finset.prod_subset hsub
    intro q _ hqnot
    have hzero : (prodPrimes es).factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [hzero]
  rw [h1, Finset.prod_image (fun a _ b _ h => p_strictMono.injective h)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [factorization_prodPrimes]
  have hex : ∃ j < es.length, p j = p i := ⟨i, Finset.mem_range.mp hi, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose = i := p_strictMono.injective hex.choose_spec.2
  rw [hch]

lemma prodPrimes_dvd_prodPrimes {es₁ es₂ : List ℕ}
    (hlen : es₁.length ≤ es₂.length)
    (hle : ∀ i < es₁.length, es₁.getD i 0 ≤ es₂.getD i 0) :
    prodPrimes es₁ ∣ prodPrimes es₂ := by
  unfold prodPrimes
  have hsub : Finset.range es₁.length ⊆ Finset.range es₂.length := Finset.range_mono hlen
  have h1 : (∏ i ∈ Finset.range es₁.length, p i ^ es₁.getD i 0) ∣
      (∏ i ∈ Finset.range es₁.length, p i ^ es₂.getD i 0) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i hi =>
      Nat.pow_dvd_pow (p i) (hle i (Finset.mem_range.mp hi)))
  exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

/-- Unmerged next exponent vector: `p_j - 1` repeated `es[j]` times, from largest `j` to `0`. -/
noncomputable def nextExps (es : List ℕ) : List ℕ :=
  (es.zipIdx.reverse).flatMap (fun x => List.replicate x.1 (p x.2 - 1))

lemma nextExps_length (es : List ℕ) : (nextExps es).length = es.sum := by
  unfold nextExps
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
  have hmap : (es.zipIdx.map (fun x => (List.replicate x.1 (p x.2 - 1)).length)) = es := by
    simp only [List.length_replicate]
    exact list_map_fst_zipIdx es 0
  rw [hmap]

lemma nextExps_sum (es : List ℕ) :
    (nextExps es).sum = ∑ j ∈ Finset.range es.length, es.getD j 0 * (p j - 1) := by
  unfold nextExps
  rw [list_sum_flatMap, List.map_reverse, List.sum_reverse]
  have hsum : ∀ (l : List ℕ) (off : ℕ),
      ((l.zipIdx off).map (fun x => (List.replicate x.1 (p x.2 - 1)).sum)).sum =
        ∑ j ∈ Finset.range l.length, l.getD j 0 * (p (off + j) - 1) := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a l ih =>
      intro off
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons,
        List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        Nat.add_zero]
      rw [List.sum_replicate, smul_eq_mul, ih (off + 1), add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show off + 1 + j = off + (j + 1) by omega]
  simpa using hsum es 0

lemma nextExps_prod_add_one (es : List ℕ) :
    ∏ i ∈ Finset.range (nextExps es).length, ((nextExps es).getD i 0 + 1) = prodPrimes es := by
  have hlist_prod : ∀ l : List ℕ,
      ∏ i ∈ Finset.range l.length, (l.getD i 0 + 1) = (l.map (· + 1)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, Finset.prod_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.prod_cons]
      rw [ih, mul_comm]
  rw [hlist_prod, nextExps, List.map_flatMap, list_prod_flatMap, List.map_reverse,
      List.prod_reverse]
  have haux : ∀ (l : List ℕ) (off : ℕ),
      ((l.zipIdx off).map (fun x => ((List.replicate x.1 (p x.2 - 1)).map (· + 1)).prod)).prod =
        ∏ j ∈ Finset.range l.length, p (off + j) ^ l.getD j 0 := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a l ih =>
      intro off
      simp only [List.zipIdx_cons, List.map_cons, List.prod_cons,
        List.length_cons, Finset.prod_range_succ', List.getD_cons_zero,
        List.getD_cons_succ, Nat.add_zero]
      rw [List.map_replicate, List.prod_replicate, Nat.sub_add_cancel (p_prime off).pos,
          ih (off + 1), mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show off + 1 + j = off + (j + 1) by omega]
  simpa [prodPrimes] using haux es 0

lemma divisors_card_nextExps (es : List ℕ) :
    (prodPrimes (nextExps es)).divisors.card = prodPrimes es := by
  rw [divisors_card_prodPrimes, nextExps_prod_add_one]

lemma nextExps_mem_ge_one {es : List ℕ} {x : ℕ} (hx : x ∈ nextExps es) : 1 ≤ x := by
  unfold nextExps at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨⟨e, j⟩, _, hx'⟩
  rw [List.mem_replicate] at hx'
  dsimp only at hx'
  rw [hx'.2]
  have := p_two_le j
  omega

lemma nextExps_all_pos (es : List ℕ) : ∀ i < (nextExps es).length, 0 < (nextExps es).getD i 0 := by
  intro i hi
  have hmem : (nextExps es).getD i 0 ∈ nextExps es := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have := nextExps_mem_ge_one hmem
  omega

lemma nextExps_pairwise_ge (es : List ℕ) : (nextExps es).Pairwise (· ≥ ·) := by
  have haux : ∀ (l : List ℕ) (off : ℕ),
      ((l.zipIdx off).reverse.flatMap (fun x => List.replicate x.1 (p x.2 - 1))).Pairwise (· ≥ ·) := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a l ih =>
      intro off
      simp only [List.zipIdx_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [List.pairwise_append]
      refine ⟨ih (off + 1), ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (le_refl _))
      · intro x hx y hy
        rw [List.mem_flatMap] at hx
        rcases hx with ⟨⟨e, j⟩, hmem, hx'⟩
        rw [List.mem_reverse] at hmem
        have hj : off + 1 ≤ j := (List.mem_zipIdx hmem).1
        rw [List.mem_replicate] at hx' hy
        rw [hx'.2, hy.2]
        exact Nat.sub_le_sub_right (p_mono (by omega)) 1
  exact haux es 0

lemma nextExps_antitone (es : List ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < (nextExps es).length) :
    (nextExps es).getD j 0 ≤ (nextExps es).getD i 0 := by
  have hi : i < (nextExps es).length := lt_of_le_of_lt hij hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp (nextExps_pairwise_ge es) i j hi hj hlt

lemma nextExps_head_eq {es : List ℕ} (hne : es ≠ [])
    (hlast : 0 < es.getD (es.length - 1) 0) :
    (nextExps es).getD 0 0 = p (es.length - 1) - 1 := by
  have hlen_pos : 0 < es.length := List.length_pos_iff.mpr hne
  have hrev_ne : es.zipIdx.reverse ≠ [] := by simp [hne]
  have hhead : es.zipIdx.reverse.head hrev_ne = (es.getD (es.length - 1) 0, es.length - 1) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    simp only [List.length_zipIdx, List.getElem_zipIdx, zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hrev_ne
  have hhd : hd = (es.getD (es.length - 1) 0, es.length - 1) := by
    have h1 : es.zipIdx.reverse.head hrev_ne = hd := by simp [hcons]
    rw [← h1, hhead]
  unfold nextExps
  rw [hcons, hhd, List.flatMap_cons]
  obtain ⟨e', he'⟩ : ∃ e', es.getD (es.length - 1) 0 = e' + 1 := ⟨es.getD (es.length - 1) 0 - 1, by omega⟩
  rw [he', List.replicate_succ, List.cons_append]
  simp

lemma nextExps_getD_bounds_aux (es : List ℕ) (hpos : ∀ j < es.length, 0 < es.getD j 0) :
    (∀ i < es.length, p (es.length - 1 - i) - 1 ≤ (nextExps es).getD i 0) ∧
    (∀ j < (nextExps es).length, (nextExps es).getD j 0 ≤ p ((nextExps es).length - 1 - j) - 1) := by
  have hcount_ge : ∀ k < es.length,
      ∑ m ∈ Finset.Ico k es.length, es.getD m 0 =
        ((nextExps es).filter (fun x => decide (p k - 1 ≤ x))).length := by
    intro k hk
    unfold nextExps
    rw [List.filter_flatMap, List.length_flatMap, List.map_reverse, List.sum_reverse]
    have haux : ∀ (l : List ℕ) (off : ℕ),
        ((l.zipIdx off).map (fun x =>
          ((List.replicate x.1 (p x.2 - 1)).filter (fun y => decide (p k - 1 ≤ y))).length)).sum =
          ∑ m ∈ Finset.range l.length, if k ≤ off + m then l.getD m 0 else 0 := by
      intro l
      induction l with
      | nil => intro off; simp
      | cons a l ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
          Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        rw [ih (off + 1), add_comm]
        have hrep : ((List.replicate a (p off - 1)).filter (fun y => decide (p k - 1 ≤ y))).length =
            if k ≤ off then a else 0 := by
          have hiff : p k - 1 ≤ p off - 1 ↔ k ≤ off := by
            constructor
            · intro h
              have hle : p k ≤ p off := by
                have := p_pos k; have := p_pos off; omega
              exact p_strictMono.le_iff_le.mp hle
            · intro h; exact Nat.sub_le_sub_right (p_mono h) 1
          by_cases hko : k ≤ off
          · have hdec : decide (p k - 1 ≤ p off - 1) = true := decide_eq_true (hiff.mpr hko)
            rw [if_pos hko, List.filter_replicate, hdec, if_pos rfl, List.length_replicate]
          · have hdec : decide (p k - 1 ≤ p off - 1) = false :=
              decide_eq_false (fun h => hko (hiff.mp h))
            rw [if_neg hko, List.filter_replicate, hdec, if_neg Bool.false_ne_true, List.length_nil]
        rw [hrep]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [show off + 1 + m = off + (m + 1) by omega]
    rw [haux es 0]
    simp only [zero_add, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hcount_le : ∀ k : ℕ,
      ∑ m ∈ Finset.range (min (k + 1) es.length), es.getD m 0 =
        ((nextExps es).filter (fun x => decide (x ≤ p k - 1))).length := by
    intro k
    unfold nextExps
    rw [List.filter_flatMap, List.length_flatMap, List.map_reverse, List.sum_reverse]
    have haux : ∀ (l : List ℕ) (off : ℕ),
        ((l.zipIdx off).map (fun x =>
          ((List.replicate x.1 (p x.2 - 1)).filter (fun y => decide (y ≤ p k - 1))).length)).sum =
          ∑ m ∈ Finset.range l.length, if off + m ≤ k then l.getD m 0 else 0 := by
      intro l
      induction l with
      | nil => intro off; simp
      | cons a l ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
          Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        rw [ih (off + 1), add_comm]
        have hrep : ((List.replicate a (p off - 1)).filter (fun y => decide (y ≤ p k - 1))).length =
            if off ≤ k then a else 0 := by
          have hiff : p off - 1 ≤ p k - 1 ↔ off ≤ k := by
            constructor
            · intro h
              have hle : p off ≤ p k := by
                have := p_pos k; have := p_pos off; omega
              exact p_strictMono.le_iff_le.mp hle
            · intro h; exact Nat.sub_le_sub_right (p_mono h) 1
          by_cases hok : off ≤ k
          · have hdec : decide (p off - 1 ≤ p k - 1) = true := decide_eq_true (hiff.mpr hok)
            rw [if_pos hok, List.filter_replicate, hdec, if_pos rfl, List.length_replicate]
          · have hdec : decide (p off - 1 ≤ p k - 1) = false :=
              decide_eq_false (fun h => hok (hiff.mp h))
            rw [if_neg hok, List.filter_replicate, hdec, if_neg Bool.false_ne_true, List.length_nil]
        rw [hrep]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [show off + 1 + m = off + (m + 1) by omega]
    rw [haux es 0]
    simp only [zero_add, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  constructor
  · intro i hi
    set k := es.length - 1 - i
    have hk : k < es.length := by omega
    have hge_cnt : i + 1 ≤ ((nextExps es).filter (fun x => decide (p k - 1 ≤ x))).length := by
      rw [← hcount_ge k hk]
      calc i + 1 = (Finset.Ico k es.length).card := by rw [Nat.card_Ico]; omega
        _ = ∑ _m ∈ Finset.Ico k es.length, 1 := by simp
        _ ≤ ∑ m ∈ Finset.Ico k es.length, es.getD m 0 := by
            apply Finset.sum_le_sum
            intro m hm
            exact hpos m (Finset.mem_Ico.mp hm).2
    have hlen_ge : i < (nextExps es).length := by
      have := List.length_filter_le (fun x => decide (p k - 1 ≤ x)) (nextExps es)
      omega
    by_contra hlt
    push Not at hlt
    have hle_i : ((nextExps es).filter (fun x => decide (p k - 1 ≤ x))).length ≤ i := by
      have hsub : ((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).length ≤ i := by
        have hfilt : ∀ x ∈ (nextExps es).zipIdx, decide (p k - 1 ≤ x.1) = true → x.2 < i := by
          intro ⟨v, idx⟩ hmem hdec
          have hidx_lt : idx < (nextExps es).length := by
            have := (List.mem_zipIdx hmem).2; omega
          have hv : v = (nextExps es).getD idx 0 := by
            have hget := List.mem_zipIdx_iff_getElem?.mp hmem
            dsimp only at hget
            rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
          by_contra hge_idx
          push Not at hge_idx
          dsimp only at hge_idx
          have hanti := nextExps_antitone es hge_idx hidx_lt
          have hge_v : p k - 1 ≤ v := of_decide_eq_true hdec
          rw [hv] at hge_v
          omega
        have hmap_sub : (((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).map Prod.snd) ⊆
            List.range i := by
          intro idx hidx
          rw [List.mem_map] at hidx
          rcases hidx with ⟨x, hx, rfl⟩
          rw [List.mem_filter] at hx
          exact List.mem_range.mpr (hfilt x hx.1 hx.2)
        have hnodup : (((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).map Prod.snd).Nodup := by
          have hnd : ((nextExps es).zipIdx.map Prod.snd).Nodup := by
            rw [list_map_snd_zipIdx]; exact List.nodup_range'
          exact hnd.sublist (List.Sublist.map _ (List.filter_sublist))
        calc ((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).length
            = (((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).map Prod.snd).length := by
                rw [List.length_map]
          _ ≤ (List.range i).length := List.Nodup.length_le_of_subset hnodup hmap_sub
          _ = i := List.length_range
      have heq : ((nextExps es).filter (fun x => decide (p k - 1 ≤ x))).length =
          ((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).length := by
        have h1 : (nextExps es).filter (fun x => decide (p k - 1 ≤ x)) =
            ((nextExps es).zipIdx.filter (fun x => decide (p k - 1 ≤ x.1))).map Prod.fst := by
          conv_lhs => rw [← list_map_fst_zipIdx (nextExps es) 0]
          rw [List.filter_map]; rfl
        rw [h1, List.length_map]
      omega
    omega
  · intro j hj
    set d := (nextExps es).length - 1 - j
    by_cases hd : es.length ≤ d + 1
    · set val := (nextExps es).getD j 0
      have hmem : val ∈ nextExps es := by
        dsimp only [val]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      unfold nextExps at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨⟨e, m⟩, hmem', hrep⟩
      rw [List.mem_reverse] at hmem'
      have hm_lt : m < es.length := by have := (List.mem_zipIdx hmem').2; omega
      rw [List.mem_replicate] at hrep
      rw [hrep.2]
      exact Nat.sub_le_sub_right (p_mono (by omega)) 1
    · push Not at hd
      have hle_cnt : d + 1 ≤ ((nextExps es).filter (fun x => decide (x ≤ p d - 1))).length := by
        rw [← hcount_le d, min_eq_left hd.le]
        calc d + 1 = (Finset.range (d + 1)).card := by rw [Finset.card_range]
          _ = ∑ _m ∈ Finset.range (d + 1), 1 := by simp
          _ ≤ ∑ m ∈ Finset.range (d + 1), es.getD m 0 := by
              apply Finset.sum_le_sum
              intro m hm
              exact hpos m (by have := Finset.mem_range.mp hm; omega)
      by_contra hgt
      push Not at hgt
      have hlt_cnt : ((nextExps es).filter (fun x => decide (x ≤ p d - 1))).length ≤ d := by
        have hfilt : ∀ x ∈ (nextExps es).zipIdx, decide (x.1 ≤ p d - 1) = true → j < x.2 := by
          intro ⟨v, idx⟩ hmem hdec
          have hv : v = (nextExps es).getD idx 0 := by
            have hget := List.mem_zipIdx_iff_getElem?.mp hmem
            dsimp only at hget
            rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
          by_contra hle_idx
          push Not at hle_idx
          dsimp only at hle_idx
          have hanti := nextExps_antitone es hle_idx hj
          have hle_v : v ≤ p d - 1 := of_decide_eq_true hdec
          rw [hv] at hle_v
          omega
        have hmap_sub : (((nextExps es).zipIdx.filter (fun x => decide (x.1 ≤ p d - 1))).map Prod.snd) ⊆
            List.range' (j + 1) d := by
          intro idx hidx
          rw [List.mem_map] at hidx
          rcases hidx with ⟨x, hx, rfl⟩
          rw [List.mem_filter] at hx
          have hgtj := hfilt x hx.1 hx.2
          have hltlen : x.2 < (nextExps es).length := by
            have := (List.mem_zipIdx hx.1).2; omega
          rw [List.mem_range']
          refine ⟨x.2 - (j + 1), by omega, by omega⟩
        have hnodup : (((nextExps es).zipIdx.filter (fun x => decide (x.1 ≤ p d - 1))).map Prod.snd).Nodup := by
          have hnd : ((nextExps es).zipIdx.map Prod.snd).Nodup := by
            rw [list_map_snd_zipIdx]; exact List.nodup_range'
          exact hnd.sublist (List.Sublist.map _ (List.filter_sublist))
        have heq : ((nextExps es).filter (fun x => decide (x ≤ p d - 1))).length =
            ((nextExps es).zipIdx.filter (fun x => decide (x.1 ≤ p d - 1))).length := by
          have h1 : (nextExps es).filter (fun x => decide (x ≤ p d - 1)) =
              ((nextExps es).zipIdx.filter (fun x => decide (x.1 ≤ p d - 1))).map Prod.fst := by
            conv_lhs => rw [← list_map_fst_zipIdx (nextExps es) 0]
            rw [List.filter_map]; rfl
          rw [h1, List.length_map]
        calc ((nextExps es).filter (fun x => decide (x ≤ p d - 1))).length
            = (((nextExps es).zipIdx.filter (fun x => decide (x.1 ≤ p d - 1))).map Prod.snd).length := by
                rw [heq, List.length_map]
          _ ≤ (List.range' (j + 1) d).length := List.Nodup.length_le_of_subset hnodup hmap_sub
          _ = d := List.length_range'
      omega

/-- Automatic divisibility: for any positive list `es`, `prodPrimes (nextExps es)` divides
`prodPrimes (nextExps (nextExps es))`. -/
lemma prodPrimes_nextExps_dvd (es : List ℕ) (hpos : ∀ j < es.length, 0 < es.getD j 0) :
    prodPrimes (nextExps es) ∣ prodPrimes (nextExps (nextExps es)) := by
  have h1 := (nextExps_getD_bounds_aux es hpos).2
  have hpos1 := nextExps_all_pos es
  have h2 := (nextExps_getD_bounds_aux (nextExps es) hpos1).1
  apply prodPrimes_dvd_prodPrimes
  · rw [nextExps_length (nextExps es)]
    calc (nextExps es).length = ∑ _i ∈ Finset.range (nextExps es).length, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (nextExps es).length, (nextExps es).getD i 0 :=
          Finset.sum_le_sum (fun i hi => hpos1 i (Finset.mem_range.mp hi))
      _ = (nextExps es).sum := (list_sum_eq_finset_sum (nextExps es)).symm
  · intro j hj
    exact le_trans (h1 j hj) (h2 j hj)

/-! ## Section 4: Optimal structure of `L(m)` and the Zero-Merge Theorem -/

noncomputable def L (m : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k.divisors.card = m}

lemma L_mem {m : ℕ} (hm : 1 ≤ m) : 0 < L m ∧ (L m).divisors.card = m := by
  have hne : {k : ℕ | 0 < k ∧ k.divisors.card = m}.Nonempty := by
    refine ⟨2 ^ (m - 1), pow_pos (by omega) _, ?_⟩
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    omega
  exact Nat.sInf_mem hne

lemma L_le {m k : ℕ} (hk0 : 0 < k) (hkd : k.divisors.card = m) : L m ≤ k :=
  Nat.sInf_le ⟨hk0, hkd⟩

lemma a_succ_eq_L_of_dvd {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < a n) (hdvd : a n ∣ L (a n)) :
    a (n + 1) = L (a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdef : a (m + 2) = sInf {k : ℕ | 0 < k ∧ a (m + 1) ∣ k ∧ k.divisors.card = a (m + 1)} := rfl
  rw [hdef]
  have hLmem := L_mem hpos
  have hmem : L (a (m + 1)) ∈ {k : ℕ | 0 < k ∧ a (m + 1) ∣ k ∧ k.divisors.card = a (m + 1)} :=
    ⟨hLmem.1, hdvd, hLmem.2⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact le_csInf ⟨_, hmem⟩ (fun k hk => L_le hk.1 hk.2.2)

/-- Swapping exponents of two primes `q₁ < q₂` shows `L(m).factorization` is antitone on primes. -/
lemma L_factorization_antitone {m q₁ q₂ : ℕ} (hm : 1 ≤ m)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂) :
    (L m).factorization q₂ ≤ (L m).factorization q₁ := by
  by_contra hgt
  push Not at hgt
  set k := L m
  have ⟨hk0, hkd⟩ := L_mem hm
  have hkne : k ≠ 0 := hk0.ne'
  set e₁ := k.factorization q₁
  set e₂ := k.factorization q₂
  have hne : q₁ ≠ q₂ := hlt.ne
  have hcop : Nat.Coprime (q₁ ^ e₁) (q₂ ^ e₂) :=
    (hq₁.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hd))).pow e₁ e₂
  have hdvd1 : q₁ ^ e₁ ∣ k := Nat.ordProj_dvd k q₁
  have hdvd2 : q₂ ^ e₂ ∣ k := Nat.ordProj_dvd k q₂
  have hdvd12 : q₁ ^ e₁ * q₂ ^ e₂ ∣ k := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  obtain ⟨r, hr⟩ := hdvd12
  have hr0 : 0 < r := by
    by_contra h0; push Not at h0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, mul_zero] at hr; omega
  have hr_ne : r ≠ 0 := hr0.ne'
  set k' := q₁ ^ e₂ * q₂ ^ e₁ * r
  have hk'0 : 0 < k' := mul_pos (mul_pos (pow_pos hq₁.pos _) (pow_pos hq₂.pos _)) hr0
  have hr_q1 : r.factorization q₁ = 0 := by
    have hfac := congrArg (fun x => x.factorization q₁) hr
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hq₁.ne_zero) (pow_ne_zero _ hq₂.ne_zero)) hr_ne,
        Nat.factorization_mul (pow_ne_zero _ hq₁.ne_zero) (pow_ne_zero _ hq₂.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, hq₁.factorization_pow, hq₂.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hfac
    omega
  have hr_q2 : r.factorization q₂ = 0 := by
    have hfac := congrArg (fun x => x.factorization q₂) hr
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hq₁.ne_zero) (pow_ne_zero _ hq₂.ne_zero)) hr_ne,
        Nat.factorization_mul (pow_ne_zero _ hq₁.ne_zero) (pow_ne_zero _ hq₂.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply, hq₁.factorization_pow, hq₂.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at hfac
    omega
  have hk'_div : k'.divisors.card = m := by
    have hcop_r1 : Nat.Coprime (q₁ ^ e₂ * q₂ ^ e₁) r := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (hq₁.coprime_iff_not_dvd.mpr (fun hd => by
          have := (hq₁.dvd_iff_one_le_factorization hr_ne).mp hd; omega)).pow_left _
      · exact (hq₂.coprime_iff_not_dvd.mpr (fun hd => by
          have := (hq₂.dvd_iff_one_le_factorization hr_ne).mp hd; omega)).pow_left _
    have hcop_r2 : Nat.Coprime (q₁ ^ e₁ * q₂ ^ e₂) r := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (hq₁.coprime_iff_not_dvd.mpr (fun hd => by
          have := (hq₁.dvd_iff_one_le_factorization hr_ne).mp hd; omega)).pow_left _
      · exact (hq₂.coprime_iff_not_dvd.mpr (fun hd => by
          have := (hq₂.dvd_iff_one_le_factorization hr_ne).mp hd; omega)).pow_left _
    have hcop' : Nat.Coprime (q₁ ^ e₂) (q₂ ^ e₁) :=
      (hq₁.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hd))).pow e₂ e₁
    rw [← hkd]
    change k'.divisors.card = k.divisors.card
    rw [hr]
    dsimp only [k']
    rw [hcop_r1.card_divisors_mul, hcop_r2.card_divisors_mul,
        hcop'.card_divisors_mul, hcop.card_divisors_mul]
    simp only [Nat.divisors_prime_pow hq₁, Nat.divisors_prime_pow hq₂,
        Finset.card_map, Finset.card_range]
    ring
  have hk'_lt : k' < k := by
    rw [hr]
    dsimp only [k']
    apply Nat.mul_lt_mul_of_pos_right _ hr0
    have hpow_lt : q₁ ^ (e₂ - e₁) < q₂ ^ (e₂ - e₁) := Nat.pow_lt_pow_left hlt (by omega)
    have he2 : e₂ = e₁ + (e₂ - e₁) := by omega
    have h1 : q₁ ^ e₂ * q₂ ^ e₁ = q₁ ^ e₁ * q₂ ^ e₁ * q₁ ^ (e₂ - e₁) := by
      conv_lhs => rw [he2, pow_add]
      ring
    have h2 : q₁ ^ e₁ * q₂ ^ e₂ = q₁ ^ e₁ * q₂ ^ e₁ * q₂ ^ (e₂ - e₁) := by
      conv_lhs => rw [he2, pow_add]
      ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hpow_lt (mul_pos (pow_pos hq₁.pos _) (pow_pos hq₂.pos _))
  have hle := L_le hk'0 hk'_div
  omega

/-- Every `L(m)` (`m ≥ 1`) is a product over an initial segment of primes with antitone exponents. -/
lemma L_eq_prodPrimes {m : ℕ} (hm : 1 ≤ m) :
    ∃ es : List ℕ,
      (∀ i < es.length, 0 < es.getD i 0) ∧
      (∀ i j, i ≤ j → j < es.length → es.getD j 0 ≤ es.getD i 0) ∧
      (∏ i ∈ Finset.range es.length, (es.getD i 0 + 1) = m) ∧
      L m = prodPrimes es := by
  set k := L m
  have ⟨hk0, hkd⟩ := L_mem hm
  have hkne : k ≠ 0 := hk0.ne'
  set s := k.primeFactors.card
  have hinit : ∀ i j, i < j → p j ∈ k.primeFactors → p i ∈ k.primeFactors := by
    intro i j hij hj
    rw [Nat.mem_primeFactors] at hj ⊢
    have hle : k.factorization (p j) ≤ k.factorization (p i) :=
      L_factorization_antitone hm (p_prime i) (p_prime j) (p_strictMono hij)
    have h1 : 1 ≤ k.factorization (p j) :=
      (Nat.Prime.dvd_iff_one_le_factorization (p_prime j) hkne).mp hj.2.1
    exact ⟨p_prime i, (Nat.Prime.dvd_iff_one_le_factorization (p_prime i) hkne).mpr (by omega), hkne⟩
  have hpf : k.primeFactors = (Finset.range s).image p := by
    have hlt_s : ∀ q ∈ k.primeFactors, Nat.count Nat.Prime q < s := by
      intro q hq
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      set j := Nat.count Nat.Prime q
      have hpj : p j = q := Nat.nth_count hqp
      have hsub : (Finset.range (j + 1)).image p ⊆ k.primeFactors := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · rwa [hpj]
        · exact hinit i j hlt (by rwa [hpj])
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ p_strictMono.injective, Finset.card_range] at hcard
      omega
    have hsub : k.primeFactors ⊆ (Finset.range s).image p := by
      intro q hq
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime q, Finset.mem_range.mpr (hlt_s q hq),
        Nat.nth_count hqp⟩
    have hcard_eq : k.primeFactors.card = ((Finset.range s).image p).card := by
      rw [Finset.card_image_of_injective _ p_strictMono.injective, Finset.card_range]
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  let es : List ℕ := (List.range s).map (fun i => k.factorization (p i))
  have hes_len : es.length = s := by simp [es]
  have hes_get : ∀ i < s, es.getD i 0 = k.factorization (p i) := by
    intro i hi
    simp [es, List.getD_eq_getElem?_getD, hi]
  refine ⟨es, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hes_len] at hi
    rw [hes_get i hi]
    have hmem : p i ∈ k.primeFactors := by
      rw [hpf]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have := (Nat.Prime.dvd_iff_one_le_factorization (p_prime i) hkne).mp (Nat.mem_primeFactors.mp hmem).2.1
    omega
  · intro i j hij hj
    rw [hes_len] at hj
    rw [hes_get i (lt_of_le_of_lt hij hj), hes_get j hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact L_factorization_antitone hm (p_prime i) (p_prime j) (p_strictMono hlt)
  · rw [← hkd, Nat.card_divisors hkne, hpf,
        Finset.prod_image (fun a _ b _ h => p_strictMono.injective h), hes_len]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hes_get i (Finset.mem_range.mp hi)]
  · conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hkne]
    rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_image (fun a _ b _ h => p_strictMono.injective h)]
    unfold prodPrimes
    rw [hes_len]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hes_get i (Finset.mem_range.mp hi)]

lemma list_eq_of_perm_antitone {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·)) :
    l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hba hab) h1 h2 hperm

lemma primeFactorsList_length_pos {n : ℕ} (hn : 2 ≤ n) : 0 < n.primeFactorsList.length := by
  by_contra h
  have h0 : n.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  rw [h0, List.prod_nil] at hprod
  omega

lemma primeFactorsList_prod_range {n : ℕ} (f : ℕ → ℕ) (hpos : ∀ i < n, f i ≠ 0) :
    ((∏ i ∈ Finset.range n, f i).primeFactorsList : Multiset ℕ) =
      ∑ i ∈ Finset.range n, ((f i).primeFactorsList : Multiset ℕ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hprod_ne : ∏ i ∈ Finset.range k, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hpos i (by have := Finset.mem_range.mp hi; omega))
    have hfk_ne : f k ≠ 0 := hpos k (Nat.lt_succ_self k)
    have hperm := Nat.perm_primeFactorsList_mul hprod_ne hfk_ne
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.coe_add, ih (fun i hi => hpos i (by omega))]

lemma primeFactorsList_of_prod_primes {n : ℕ} (q : ℕ → ℕ) (hq : ∀ i < n, (q i).Prime) :
    ((∏ i ∈ Finset.range n, q i).primeFactorsList : Multiset ℕ) =
      ((List.range n).map q : Multiset ℕ) := by
  rw [primeFactorsList_prod_range q (fun i hi => (hq i hi).ne_zero)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← Multiset.coe_add, ih (fun i hi => hq i (by omega)),
        Nat.primeFactorsList_prime (hq k (Nat.lt_succ_self k))]

lemma nextExps_getD_add_one_prime (es : List ℕ) {i : ℕ} (hi : i < (nextExps es).length) :
    ((nextExps es).getD i 0 + 1).Prime := by
  set val := (nextExps es).getD i 0
  have hmem : val ∈ nextExps es := by
    dsimp only [val]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  unfold nextExps at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨e, j⟩, _, hrep⟩
  rw [List.mem_replicate] at hrep
  dsimp only at hrep
  rw [hrep.2, Nat.sub_add_cancel (p_prime j).pos]
  exact p_prime j

/-- Key Zero-Merge Theorem (with optional `i = 0` swap criterion). -/
theorem L_eq_nextExps_of_zero_merge (es : List ℕ)
    (ht : 0 < (nextExps es).length)
    (hcrit : ∀ i < (nextExps es).length, ∀ u v : ℕ,
      2 ≤ v → v ≤ u → (nextExps es).getD i 0 + 1 ≤ u * v →
      p ((nextExps es).length - 1) < p i ^ u ∨
      (i = 0 ∧ u < (nextExps es).getD 0 0 + 1 ∧
        2 ^ ((nextExps es).getD 0 0 + 1 - u) * p ((nextExps es).length - 1) ^ (v - 1) <
        3 ^ ((nextExps es).getD 0 0 + 1 - u) * 2 ^ (u * (v - 1)))) :
    L (prodPrimes es) = prodPrimes (nextExps es) := by
  set m := prodPrimes es
  set t := (nextExps es).length
  let q : ℕ → ℕ := fun i => (nextExps es).getD i 0 + 1
  have hm_pos : 1 ≤ m := prodPrimes_pos es
  have hq_prime : ∀ i < t, (q i).Prime := fun i hi => nextExps_getD_add_one_prime es hi
  have hq_prod : ∏ i ∈ Finset.range t, q i = m := nextExps_prod_add_one es
  have hq_anti : ∀ i j, i ≤ j → j < t → q j ≤ q i := fun i j hij hj =>
    Nat.add_le_add_right (nextExps_antitone es hij hj) 1
  obtain ⟨ds, hds_pos, hds_anti, hds_prod, hL_eq⟩ := L_eq_prodPrimes hm_pos
  set s := ds.length
  let d : ℕ → ℕ := fun i => ds.getD i 0 + 1
  have hd_ge2 : ∀ i < s, 2 ≤ d i := fun i hi => by
    dsimp only [d]; have := hds_pos i hi; omega
  have hd_anti : ∀ i j, i ≤ j → j < s → d j ≤ d i := fun i j hij hj =>
    Nat.add_le_add_right (hds_anti i j hij hj) 1
  have hM_q : (m.primeFactorsList : Multiset ℕ) = ((List.range t).map q : Multiset ℕ) := by
    rw [← hq_prod]; exact primeFactorsList_of_prod_primes q hq_prime
  have hM_d : (m.primeFactorsList : Multiset ℕ) =
      ∑ i ∈ Finset.range s, ((d i).primeFactorsList : Multiset ℕ) := by
    rw [← hds_prod]; exact primeFactorsList_prod_range d (fun i hi => by have := hd_ge2 i hi; omega)
  have hall_prime : ∀ i < s, (d i).Prime := by
    by_contra hnot
    push Not at hnot
    classical
    let P : ℕ → Prop := fun i => i < s ∧ ¬ (d i).Prime
    have hex : ∃ i, P i := hnot
    set i₀ := Nat.find hex
    have hi₀_spec : i₀ < s ∧ ¬ (d i₀).Prime := Nat.find_spec hex
    have hi₀_lt : i₀ < s := hi₀_spec.1
    have hi₀_np : ¬ (d i₀).Prime := hi₀_spec.2
    have hprev_prime : ∀ i < i₀, (d i).Prime := by
      intro i hi
      by_contra hnp
      exact Nat.find_min hex hi ⟨lt_trans hi hi₀_lt, hnp⟩
    have hs_lt_t : s + 1 ≤ t := by
      have hcard_q : (m.primeFactorsList : Multiset ℕ).card = t := by
        rw [hM_q, Multiset.coe_card, List.length_map, List.length_range]
      have hcard_d : s + 1 ≤ (m.primeFactorsList : Multiset ℕ).card := by
        rw [hM_d, multiset_card_finset_sum]
        have hge2_i0 : 2 ≤ ((d i₀).primeFactorsList : Multiset ℕ).card := by
          rw [Multiset.coe_card]
          have hd0_ge2 : 2 ≤ d i₀ := hd_ge2 i₀ hi₀_lt
          have hv_p : (d i₀).minFac.Prime := Nat.minFac_prime (by omega)
          have hdiv_ge2 : 2 ≤ d i₀ / (d i₀).minFac := by
            have hsq := Nat.minFac_sq_le_self (by omega) hi₀_np
            have hmul : (d i₀).minFac * (d i₀ / (d i₀).minFac) = d i₀ :=
              Nat.mul_div_cancel' (Nat.minFac_dvd (d i₀))
            have := hv_p.two_le
            nlinarith
          have hperm := Nat.perm_primeFactorsList_mul hv_p.ne_zero (by omega : d i₀ / (d i₀).minFac ≠ 0)
          rw [Nat.mul_div_cancel' (Nat.minFac_dvd (d i₀))] at hperm
          rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hv_p,
              List.length_singleton]
          have := primeFactorsList_length_pos hdiv_ge2
          omega
        have hge1 : ∀ i ∈ Finset.range s, 1 ≤ ((d i).primeFactorsList : Multiset ℕ).card := by
          intro i hi
          rw [Multiset.coe_card]
          exact primeFactorsList_length_pos (hd_ge2 i (Finset.mem_range.mp hi))
        have hsplit := Finset.add_sum_erase (Finset.range s)
          (fun i => ((d i).primeFactorsList : Multiset ℕ).card) (Finset.mem_range.mpr hi₀_lt)
        have herase : s - 1 ≤ ∑ i ∈ (Finset.range s).erase i₀, ((d i).primeFactorsList : Multiset ℕ).card := by
          calc s - 1 = ((Finset.range s).erase i₀).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi₀_lt), Finset.card_range]
            _ = ∑ _i ∈ (Finset.range s).erase i₀, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum (fun i hi => hge1 i (Finset.mem_of_mem_erase hi))
        omega
      omega
    have hi₀_lt_t : i₀ < t := by omega
    have hq_le_d : q i₀ ≤ d i₀ := by
      have hcnt_q : i₀ + 1 ≤ ((m.primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card := by
        rw [hM_q, Multiset.filter_coe, Multiset.coe_card]
        have hlen : (((List.range t).filter (fun j => decide (q i₀ ≤ q j))).length) ≤
            (((List.range t).map q).filter (fun x => decide (q i₀ ≤ x))).length := by
          rw [List.filter_map, List.length_map]; rfl
        have hlen2 : i₀ + 1 ≤ ((List.range t).filter (fun j => decide (q i₀ ≤ q j))).length := by
          have hsub2 : List.range (i₀ + 1) ⊆ (List.range t).filter (fun j => decide (q i₀ ≤ q j)) := by
            intro j hj
            rw [List.mem_range] at hj
            rw [List.mem_filter, List.mem_range]
            exact ⟨by omega, decide_eq_true (hq_anti j i₀ (by omega) hi₀_lt_t)⟩
          calc i₀ + 1 = (List.range (i₀ + 1)).length := by rw [List.length_range]
            _ ≤ ((List.range t).filter (fun j => decide (q i₀ ≤ q j))).length :=
                List.Nodup.length_le_of_subset List.nodup_range hsub2
        exact le_trans hlen2 hlen
      have hcnt_d : ((m.primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card =
          ∑ i ∈ Finset.range s, (((d i).primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card := by
        rw [hM_d, multiset_filter_finset_sum, multiset_card_finset_sum]
      rw [hcnt_d] at hcnt_q
      have hsplit : Finset.range s = Finset.range i₀ ∪ Finset.Ico i₀ s := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range i₀) (Finset.Ico i₀ s) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [hsplit, Finset.sum_union hdisj] at hcnt_q
      have hhead_le : ∑ i ∈ Finset.range i₀,
          (((d i).primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card ≤ i₀ := by
        calc ∑ i ∈ Finset.range i₀, (((d i).primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card
            ≤ ∑ _i ∈ Finset.range i₀, 1 := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Nat.primeFactorsList_prime (hprev_prime i (Finset.mem_range.mp hi))]
              have := multiset_card_filter_le (([d i] : List ℕ) : Multiset ℕ) (q i₀ ≤ ·)
              simpa using this
          _ = i₀ := by simp
      have htail_pos : 0 < ∑ i ∈ Finset.Ico i₀ s,
          (((d i).primeFactorsList : Multiset ℕ).filter (q i₀ ≤ ·)).card := by omega
      obtain ⟨j, hjmem, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero htail_pos.ne'
      have hj_ico := Finset.mem_Ico.mp hjmem
      obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hjpos)
      rw [Multiset.mem_filter, Multiset.mem_coe] at hr
      have hrdvd : r ∣ d j := Nat.dvd_of_mem_primeFactorsList hr.1
      have hrle : r ≤ d j := Nat.le_of_dvd (by have := hd_ge2 j hj_ico.2; omega) hrdvd
      exact le_trans (le_trans hr.2 hrle) (hd_anti i₀ j hj_ico.1 hj_ico.2)
    set v := (d i₀).minFac
    set u := d i₀ / v
    have hd0_ge2 : 2 ≤ d i₀ := hd_ge2 i₀ hi₀_lt
    have hv_prime : v.Prime := Nat.minFac_prime (by omega)
    have hv_ge2 : 2 ≤ v := hv_prime.two_le
    have huv : u * v = d i₀ := by rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.minFac_dvd (d i₀))
    have hv_le_u : v ≤ u := by
      have hsq := Nat.minFac_sq_le_self (by omega) hi₀_np
      nlinarith
    have hq_le_uv : q i₀ ≤ u * v := by rw [huv]; exact hq_le_d
    have hps_le : p s ≤ p (t - 1) := p_mono (by omega)
    rcases hcrit i₀ hi₀_lt_t u v hv_ge2 hv_le_u hq_le_uv with hsimple | ⟨hi0_eq, hu_lt_q0, hswap⟩
    · -- Simple split
      let ds' : List ℕ := ds.set i₀ (u - 1) ++ [v - 1]
      have hds'_len : ds'.length = s + 1 := by simp [ds', s]
      have hds'_get : ∀ j < s + 1, ds'.getD j 0 =
          if j = s then v - 1 else if j = i₀ then u - 1 else ds.getD j 0 := by
        intro j hj
        dsimp only [ds']
        rw [List.getD_eq_getElem?_getD]
        by_cases hjs : j = s
        · subst hjs
          rw [List.getElem?_append_right (by simp [s])]
          simp [s]
        · have hjlt : j < s := by omega
          rw [List.getElem?_append_left (by simp [s, hjlt]), if_neg hjs]
          by_cases hji : j = i₀
          · subst hji
            rw [if_pos rfl, List.getElem?_set_self (by exact hi₀_lt)]
            rfl
          · rw [List.getElem?_set_ne (Ne.symm hji), if_neg hji, List.getD_eq_getElem?_getD]
      set k' := prodPrimes ds'
      have hk'_pos : 0 < k' := prodPrimes_pos ds'
      have hk'_div : k'.divisors.card = m := by
        rw [divisors_card_prodPrimes, hds'_len, Finset.prod_range_succ, hds'_get s (Nat.lt_succ_self s),
            if_pos rfl, Nat.sub_add_cancel (by omega : 1 ≤ v)]
        rw [← hds_prod]
        have hsplit1 := Finset.mul_prod_erase (Finset.range s)
          (fun j => ds'.getD j 0 + 1) (Finset.mem_range.mpr hi₀_lt)
        have hsplit2 := Finset.mul_prod_erase (Finset.range s)
          (fun j => ds.getD j 0 + 1) (Finset.mem_range.mpr hi₀_lt)
        rw [← hsplit1, ← hsplit2, hds'_get i₀ (by omega), if_neg (by omega), if_pos rfl,
            Nat.sub_add_cancel (by omega : 1 ≤ u)]
        have heq_rest : ∏ j ∈ (Finset.range s).erase i₀, (ds'.getD j 0 + 1) =
            ∏ j ∈ (Finset.range s).erase i₀, (ds.getD j 0 + 1) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hjlt : j < s := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
          rw [hds'_get j (by omega), if_neg (by omega), if_neg hjne]
        rw [heq_rest]
        have hd0 : ds.getD i₀ 0 + 1 = u * v := huv.symm
        rw [hd0]; ring
      have hk'_lt : k' < L m := by
        rw [hL_eq]
        unfold k' prodPrimes
        rw [hds'_len, Finset.prod_range_succ, hds'_get s (Nat.lt_succ_self s), if_pos rfl]
        have hsplit1 := Finset.mul_prod_erase (Finset.range s)
          (fun j => p j ^ ds'.getD j 0) (Finset.mem_range.mpr hi₀_lt)
        have hsplit2 := Finset.mul_prod_erase (Finset.range s)
          (fun j => p j ^ ds.getD j 0) (Finset.mem_range.mpr hi₀_lt)
        rw [← hsplit1, ← hsplit2, hds'_get i₀ (by omega), if_neg (by omega), if_pos rfl]
        have heq_rest : ∏ j ∈ (Finset.range s).erase i₀, p j ^ ds'.getD j 0 =
            ∏ j ∈ (Finset.range s).erase i₀, p j ^ ds.getD j 0 := by
          apply Finset.prod_congr rfl
          intro j hj
          have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hjlt : j < s := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
          rw [hds'_get j (by omega), if_neg (by omega), if_neg hjne]
        rw [heq_rest]
        have hrest_pos : 0 < ∏ j ∈ (Finset.range s).erase i₀, p j ^ ds.getD j 0 :=
          Finset.prod_pos (fun j _ => pow_pos (p_pos j) _)
        have hpow_lt : p i₀ ^ (u - 1) * p s ^ (v - 1) < p i₀ ^ ds.getD i₀ 0 := by
          have hexp : ds.getD i₀ 0 = (u - 1) + u * (v - 1) := by
            have : ds.getD i₀ 0 + 1 = u * v := huv.symm
            have : u * (v - 1) + u = u * v := by
              rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ v)]
            omega
          rw [hexp, pow_add]
          apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (p_pos i₀) _)
          rw [pow_mul]
          exact Nat.pow_lt_pow_left (lt_of_le_of_lt hps_le hsimple) (by omega)
        calc p i₀ ^ (u - 1) * (∏ j ∈ (Finset.range s).erase i₀, p j ^ ds.getD j 0) * p s ^ (v - 1)
            = (p i₀ ^ (u - 1) * p s ^ (v - 1)) * ∏ j ∈ (Finset.range s).erase i₀, p j ^ ds.getD j 0 := by ring
          _ < p i₀ ^ ds.getD i₀ 0 * ∏ j ∈ (Finset.range s).erase i₀, p j ^ ds.getD j 0 :=
              Nat.mul_lt_mul_of_pos_right hpow_lt hrest_pos
      have hle := L_le hk'_pos hk'_div
      omega
    · -- Refined `i₀ = 0` swap
      have huv0 : u * v = d 0 := by rw [← hi0_eq]; exact huv
      have h0_lt : 0 < s := by rw [← hi0_eq]; exact hi₀_lt
      have hq0_p : (q 0).Prime := hq_prime 0 ht
      have hu_lt_q0' : u < q 0 := hu_lt_q0
      have hq0_ndvd : ¬ q 0 ∣ d 0 := by
        rw [← huv0]
        intro h
        rcases hq0_p.dvd_mul.mp h with hu | hv
        · have := Nat.le_of_dvd (by omega) hu; omega
        · have := Nat.le_of_dvd (by omega) hv; omega
      have hq0_dvd_m : q 0 ∣ m := by
        rw [← hq_prod]
        exact Finset.dvd_prod_of_mem q (Finset.mem_range.mpr ht)
      rw [← hds_prod] at hq0_dvd_m
      obtain ⟨j, hjmem, hq0_dj⟩ := (hq0_p.prime.dvd_finsetProd_iff d).mp hq0_dvd_m
      have hjlt : j < s := Finset.mem_range.mp hjmem
      have hjne0 : j ≠ 0 := fun h0 => hq0_ndvd (h0 ▸ hq0_dj)
      have hs_ge2 : 2 ≤ s := by omega
      have hq0_le_d1 : q 0 ≤ d 1 :=
        le_trans (Nat.le_of_dvd (by have := hd_ge2 j hjlt; omega) hq0_dj) (hd_anti 1 j (by omega) hjlt)
      let ds' : List ℕ := (ds.set 0 (ds.getD 1 0)).set 1 (u - 1) ++ [v - 1]
      have hds'_len : ds'.length = s + 1 := by simp [ds', s]
      have hds'_get : ∀ r < s + 1, ds'.getD r 0 =
          if r = s then v - 1
          else if r = 1 then u - 1
          else if r = 0 then ds.getD 1 0
          else ds.getD r 0 := by
        intro r hr
        dsimp only [ds']
        rw [List.getD_eq_getElem?_getD]
        by_cases hrs : r = s
        · subst hrs; rw [List.getElem?_append_right (by simp [s])]; simp [s]
        · have hrlt : r < s := by omega
          rw [List.getElem?_append_left (by simp [s, hrlt]), if_neg hrs]
          by_cases hr1 : r = 1
          · subst hr1
            rw [if_pos rfl, List.getElem?_set_self (by simp; omega)]
            rfl
          · rw [List.getElem?_set_ne (Ne.symm hr1), if_neg hr1]
            by_cases hr0 : r = 0
            · subst hr0
              rw [if_pos rfl, List.getElem?_set_self (by exact h0_lt)]
              rfl
            · rw [List.getElem?_set_ne (Ne.symm hr0), if_neg hr0, List.getD_eq_getElem?_getD]
      set k' := prodPrimes ds'
      have hk'_pos : 0 < k' := prodPrimes_pos ds'
      have hrange_split : ∀ (f : ℕ → ℕ),
          ∏ r ∈ Finset.range s, f r = f 0 * f 1 * ∏ r ∈ Finset.Ico 2 s, f r := by
        intro f
        have hu : Finset.range s = Finset.range 2 ∪ Finset.Ico 2 s := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range 2) (Finset.Ico 2 s) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
        rw [hu, Finset.prod_union hd, Finset.prod_range_succ, Finset.prod_range_one]
      have hk'_div : k'.divisors.card = m := by
        rw [divisors_card_prodPrimes, hds'_len, Finset.prod_range_succ,
            hds'_get s (Nat.lt_succ_self s), if_pos rfl,
            Nat.sub_add_cancel (by omega : 1 ≤ v), hrange_split,
            ← hds_prod, hrange_split]
        rw [hds'_get 0 (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            hds'_get 1 (by omega), if_neg (by omega), if_pos rfl,
            Nat.sub_add_cancel (by omega : 1 ≤ u)]
        have heq_rest : ∏ r ∈ Finset.Ico 2 s, (ds'.getD r 0 + 1) =
            ∏ r ∈ Finset.Ico 2 s, (ds.getD r 0 + 1) := by
          apply Finset.prod_congr rfl
          intro r hr
          have hrc := Finset.mem_Ico.mp hr
          rw [hds'_get r (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [heq_rest]
        have hd0 : ds.getD 0 0 + 1 = u * v := huv0.symm
        rw [hd0]; ring
      have hk'_lt : k' < L m := by
        rw [hL_eq]
        unfold k' prodPrimes
        rw [hds'_len, Finset.prod_range_succ, hds'_get s (Nat.lt_succ_self s), if_pos rfl,
            hrange_split, hrange_split]
        rw [hds'_get 0 (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            hds'_get 1 (by omega), if_neg (by omega), if_pos rfl, p_zero, p_one]
        have heq_rest : ∏ r ∈ Finset.Ico 2 s, p r ^ ds'.getD r 0 =
            ∏ r ∈ Finset.Ico 2 s, p r ^ ds.getD r 0 := by
          apply Finset.prod_congr rfl
          intro r hr
          have hrc := Finset.mem_Ico.mp hr
          rw [hds'_get r (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [heq_rest]
        have hrest_pos : 0 < ∏ r ∈ Finset.Ico 2 s, p r ^ ds.getD r 0 :=
          Finset.prod_pos (fun r _ => pow_pos (p_pos r) _)
        have hmain_lt : 2 ^ ds.getD 1 0 * 3 ^ (u - 1) * p s ^ (v - 1) <
            2 ^ ds.getD 0 0 * 3 ^ ds.getD 1 0 := by
          have hd0_eq : ds.getD 0 0 = (u - 1) + u * (v - 1) := by
            have : ds.getD 0 0 + 1 = u * v := huv0.symm
            have : u * (v - 1) + u = u * v := by
              rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ v)]
            omega
          have hu_le_d1 : u ≤ ds.getD 1 0 + 1 := by
            change u ≤ d 1; omega
          have hd1_eq : ds.getD 1 0 = (u - 1) + (d 1 - u) := by
            change ds.getD 1 0 = (u - 1) + (ds.getD 1 0 + 1 - u); omega
          have hcore : 2 ^ (d 1 - u) * p s ^ (v - 1) < 3 ^ (d 1 - u) * 2 ^ (u * (v - 1)) := by
            have hdiff : d 1 - u = (d 1 - q 0) + (q 0 - u) := by omega
            rw [hdiff, pow_add, pow_add]
            have h1 : 2 ^ (q 0 - u) * p s ^ (v - 1) < 3 ^ (q 0 - u) * 2 ^ (u * (v - 1)) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hps_le _)) hswap
            calc 2 ^ (d 1 - q 0) * 2 ^ (q 0 - u) * p s ^ (v - 1)
                = 2 ^ (d 1 - q 0) * (2 ^ (q 0 - u) * p s ^ (v - 1)) := by ring
              _ < 2 ^ (d 1 - q 0) * (3 ^ (q 0 - u) * 2 ^ (u * (v - 1))) :=
                  Nat.mul_lt_mul_of_pos_left h1 (pow_pos (by omega) _)
              _ ≤ 3 ^ (d 1 - q 0) * (3 ^ (q 0 - u) * 2 ^ (u * (v - 1))) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
              _ = 3 ^ (d 1 - q 0) * 3 ^ (q 0 - u) * 2 ^ (u * (v - 1)) := by ring
          calc 2 ^ ds.getD 1 0 * 3 ^ (u - 1) * p s ^ (v - 1)
              = (2 ^ (u - 1) * 3 ^ (u - 1)) * (2 ^ (d 1 - u) * p s ^ (v - 1)) := by
                  rw [hd1_eq, pow_add]; ring
            _ < (2 ^ (u - 1) * 3 ^ (u - 1)) * (3 ^ (d 1 - u) * 2 ^ (u * (v - 1))) :=
                Nat.mul_lt_mul_of_pos_left hcore (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
            _ = 2 ^ ds.getD 0 0 * 3 ^ ds.getD 1 0 := by
                rw [hd0_eq, hd1_eq, pow_add, pow_add]; ring
        calc 2 ^ ds.getD 1 0 * 3 ^ (u - 1) * (∏ r ∈ Finset.Ico 2 s, p r ^ ds.getD r 0) * p s ^ (v - 1)
            = (2 ^ ds.getD 1 0 * 3 ^ (u - 1) * p s ^ (v - 1)) * ∏ r ∈ Finset.Ico 2 s, p r ^ ds.getD r 0 := by ring
          _ < (2 ^ ds.getD 0 0 * 3 ^ ds.getD 1 0) * ∏ r ∈ Finset.Ico 2 s, p r ^ ds.getD r 0 :=
              Nat.mul_lt_mul_of_pos_right hmain_lt hrest_pos
      have hle := L_le hk'_pos hk'_div
      omega
  have hM_d_primes : (m.primeFactorsList : Multiset ℕ) = ((List.range s).map d : Multiset ℕ) := by
    rw [← hds_prod]; exact primeFactorsList_of_prod_primes d hall_prime
  have hperm : ((List.range s).map d).Perm ((List.range t).map q) :=
    Multiset.coe_eq_coe.mp (hM_d_primes.symm.trans hM_q)
  have hpw_d : ((List.range s).map d).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact hd_anti i j hij.le hj
  have hpw_q : ((List.range t).map q).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact hq_anti i j hij.le hj
  have hlist_eq : (List.range s).map d = (List.range t).map q :=
    list_eq_of_perm_antitone hperm hpw_d hpw_q
  have hs_eq_t : s = t := by
    have := congrArg List.length hlist_eq
    simpa using this
  have hds_eq : ds = nextExps es := by
    apply List.ext_getElem hs_eq_t
    intro i hi1 hi2
    have hget := congrArg (fun l => l.getD i 0) hlist_eq
    have hi_s : i < s := hi1
    have hi_t : i < t := hi2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_s,
      List.getElem?_range hi_t, Option.map_some, Option.getD_some] at hget
    have hd_i : d i = ds[i] + 1 := by
      dsimp only [d]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_s, Option.getD_some]
    have hq_i : q i = (nextExps es)[i] + 1 := by
      dsimp only [q]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_t, Option.getD_some]
    omega
  rw [hL_eq, hds_eq]

/-! ## Section 5: Base cases `n = 2, 3, 4, 5, 6, 7, 8` -/

lemma a_two : a 2 = 9 := by
  have hdef : a 2 = sInf {k : ℕ | 0 < k ∧ 3 ∣ k ∧ k.divisors.card = 3} := rfl
  rw [hdef]
  have hmem : 9 ∈ {k : ℕ | 0 < k ∧ 3 ∣ k ∧ k.divisors.card = 3} := by decide
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨9, hmem⟩
  intro k hk
  by_contra hlt
  push Not at hlt
  have hall : ∀ x < 9, ¬ (0 < x ∧ 3 ∣ x ∧ x.divisors.card = 3) := by decide
  exact hall k hlt hk

lemma L_9 : L 9 = 36 := by
  have hprod : prodPrimes [0, 2] = 9 := by
    simp [prodPrimes, Finset.prod_range_succ]
  have hnext : nextExps [0, 2] = [2, 2] := by
    simp [nextExps]
  have hres : prodPrimes [2, 2] = 36 := by
    simp [prodPrimes, Finset.prod_range_succ]
  rw [← hprod, ← hres, ← hnext]
  apply L_eq_nextExps_of_zero_merge [0, 2]
  · rw [hnext]; simp
  · intro i hi u v hv hvu _
    left
    rw [hnext] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi ⊢
    have hpt : p (2 - 1) = 3 := p_one
    rw [hpt]
    have hp2 : 2 ≤ p i := p_two_le i
    have hpow : 2 ^ 2 ≤ p i ^ u := le_trans (Nat.pow_le_pow_left hp2 2)
      (Nat.pow_le_pow_right (p_pos i) (by omega))
    omega

lemma a_three : a 3 = 36 := by
  rw [a_succ_eq_L_of_dvd (n := 2) (by omega) (by rw [a_two]; omega) (by rw [a_two, L_9]; decide),
      a_two, L_9]

def es4 : List ℕ := [2, 2, 1, 1]

lemma prodPrimes_es4 : prodPrimes es4 = 1260 := by
  have hp3 : p 3 = 7 := by rw [p_eq_primes56 3 (by decide)]; decide
  simp [prodPrimes, es4, Finset.prod_range_succ, hp3]

lemma L_36 : L 36 = 1260 := by
  have h1260_mem : 0 < 1260 ∧ (1260 : ℕ).divisors.card = 36 := by
    refine ⟨by omega, ?_⟩
    rw [← prodPrimes_es4, divisors_card_prodPrimes]
    decide
  apply le_antisymm (L_le h1260_mem.1 h1260_mem.2)
  obtain ⟨ds, hds_pos, hds_anti, hds_prod, hL_eq⟩ := L_eq_prodPrimes (m := 36) (by omega)
  rw [hL_eq]
  set s := ds.length
  let d : ℕ → ℕ := fun i => ds.getD i 0 + 1
  have hd_ge2 : ∀ i < s, 2 ≤ d i := fun i hi => by
    dsimp only [d]; have := hds_pos i hi; omega
  have hd_anti : ∀ i j, i ≤ j → j < s → d j ≤ d i := fun i j hij hj =>
    Nat.add_le_add_right (hds_anti i j hij hj) 1
  have hd_prod : ∏ i ∈ Finset.range s, d i = 36 := hds_prod
  have hs_pos : 0 < s := by
    by_contra h0; push Not at h0
    have hs0 : s = 0 := by omega
    rw [hs0, Finset.range_zero, Finset.prod_empty] at hd_prod; omega
  have hs_le4 : s ≤ 4 := by
    have hM := primeFactorsList_prod_range d (fun i hi => by have := hd_ge2 i hi; omega)
    rw [hd_prod] at hM
    have hcard := congrArg Multiset.card hM
    rw [multiset_card_finset_sum, Multiset.coe_card] at hcard
    have h36 : (36 : ℕ).primeFactorsList.length = 4 := by
      have h36_eq : (36 : ℕ) = ∏ i ∈ Finset.range 4, (if i < 2 then 2 else 3) := by decide
      have hM36 := primeFactorsList_of_prod_primes (n := 4) (fun i => if i < 2 then 2 else 3)
        (fun i _ => by split_ifs <;> decide)
      rw [← h36_eq] at hM36
      have hc := congrArg Multiset.card hM36
      rw [Multiset.coe_card, Multiset.coe_card, List.length_map, List.length_range] at hc
      exact hc
    rw [h36] at hcard
    have hle : s ≤ ∑ i ∈ Finset.range s, ((d i).primeFactorsList : Multiset ℕ).card := by
      calc s = ∑ _i ∈ Finset.range s, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi => by
            rw [Multiset.coe_card]
            exact primeFactorsList_length_pos (hd_ge2 i (Finset.mem_range.mp hi)))
    omega
  have hp0 : p 0 = 2 := p_zero
  have hp1 : p 1 = 3 := p_one
  have hp2 : p 2 = 5 := p_two
  have hp3 : p 3 = 7 := by rw [p_eq_primes56 3 (by decide)]; decide
  unfold prodPrimes
  change 1260 ≤ ∏ i ∈ Finset.range s, p i ^ ds.getD i 0
  by_cases hs1 : s = 1
  · rw [hs1, Finset.prod_range_one, hp0]
    rw [hs1, Finset.prod_range_one] at hd_prod
    have h0 : ds.getD 0 0 = 35 := by dsimp only [d] at hd_prod; omega
    rw [h0]; decide
  by_cases hs2 : s = 2
  · rw [hs2, Finset.prod_range_succ, Finset.prod_range_one, hp0, hp1]
    rw [hs2, Finset.prod_range_succ, Finset.prod_range_one] at hd_prod
    have hge : d 1 ≤ d 0 := hd_anti 0 1 (by omega) (by omega)
    have h1 : 2 ≤ d 1 := hd_ge2 1 (by omega)
    have h0_lt : d 0 < 19 := by
      by_contra h
      have h19 : 19 ≤ d 0 := by omega
      have h38 : 38 ≤ d 0 * d 1 := Nat.mul_le_mul h19 h1
      omega
    have h1_lt : d 1 < 19 := by omega
    have hbound : ∀ a < 19, ∀ b < 19, 2 ≤ b → b ≤ a → a * b = 36 →
        1260 ≤ 2 ^ (a - 1) * 3 ^ (b - 1) := by decide
    have := hbound (d 0) h0_lt (d 1) h1_lt h1 hge hd_prod
    simpa [d] using this
  by_cases hs3 : s = 3
  · rw [hs3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hp0, hp1, hp2]
    rw [hs3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hd_prod
    have h01 : d 1 ≤ d 0 := hd_anti 0 1 (by omega) (by omega)
    have h12 : d 2 ≤ d 1 := hd_anti 1 2 (by omega) (by omega)
    have h2 : 2 ≤ d 2 := hd_ge2 2 (by omega)
    have hc_le3 : d 2 ≤ 3 := by
      by_contra hc; push Not at hc
      have h4 : 4 ≤ d 2 := by omega
      have h16 : 16 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h4 (le_trans h12 h01)) (le_trans h4 h12)
      have h64 : 64 ≤ d 0 * d 1 * d 2 := Nat.mul_le_mul h16 h4
      omega
    have hcase : (d 0 = 4 ∧ d 1 = 3 ∧ d 2 = 3) ∨
        (d 0 = 6 ∧ d 1 = 3 ∧ d 2 = 2) ∨
        (d 0 = 9 ∧ d 1 = 2 ∧ d 2 = 2) := by
      rcases (by omega : d 2 = 2 ∨ d 2 = 3) with hc2 | hc3
      · rw [hc2] at hd_prod
        have hab : d 0 * d 1 = 18 := by omega
        have hb_le4 : d 1 ≤ 4 := by
          by_contra hb
          have h5 : 5 ≤ d 1 := by omega
          have h25 : 25 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h5 h01) h5
          omega
        rcases (by omega : d 1 = 2 ∨ d 1 = 3 ∨ d 1 = 4) with hb2 | hb3 | hb4
        · right; right; exact ⟨by rw [hb2] at hab; omega, hb2, hc2⟩
        · right; left; exact ⟨by rw [hb3] at hab; omega, hb3, hc2⟩
        · rw [hb4] at hab; omega
      · rw [hc3] at hd_prod
        have hab : d 0 * d 1 = 12 := by omega
        have hb_le3 : d 1 ≤ 3 := by
          by_contra hb
          have h4 : 4 ≤ d 1 := by omega
          have h16 : 16 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h4 h01) h4
          omega
        have hb3 : d 1 = 3 := by omega
        left; exact ⟨by rw [hb3] at hab; omega, hb3, hc3⟩
    rcases hcase with ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩
    · have e0 : ds.getD 0 0 = 3 := by dsimp only [d] at h0; omega
      have e1 : ds.getD 1 0 = 2 := by dsimp only [d] at h1; omega
      have e2 : ds.getD 2 0 = 2 := by dsimp only [d] at h2'; omega
      rw [e0, e1, e2]; decide
    · have e0 : ds.getD 0 0 = 5 := by dsimp only [d] at h0; omega
      have e1 : ds.getD 1 0 = 2 := by dsimp only [d] at h1; omega
      have e2 : ds.getD 2 0 = 1 := by dsimp only [d] at h2'; omega
      rw [e0, e1, e2]; decide
    · have e0 : ds.getD 0 0 = 8 := by dsimp only [d] at h0; omega
      have e1 : ds.getD 1 0 = 1 := by dsimp only [d] at h1; omega
      have e2 : ds.getD 2 0 = 1 := by dsimp only [d] at h2'; omega
      rw [e0, e1, e2]; decide
  · have hs4 : s = 4 := by omega
    rw [hs4, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one, hp0, hp1, hp2, hp3]
    rw [hs4, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one] at hd_prod
    have h01 : d 1 ≤ d 0 := hd_anti 0 1 (by omega) (by omega)
    have h12 : d 2 ≤ d 1 := hd_anti 1 2 (by omega) (by omega)
    have h23 : d 3 ≤ d 2 := hd_anti 2 3 (by omega) (by omega)
    have h3 : 2 ≤ d 3 := hd_ge2 3 (by omega)
    have he2 : d 3 = 2 := by
      by_contra hne
      have h3' : 3 ≤ d 3 := by omega
      have h01_9 : 9 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h3' (le_trans h23 (le_trans h12 h01))) (le_trans h3' (le_trans h23 h12))
      have h012_27 : 27 ≤ d 0 * d 1 * d 2 := Nat.mul_le_mul h01_9 (le_trans h3' h23)
      have h81 : 81 ≤ d 0 * d 1 * d 2 * d 3 := Nat.mul_le_mul h012_27 h3'
      omega
    rw [he2] at hd_prod
    have hprod3 : d 0 * d 1 * d 2 = 18 := by omega
    have hc2 : d 2 = 2 := by
      by_contra hne
      have h3' : 3 ≤ d 2 := by omega
      have h01_9 : 9 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h3' (le_trans h12 h01)) (le_trans h3' h12)
      have h27 : 27 ≤ d 0 * d 1 * d 2 := Nat.mul_le_mul h01_9 h3'
      omega
    rw [hc2] at hprod3
    have hab : d 0 * d 1 = 9 := by omega
    have hb_le3 : d 1 ≤ 3 := by
      by_contra hb
      have h4 : 4 ≤ d 1 := by omega
      have h16 : 16 ≤ d 0 * d 1 := Nat.mul_le_mul (le_trans h4 h01) h4
      omega
    have hb3 : d 1 = 3 := by
      rcases (by omega : d 1 = 2 ∨ d 1 = 3) with hb2 | hb3
      · rw [hb2] at hab; omega
      · exact hb3
    have ha3 : d 0 = 3 := by rw [hb3] at hab; omega
    have e0 : ds.getD 0 0 = 2 := by dsimp only [d] at ha3; omega
    have e1 : ds.getD 1 0 = 2 := by dsimp only [d] at hb3; omega
    have e2 : ds.getD 2 0 = 1 := by dsimp only [d] at hc2; omega
    have e3 : ds.getD 3 0 = 1 := by dsimp only [d] at he2; omega
    rw [e0, e1, e2, e3]; decide

lemma a_four : a 4 = 1260 := by
  rw [a_succ_eq_L_of_dvd (n := 3) (by omega) (by rw [a_three]; omega) (by rw [a_three, L_36]; decide),
      a_three, L_36]

/-- Computable mirror of `nextExps` for lists of length `≤ 56`, using `primes56`. -/
def nextExpsFast (es : List ℕ) : List ℕ :=
  (es.zipIdx.reverse).flatMap (fun x => List.replicate x.1 (primes56.getD x.2 0 - 1))

lemma nextExps_eq_fast {es : List ℕ} (hlen : es.length ≤ 56) :
    nextExps es = nextExpsFast es := by
  unfold nextExps nextExpsFast
  apply List.flatMap_congr
  intro ⟨e, j⟩ hmem
  rw [List.mem_reverse] at hmem
  have hj : j < es.length := by have := (List.mem_zipIdx hmem).2; omega
  rw [p_eq_primes56 j (by omega)]

def es5 : List ℕ := nextExpsFast es4
def es6 : List ℕ := nextExpsFast es5
def es7 : List ℕ := nextExpsFast es6

lemma nextExps_es4 : nextExps es4 = es5 := nextExps_eq_fast (by decide)
lemma nextExps_es5 : nextExps es5 = es6 := nextExps_eq_fast (by decide)
lemma nextExps_es6 : nextExps es6 = es7 := nextExps_eq_fast (by decide)

/-- Computable checker for the refined zero-merge condition for `es` with `nextExps es` of length `≤ 56`. -/
def checkZeroMergeSmall (nex : List ℕ) (pt : ℕ) : Bool :=
  let q0 := nex.getD 0 0 + 1
  let okGe1 := (List.range nex.length).all (fun i =>
    if i == 0 then true
    else
      let qi := nex.getD i 0 + 1
      let pi := primes56.getD i 0
      (List.range (qi + 1)).all (fun u =>
        if u < 2 || u * u < qi then true
        else pt < pi ^ u))
  let ok0 := (List.range 10).all (fun u =>
    if u < 2 || pt < 2 ^ u then true
    else (List.range (u + 1)).all (fun v =>
      if v < 2 || u * v < q0 then true
      else u < q0 && 2 ^ (q0 - u) * pt ^ (v - 1) < 3 ^ (q0 - u) * 2 ^ (u * (v - 1))))
  okGe1 && ok0

lemma checkZeroMergeSmall_es4 : checkZeroMergeSmall es5 13 = true := by decide
lemma checkZeroMergeSmall_es5 : checkZeroMergeSmall es6 53 = true := by decide
lemma checkZeroMergeSmall_es6 : checkZeroMergeSmall es7 263 = true := by decide

lemma L_eq_nextExps_of_checkSmall {es nex : List ℕ} {pt : ℕ}
    (hnex : nextExps es = nex)
    (hlen_pos : 0 < nex.length)
    (hlen56 : nex.length ≤ 56)
    (hpt : p (nex.length - 1) = pt)
    (hpt_lt : pt < 2 ^ 10)
    (hchk : checkZeroMergeSmall nex pt = true) :
    L (prodPrimes es) = prodPrimes nex := by
  rw [← hnex]
  apply L_eq_nextExps_of_zero_merge es (by rw [hnex]; exact hlen_pos)
  rw [hnex, hpt]
  unfold checkZeroMergeSmall at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨hge1, h0⟩
  intro i hi u v hv hvu huv
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hpow : pt < 2 ^ u
    · left; rw [p_zero]; exact hpow
    · right
      push Not at hpow
      have hu10 : u < 10 := by
        by_contra h10; push Not at h10
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h10
        omega
      have hu_chk := h0 u hu10
      have hcond1 : (u < 2 || pt < 2 ^ u) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hu_chk
      have hv_chk := hu_chk v (by omega)
      have hcond2 : (v < 2 || u * v < nex.getD 0 0 + 1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hv_chk
      exact ⟨rfl, hv_chk.1, hv_chk.2⟩
  · left
    have hi_chk := hge1 i hi
    simp only [beq_iff_eq, hi0, ↓reduceIte, List.all_eq_true, List.mem_range] at hi_chk
    have hpi : p i = primes56.getD i 0 := p_eq_primes56 i (by omega)
    rw [hpi]
    set qi := nex.getD i 0 + 1
    have hu_sq : qi ≤ u * u := le_trans huv (Nat.mul_le_mul_left u hvu)
    by_cases hu_le : u ≤ qi
    · have hu_chk := hi_chk u (by omega)
      have hcond : (u < 2 || u * u < qi) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hu_chk
      exact hu_chk
    · push Not at hu_le
      have hq_chk := hi_chk qi (Nat.lt_succ_self qi)
      have hqi2 : 2 ≤ qi := by
        have := nextExps_all_pos es i (by rw [hnex]; exact hi)
        rw [hnex] at this; dsimp only [qi]; omega
      have hcond : (qi < 2 || qi * qi < qi) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by nlinarith⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq_chk
      have hpi_pos : 0 < primes56.getD i 0 := by rw [← hpi]; exact p_pos i
      exact lt_of_lt_of_le hq_chk (Nat.pow_le_pow_right hpi_pos hu_le.le)

lemma L_es4 : L (prodPrimes es4) = prodPrimes es5 :=
  L_eq_nextExps_of_checkSmall nextExps_es4 (by decide) (by decide)
    (by rw [show es5.length - 1 = 5 by decide, p_eq_primes56 5 (by decide)]; decide)
    (by decide) checkZeroMergeSmall_es4

lemma L_es5 : L (prodPrimes es5) = prodPrimes es6 :=
  L_eq_nextExps_of_checkSmall nextExps_es5 (by decide) (by decide)
    (by rw [show es6.length - 1 = 15 by decide, p_eq_primes56 15 (by decide)]; decide)
    (by decide) checkZeroMergeSmall_es5

lemma L_es6 : L (prodPrimes es6) = prodPrimes es7 :=
  L_eq_nextExps_of_checkSmall nextExps_es6 (by decide) (by decide)
    (by rw [show es7.length - 1 = 55 by decide, p_eq_primes56 55 (by decide)]; decide)
    (by decide) checkZeroMergeSmall_es6

lemma es7_len : es7.length = 56 := by decide
lemma es7_sum : es7.sum = 594 := by decide
lemma es7_pos : ∀ j < es7.length, 0 < es7.getD j 0 := by decide

lemma L_es7 : L (prodPrimes es7) = prodPrimes (nextExps es7) := by
  apply L_eq_nextExps_of_zero_merge es7 (by rw [nextExps_length, es7_sum]; omega)
  rw [nextExps_length, es7_sum, show 594 - 1 = 593 by rfl, p_593]
  intro i hi u v hv hvu huv
  left
  have hu2 : 2 ≤ u := le_trans hv hvu
  have hu_sq : (nextExps es7).getD i 0 + 1 ≤ u * u :=
    le_trans huv (Nat.mul_le_mul_left u hvu)
  by_cases hi18 : 18 ≤ i
  · have h67 : 67 ≤ p i := by
      have hp18 : p 18 = 67 := by rw [p_eq_primes56 18 (by decide)]; decide
      rw [← hp18]; exact p_mono hi18
    calc 4349 < 67 ^ 2 := by decide
      _ ≤ p i ^ 2 := Nat.pow_le_pow_left h67 2
      _ ≤ p i ^ u := Nat.pow_le_pow_right (p_pos i) hu2
  · push Not at hi18
    have hq_lb : p (55 - i) ≤ (nextExps es7).getD i 0 + 1 := by
      have h := (nextExps_getD_bounds_aux es7 es7_pos).1 i (by rw [es7_len]; omega)
      rw [es7_len, show 56 - 1 - i = 55 - i by omega] at h
      have := p_pos (55 - i)
      omega
    have h167 : 167 ≤ p (55 - i) := by
      have hp38 : p 38 = 167 := by rw [p_eq_primes56 38 (by decide)]; decide
      rw [← hp38]; exact p_mono (by omega)
    have hu13 : 13 ≤ u := by nlinarith
    calc 4349 < 2 ^ 13 := by decide
      _ ≤ p i ^ 13 := Nat.pow_le_pow_left (p_two_le i) 13
      _ ≤ p i ^ u := Nat.pow_le_pow_right (p_pos i) hu13

lemma es8_sum : (nextExps es7).sum = 23866 := by
  rw [nextExps_sum, es7_len]
  have heq : ∑ j ∈ Finset.range 56, es7.getD j 0 * (p j - 1) =
      ∑ j ∈ Finset.range 56, es7.getD j 0 * (primes56.getD j 0 - 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [p_eq_primes56 j (Finset.mem_range.mp hj)]
  rw [heq]
  decide

lemma L_es8 : L (prodPrimes (nextExps es7)) = prodPrimes (nextExps (nextExps es7)) := by
  set es8 := nextExps es7
  have hlen8 : es8.length = 594 := by rw [nextExps_length, es7_sum]
  have hsum8 : es8.sum = 23866 := es8_sum
  have hpos8 : ∀ j < es8.length, 0 < es8.getD j 0 := nextExps_all_pos es7
  apply L_eq_nextExps_of_zero_merge es8 (by rw [nextExps_length, hsum8]; omega)
  rw [nextExps_length, hsum8]
  have hpt_ub : p (23866 - 1) < 716010 := by
    have h := p_upper_bound 23865 15 (by omega) (by decide)
    simpa using h
  intro i hi u v hv hvu huv
  left
  have hu2 : 2 ≤ u := le_trans hv hvu
  have hu_sq : (nextExps es8).getD i 0 + 1 ≤ u * u :=
    le_trans huv (Nat.mul_le_mul_left u hvu)
  by_cases hi149 : 149 ≤ i
  · have h863 : 863 ≤ p i := by rw [← p_149]; exact p_mono hi149
    calc p (23866 - 1) < 716010 := hpt_ub
      _ < 863 ^ 2 := by decide
      _ ≤ p i ^ 2 := Nat.pow_le_pow_left h863 2
      _ ≤ p i ^ u := Nat.pow_le_pow_right (p_pos i) hu2
  · push Not at hi149
    have hq_lb : p (593 - i) ≤ (nextExps es8).getD i 0 + 1 := by
      have h := (nextExps_getD_bounds_aux es8 hpos8).1 i (by rw [hlen8]; omega)
      rw [hlen8, show 594 - 1 - i = 593 - i by omega] at h
      have := p_pos (593 - i)
      omega
    have h891 : 891 ≤ p (593 - i) := by
      have := two_mul_add_one_le_p (i := 593 - i) (by omega)
      omega
    have hu30 : 30 ≤ u := by nlinarith
    calc p (23866 - 1) < 716010 := hpt_ub
      _ < 2 ^ 30 := by decide
      _ ≤ p i ^ 30 := Nat.pow_le_pow_left (p_two_le i) 30
      _ ≤ p i ^ u := Nat.pow_le_pow_right (p_pos i) hu30

/-- Block-wise computation of `∑ j < 594, es8[j] * (2 * j)` directly on the 56-element list `es7`. -/
def blockWeightedSumAux (off : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (e, v) :: rest => e * v * (2 * off + e - 1) + blockWeightedSumAux (off + e) rest

lemma blockWeightedSum_eq (off : ℕ) (blocks : List (ℕ × ℕ)) :
    let l := blocks.flatMap (fun x => List.replicate x.1 x.2)
    ∑ j ∈ Finset.range l.length, l.getD j 0 * (2 * (off + j)) =
      blockWeightedSumAux off blocks := by
  induction blocks generalizing off with
  | nil => simp [blockWeightedSumAux]
  | cons hd tl ih =>
    rcases hd with ⟨e, v⟩
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, blockWeightedSumAux]
    rw [Finset.sum_range_add]
    have hfirst : ∑ j ∈ Finset.range e,
        (List.replicate e v ++ tl.flatMap (fun x => List.replicate x.1 x.2)).getD j 0 * (2 * (off + j)) =
        e * v * (2 * off + e - 1) := by
      have hget : ∀ j ∈ Finset.range e,
          (List.replicate e v ++ tl.flatMap (fun x => List.replicate x.1 x.2)).getD j 0 * (2 * (off + j)) =
            v * (2 * off + 2 * j) := by
        intro j hj
        have hjlt : j < e := Finset.mem_range.mp hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjlt]),
            List.getElem?_replicate, if_pos hjlt, Option.getD_some]
        ring
      rw [Finset.sum_congr rfl hget]
      clear hget
      induction e with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        cases m with
        | zero => simp
        | succ m' =>
          have h1 : 2 * off + (m' + 1) - 1 = 2 * off + m' := by omega
          have h2 : 2 * off + (m' + 1 + 1) - 1 = 2 * off + m' + 1 := by omega
          rw [h1, h2]
          ring
    have hsecond : ∑ j ∈ Finset.range (tl.flatMap (fun x => List.replicate x.1 x.2)).length,
        (List.replicate e v ++ tl.flatMap (fun x => List.replicate x.1 x.2)).getD (e + j) 0 *
          (2 * (off + (e + j))) =
        blockWeightedSumAux (off + e) tl := by
      have hcongr : ∀ j ∈ Finset.range (tl.flatMap (fun x => List.replicate x.1 x.2)).length,
          (List.replicate e v ++ tl.flatMap (fun x => List.replicate x.1 x.2)).getD (e + j) 0 *
            (2 * (off + (e + j))) =
          (tl.flatMap (fun x => List.replicate x.1 x.2)).getD j 0 * (2 * ((off + e) + j)) := by
        intro j _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, add_assoc]
      rw [Finset.sum_congr rfl hcongr]
      exact ih (off + e)
    rw [hfirst, hsecond]

lemma es9_sum_ge : 5682100 ≤ (nextExps (nextExps es7)).sum := by
  set es8 := nextExps es7
  rw [nextExps_sum]
  have hge : ∑ j ∈ Finset.range es8.length, es8.getD j 0 * (2 * j) ≤
      ∑ j ∈ Finset.range es8.length, es8.getD j 0 * (p j - 1) :=
    Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (two_mul_le_p_sub_one j))
  refine le_trans ?_ hge
  have hes8_eq : es8 = (es7.zipIdx.reverse.map (fun x => (x.1, primes56.getD x.2 0 - 1))).flatMap
      (fun x => List.replicate x.1 x.2) := by
    dsimp only [es8]
    rw [nextExps_eq_fast (by decide)]
    unfold nextExpsFast
    rw [List.flatMap_map]
  have hblk := blockWeightedSum_eq 0
    (es7.zipIdx.reverse.map (fun x => (x.1, primes56.getD x.2 0 - 1)))
  dsimp only at hblk
  rw [← hes8_eq] at hblk
  simp only [zero_add] at hblk
  rw [hblk]
  decide

/-! ## Section 6: Pure-`ℕ` induction for all `n ≥ 9` -/

def Lfn (k : ℕ) : ℕ := Nat.log 2 (k + 2) + 1

lemma Lfn_ge_15 {r : ℕ} (hr : 16384 ≤ r) : 15 ≤ Lfn r := by
  unfold Lfn
  have h14 : 14 ≤ Nat.log 2 (r + 2) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    omega
  omega

lemma lt_two_pow_Lfn (k : ℕ) : k + 2 < 2 ^ Lfn k := by
  unfold Lfn
  exact Nat.lt_pow_succ_log_self (by omega) (k + 2)

lemma two_pow_pred_Lfn_le (k : ℕ) : 2 ^ (Lfn k - 1) ≤ k + 2 := by
  unfold Lfn
  simp only [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by omega)

lemma two_pow_gt_36_sq {L : ℕ} (hL : 15 ≤ L) : 36 * L ^ 2 < 2 ^ (L - 1) - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 15 := ⟨L - 15, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    have hstep : 2 ^ (m + 1 + 15 - 1) = 2 * 2 ^ (m + 15 - 1) := by
      have : m + 1 + 15 - 1 = (m + 15 - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hstep]
    have hsq : 36 * (m + 1 + 15) ^ 2 ≤ 2 * (36 * (m + 15) ^ 2) := by nlinarith
    omega

lemma two_pow_gt_self (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

/-- Zero-merge holds for any antitone positive `es` with `r ≥ 16384` and `5 * e_0 ≤ r`. -/
lemma zero_merge_of_inv {es : List ℕ}
    (hpos : ∀ j < es.length, 0 < es.getD j 0)
    (hanti : ∀ i j, i ≤ j → j < es.length → es.getD j 0 ≤ es.getD i 0)
    (hr : 16384 ≤ es.length)
    (h5e0 : 5 * es.getD 0 0 ≤ es.length) :
    L (prodPrimes es) = prodPrimes (nextExps es) := by
  set r := es.length
  set e0 := es.getD 0 0
  set t := (nextExps es).length
  set Lv := Lfn r
  have hLv15 : 15 ≤ Lv := Lfn_ge_15 hr
  have ht_eq : t = es.sum := nextExps_length es
  have hsum_eq : es.sum = ∑ j ∈ Finset.range r, es.getD j 0 := list_sum_eq_finset_sum es
  have ht_pos : 0 < t := by
    rw [ht_eq, hsum_eq]
    have h0 := hpos 0 (by omega)
    have hle : es.getD 0 0 ≤ ∑ j ∈ Finset.range r, es.getD j 0 :=
      Finset.single_le_sum (f := fun j => es.getD j 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 0 < r))
    omega
  have ht_ub : t ≤ r * e0 := by
    rw [ht_eq, hsum_eq]
    calc ∑ j ∈ Finset.range r, es.getD j 0
        ≤ ∑ _j ∈ Finset.range r, e0 := Finset.sum_le_sum (fun j hj =>
            hanti 0 j (Nat.zero_le j) (Finset.mem_range.mp hj))
      _ = r * e0 := by simp
  have ht_ub2 : 5 * t ≤ r * r := by
    calc 5 * t ≤ 5 * (r * e0) := Nat.mul_le_mul_left 5 ht_ub
      _ = r * (5 * e0) := by ring
      _ ≤ r * r := Nat.mul_le_mul_left r h5e0
  have ht1_eq : (t - 1) + 2 = t + 1 := by omega
  have ht1_lt : (t - 1) + 2 ≤ 2 ^ (2 * Lv) := by
    rw [ht1_eq]
    have h1 : r + 2 < 2 ^ Lv := lt_two_pow_Lfn r
    have h2 : (r + 2) * (r + 2) < 2 ^ Lv * 2 ^ Lv := Nat.mul_lt_mul'' h1 h1
    rw [← pow_add, show Lv + Lv = 2 * Lv by omega] at h2
    nlinarith
  have hpt_ub : p (t - 1) < Lv * r ^ 2 := by
    have h := p_upper_bound (t - 1) (2 * Lv) (by omega) ht1_lt
    rw [ht1_eq] at h
    have h4 : 4 * (t + 1) ≤ r ^ 2 := by nlinarith
    calc p (t - 1) < 2 * (2 * Lv) * (t + 1) := h
      _ = Lv * (4 * (t + 1)) := by ring
      _ ≤ Lv * r ^ 2 := Nat.mul_le_mul_left Lv h4
  set I := 7 * r / 8
  set m := I / 8
  have hm9 : 9 ≤ m := by omega
  have hpm_ge : 2 ^ (Lv - 3) ≤ p m := by
    have h3m : 3 * m ≤ p m := three_mul_le_p hm9
    have hpow : 2 ^ (Lv - 1) ≤ r + 2 := two_pow_pred_Lfn_le r
    have hpow4 : 4 * 2 ^ (Lv - 3) = 2 ^ (Lv - 1) := by
      have : Lv - 1 = (Lv - 3) + 2 := by omega
      rw [this, pow_add]; ring
    omega
  have hIm_ge : 3 * r ≤ 4 * (I + 1 - m) := by omega
  have hpI_lb : 3 * (Lv - 3) * r ≤ 8 * p I := by
    have hprim := p_lower_primorial m I (by omega)
    have h2pow : 2 ^ ((Lv - 3) * (I + 1 - m)) ≤ 2 ^ (2 * p I) := by
      calc 2 ^ ((Lv - 3) * (I + 1 - m))
          = (2 ^ (Lv - 3)) ^ (I + 1 - m) := by rw [pow_mul]
        _ ≤ p m ^ (I + 1 - m) := Nat.pow_le_pow_left hpm_ge _
        _ ≤ 4 ^ p I := hprim
        _ = (2 ^ 2) ^ p I := by norm_num
        _ = 2 ^ (2 * p I) := by rw [← pow_mul]
    have hexp : (Lv - 3) * (I + 1 - m) ≤ 2 * p I :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow
    calc 3 * (Lv - 3) * r = (Lv - 3) * (3 * r) := by ring
      _ ≤ (Lv - 3) * (4 * (I + 1 - m)) := Nat.mul_le_mul_left _ hIm_ge
      _ = 4 * ((Lv - 3) * (I + 1 - m)) := by ring
      _ ≤ 4 * (2 * p I) := Nat.mul_le_mul_left 4 hexp
      _ = 8 * p I := by ring
  have hpI_sq : Lv * r ^ 2 < p I ^ 2 := by
    have h9 : 64 * Lv < 9 * (Lv - 3) ^ 2 := by
      have h1 : (Lv - 3) + 3 = Lv := by omega
      nlinarith
    have h64 : 64 * (Lv * r ^ 2) < 64 * p I ^ 2 := by
      calc 64 * (Lv * r ^ 2) = (64 * Lv) * r ^ 2 := by ring
        _ < (9 * (Lv - 3) ^ 2) * r ^ 2 := Nat.mul_lt_mul_of_pos_right h9 (by positivity)
        _ = (3 * (Lv - 3) * r) ^ 2 := by ring
        _ ≤ (8 * p I) ^ 2 := Nat.pow_le_pow_left hpI_lb 2
        _ = 64 * p I ^ 2 := by ring
    omega
  apply L_eq_nextExps_of_zero_merge es ht_pos
  intro i hi u v hv hvu huv
  left
  have hu2 : 2 ≤ u := le_trans hv hvu
  by_cases hiI : I ≤ i
  · calc p (t - 1) < Lv * r ^ 2 := hpt_ub
      _ < p I ^ 2 := hpI_sq
      _ ≤ p i ^ 2 := Nat.pow_le_pow_left (p_mono hiI) 2
      _ ≤ p i ^ u := Nat.pow_le_pow_right (p_pos i) hu2
  · push Not at hiI
    have hi_lt_r : i < r := by omega
    have hq_lb : p (r - 1 - i) ≤ (nextExps es).getD i 0 + 1 := by
      have h := (nextExps_getD_bounds_aux es hpos).1 i hi_lt_r
      change p (r - 1 - i) - 1 ≤ (nextExps es).getD i 0 at h
      have := p_pos (r - 1 - i)
      omega
    have hri_ge : 2 * (r - 1 - i) + 1 ≤ p (r - 1 - i) :=
      two_mul_add_one_le_p (by omega)
    have h4u2 : r ≤ 4 * u ^ 2 := by
      have hu_sq : (nextExps es).getD i 0 + 1 ≤ u ^ 2 := by
        rw [sq]; exact le_trans huv (Nat.mul_le_mul_left u hvu)
      omega
    have hu_ge : 3 * Lv ≤ u := by
      have h36 : 36 * Lv ^ 2 < 2 ^ (Lv - 1) - 2 := two_pow_gt_36_sq hLv15
      have hpow : 2 ^ (Lv - 1) ≤ r + 2 := two_pow_pred_Lfn_le r
      by_contra hlt; push Not at hlt
      have hsq_le : u ^ 2 ≤ (3 * Lv) ^ 2 := Nat.pow_le_pow_left hlt.le 2
      have h4sq : 4 * (3 * Lv) ^ 2 = 36 * Lv ^ 2 := by ring
      omega
    have h2u : Lv * r ^ 2 < 2 ^ u := by
      have hL1 : Lv < 2 ^ Lv := two_pow_gt_self Lv
      have hr2 : r < 2 ^ Lv := lt_of_lt_of_le (by omega : r < r + 2) (lt_two_pow_Lfn r).le
      have hr2_sq : r ^ 2 < (2 ^ Lv) ^ 2 := Nat.pow_lt_pow_left hr2 (by omega)
      have hmul : Lv * r ^ 2 < 2 ^ Lv * (2 ^ Lv) ^ 2 := Nat.mul_lt_mul'' hL1 hr2_sq
      have h3L : 2 ^ Lv * (2 ^ Lv) ^ 2 = 2 ^ (3 * Lv) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [h3L] at hmul
      exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hu_ge)
    calc p (t - 1) < Lv * r ^ 2 := hpt_ub
      _ < 2 ^ u := h2u
      _ ≤ p i ^ u := Nat.pow_le_pow_left (p_two_le i) u

/-- Cutoff lower bound on `(nextExps es).sum`:
For any antitone `es`, if `K = es.sum / (2 * es.getD 0 0)`, then `K * es.sum ≤ (nextExps es).sum`. -/
lemma nextExps_sum_ge_cutoff (es : List ℕ)
    (hanti : ∀ i j, i ≤ j → j < es.length → es.getD j 0 ≤ es.getD i 0)
    (he0 : 0 < es.getD 0 0) :
    (es.sum / (2 * es.getD 0 0)) * es.sum ≤ (nextExps es).sum := by
  set r := es.length
  set e0 := es.getD 0 0
  set rn := es.sum
  set K := rn / (2 * e0)
  have hsum_eq : rn = ∑ j ∈ Finset.range r, es.getD j 0 := list_sum_eq_finset_sum es
  have hsum_le : rn ≤ r * e0 := by
    rw [hsum_eq]
    calc ∑ j ∈ Finset.range r, es.getD j 0
        ≤ ∑ _j ∈ Finset.range r, e0 := Finset.sum_le_sum (fun j hj =>
            hanti 0 j (Nat.zero_le j) (Finset.mem_range.mp hj))
      _ = r * e0 := by simp
  have h2Ke0 : 2 * (K * e0) ≤ rn := by
    have h := Nat.div_mul_le_self rn (2 * e0)
    change K * (2 * e0) ≤ rn at h
    linarith
  have hKr : K ≤ r := by
    by_contra hgt; push Not at hgt
    have : r * e0 < K * e0 := Nat.mul_lt_mul_of_pos_right hgt he0
    nlinarith
  have hsplit : Finset.range r = Finset.range K ∪ Finset.Ico K r := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K r) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hhead_le : ∑ j ∈ Finset.range K, es.getD j 0 ≤ K * e0 := by
    calc ∑ j ∈ Finset.range K, es.getD j 0
        ≤ ∑ _j ∈ Finset.range K, e0 := Finset.sum_le_sum (fun j hj =>
            hanti 0 j (Nat.zero_le j) (lt_of_lt_of_le (Finset.mem_range.mp hj) hKr))
      _ = K * e0 := by simp
  have htail_ge : rn ≤ 2 * ∑ j ∈ Finset.Ico K r, es.getD j 0 := by
    rw [hsplit, Finset.sum_union hdisj] at hsum_eq
    omega
  rw [nextExps_sum, hsplit, Finset.sum_union hdisj]
  calc K * rn
      ≤ K * (2 * ∑ j ∈ Finset.Ico K r, es.getD j 0) := Nat.mul_le_mul_left K htail_ge
    _ = ∑ j ∈ Finset.Ico K r, es.getD j 0 * (2 * K) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ∑ j ∈ Finset.Ico K r, es.getD j 0 * (p j - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hKj : K ≤ j := (Finset.mem_Ico.mp hj).1
        exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left 2 hKj) (two_mul_le_p_sub_one j))
    _ ≤ (∑ j ∈ Finset.range K, es.getD j 0 * (p j - 1)) +
        (∑ j ∈ Finset.Ico K r, es.getD j 0 * (p j - 1)) := Nat.le_add_left _ _

/-- The 3-line induction invariant propagates from `es` to `nextExps es`. -/
lemma inv_step {es : List ℕ}
    (hpos : ∀ j < es.length, 0 < es.getD j 0)
    (hanti : ∀ i j, i ≤ j → j < es.length → es.getD j 0 ≤ es.getD i 0)
    (hr : 16384 ≤ es.length)
    (h5e0 : 5 * es.getD 0 0 ≤ es.length)
    (hrn : 12 * Lfn es.length * es.length ≤ es.sum) :
    16384 ≤ (nextExps es).length ∧
    5 * (nextExps es).getD 0 0 ≤ (nextExps es).length ∧
    12 * Lfn (nextExps es).length * (nextExps es).length ≤ (nextExps es).sum := by
  set r := es.length
  set e0 := es.getD 0 0
  set rn := es.sum
  set Lv := Lfn r
  have hLv15 : 15 ≤ Lv := Lfn_ge_15 hr
  have hlen_next : (nextExps es).length = rn := nextExps_length es
  have hrn_ge : 16384 ≤ rn := by nlinarith
  have he0_next : (nextExps es).getD 0 0 = p (r - 1) - 1 :=
    nextExps_head_eq (List.ne_nil_of_length_pos (by omega)) (hpos (r - 1) (by omega))
  have hp_r_ub : p (r - 1) < 2 * Lv * (r + 1) := by
    have h1 : (r - 1) + 2 ≤ 2 ^ Lv := by
      have hlt := lt_two_pow_Lfn r
      change r + 2 < 2 ^ Lv at hlt
      omega
    have h2 := p_upper_bound (r - 1) Lv (by omega) h1
    simpa [show r - 1 + 2 = r + 1 by omega] using h2
  have h5e0_next : 5 * (nextExps es).getD 0 0 ≤ rn := by
    rw [he0_next]
    have h1 : 5 * (p (r - 1) - 1) ≤ 5 * (2 * Lv * (r + 1)) := by omega
    have h2 : 5 * (2 * Lv * (r + 1)) ≤ 12 * Lv * r := by nlinarith
    omega
  have hrn_ub : rn ≤ r * e0 := by
    rw [show rn = ∑ j ∈ Finset.range r, es.getD j 0 from list_sum_eq_finset_sum es]
    calc ∑ j ∈ Finset.range r, es.getD j 0
        ≤ ∑ _j ∈ Finset.range r, e0 := Finset.sum_le_sum (fun j hj =>
            hanti 0 j (Nat.zero_le j) (Finset.mem_range.mp hj))
      _ = r * e0 := by simp
  have hLrn : Lfn rn ≤ 2 * Lv := by
    unfold Lfn
    have hlt : rn + 2 < 2 ^ (2 * Lv) := by
      have h1 : r + 2 < 2 ^ Lv := lt_two_pow_Lfn r
      have h2 : (r + 2) * (r + 2) < 2 ^ Lv * 2 ^ Lv := Nat.mul_lt_mul'' h1 h1
      rw [← pow_add, show Lv + Lv = 2 * Lv by omega] at h2
      nlinarith
    have hlog : Nat.log 2 (rn + 2) < 2 * Lv := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
    omega
  have he0_pos : 0 < e0 := hpos 0 (by omega)
  have hK_ge : 30 * Lv ≤ rn / (2 * e0) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 30 * Lv * (2 * e0) = 12 * Lv * (5 * e0) := by ring
      _ ≤ 12 * Lv * r := Nat.mul_le_mul_left _ h5e0
      _ ≤ rn := hrn
  have hsum_next : 12 * Lfn rn * rn ≤ (nextExps es).sum := by
    have hcut := nextExps_sum_ge_cutoff es hanti he0_pos
    calc 12 * Lfn rn * rn
        ≤ 12 * (2 * Lv) * rn := Nat.mul_le_mul_right rn (Nat.mul_le_mul_left 12 hLrn)
      _ ≤ 30 * Lv * rn := by nlinarith
      _ ≤ (rn / (2 * e0)) * rn := Nat.mul_le_mul_right rn hK_ge
      _ ≤ (nextExps es).sum := hcut
  rw [hlen_next]
  exact ⟨hrn_ge, h5e0_next, hsum_next⟩

/-! ## Section 7: Final assembly for all `n ≥ 2` -/

noncomputable def esSeq : ℕ → List ℕ
  | 0 => es4
  | k + 1 => nextExps (esSeq k)

lemma esSeq_zero : esSeq 0 = es4 := rfl
lemma esSeq_one : esSeq 1 = es5 := nextExps_es4
lemma esSeq_two : esSeq 2 = es6 := by rw [esSeq, esSeq_one]; exact nextExps_es5
lemma esSeq_three : esSeq 3 = es7 := by rw [esSeq, esSeq_two]; exact nextExps_es6
lemma esSeq_four : esSeq 4 = nextExps es7 := by rw [esSeq, esSeq_three]
lemma esSeq_five : esSeq 5 = nextExps (nextExps es7) := by rw [esSeq, esSeq_four]

lemma esSeq_pos (k : ℕ) : ∀ j < (esSeq k).length, 0 < (esSeq k).getD j 0 := by
  cases k with
  | zero => decide
  | succ m => exact nextExps_all_pos (esSeq m)

lemma esSeq_antitone (k : ℕ) : ∀ i j, i ≤ j → j < (esSeq k).length →
    (esSeq k).getD j 0 ≤ (esSeq k).getD i 0 := by
  cases k with
  | zero =>
    intro i j hij hj
    rw [esSeq_zero] at hj ⊢
    have hj4 : j < 4 := by simpa [es4] using hj
    have hdec : ∀ a < 4, ∀ b < 4, a ≤ b → es4.getD b 0 ≤ es4.getD a 0 := by decide
    exact hdec i (by omega) j hj4 hij
  | succ m => exact fun i j hij hj => nextExps_antitone (esSeq m) hij hj

lemma esSeq_inv (k : ℕ) (hk : 5 ≤ k) :
    16384 ≤ (esSeq k).length ∧
    5 * (esSeq k).getD 0 0 ≤ (esSeq k).length ∧
    12 * Lfn (esSeq k).length * (esSeq k).length ≤ (esSeq k).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, esSeq_five]
    have hlen9 : (nextExps (nextExps es7)).length = 23866 := by
      rw [nextExps_length, es8_sum]
    have he09 : (nextExps (nextExps es7)).getD 0 0 = 4348 := by
      have hne : nextExps es7 ≠ [] := List.ne_nil_of_length_pos (by rw [nextExps_length, es7_sum]; omega)
      have hlen8 : (nextExps es7).length = 594 := by rw [nextExps_length, es7_sum]
      rw [nextExps_head_eq hne (nextExps_all_pos es7 _ (by omega)), hlen8,
          show 594 - 1 = 593 by rfl, p_593]
    have hL23866 : Lfn 23866 = 15 := by decide
    rw [hlen9, he09, hL23866]
    exact ⟨by omega, by omega, le_trans (by decide : 12 * 15 * 23866 ≤ 5682100) es9_sum_ge⟩
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by omega, esSeq]
    exact inv_step (esSeq_pos (m + 5)) (esSeq_antitone (m + 5)) ih.1 ih.2.1 ih.2.2

lemma L_esSeq (k : ℕ) : L (prodPrimes (esSeq k)) = prodPrimes (esSeq (k + 1)) := by
  match k with
  | 0 => rw [esSeq_zero, esSeq_one]; exact L_es4
  | 1 => rw [esSeq_one, esSeq_two]; exact L_es5
  | 2 => rw [esSeq_two, esSeq_three]; exact L_es6
  | 3 => rw [esSeq_three, esSeq_four]; exact L_es7
  | 4 => rw [esSeq_four, esSeq_five]; exact L_es8
  | m + 5 =>
    have hinv := esSeq_inv (m + 5) (by omega)
    rw [esSeq]
    exact zero_merge_of_inv (esSeq_pos (m + 5)) (esSeq_antitone (m + 5)) hinv.1 hinv.2.1

lemma prodPrimes_esSeq_dvd (k : ℕ) : prodPrimes (esSeq k) ∣ prodPrimes (esSeq (k + 1)) := by
  cases k with
  | zero =>
    rw [esSeq_zero, esSeq_one]
    apply prodPrimes_dvd_prodPrimes (by decide) (by decide)
  | succ m =>
    rw [esSeq, esSeq]
    exact prodPrimes_nextExps_dvd (esSeq m) (esSeq_pos m)

lemma a_eq_prodPrimes_esSeq (k : ℕ) : a (k + 4) = prodPrimes (esSeq k) := by
  induction k with
  | zero => rw [zero_add, a_four, esSeq_zero, prodPrimes_es4]
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by omega,
        a_succ_eq_L_of_dvd (n := m + 4) (by omega) (by rw [ih]; exact prodPrimes_pos _)
          (by rw [ih, L_esSeq]; exact prodPrimes_esSeq_dvd m),
        ih, L_esSeq]

end OMA.A076964Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a076964.main := by
  refine ⟨OMA.A076964Proof.a_two, ?_⟩
  intro n hn
  match n with
  | 0 | 1 => omega
  | 2 => rw [OMA.A076964Proof.a_three, OMA.A076964Proof.a_two]; exact OMA.A076964Proof.L_9.symm
  | 3 => rw [OMA.A076964Proof.a_four, OMA.A076964Proof.a_three]; exact OMA.A076964Proof.L_36.symm
  | k + 4 =>
    have h1 := OMA.A076964Proof.a_eq_prodPrimes_esSeq k
    have h2 := OMA.A076964Proof.a_eq_prodPrimes_esSeq (k + 1)
    rw [show k + 1 + 4 = k + 4 + 1 by omega] at h2
    rw [h2, h1]
    exact (OMA.A076964Proof.L_esSeq k).symm
