import OMAStatements.S_oeis_a127823

/-!
# Proof of OEIS A127823 (Postnikov-Sagan 2-adic valuation of weighted Catalan numbers)

We prove `padicValNat 2 (a n) = padicValNat 2 (catalan n)` for all `n` by formalizing
the Postnikov-Sagan finite-difference induction on shifted weighted Catalan numbers:

1. For any weight sequence `b : ℕ → ℕ`, the shifted path-weight function `wShift b k m h`
   satisfies a first-hit-of-zero decomposition, which restricts at even lengths and height `0`
   to the shifted weighted Catalan recurrence
   `wCat b (n + 1) k = b k * ∑ i ∈ range (n + 1), wCat b i (k + 1) * wCat b (n - i) k`.
2. For any integer weight sequence `b : ℕ → ℤ` with every `b k` odd and
   `2 ^ (r + 1) ∣ fwdDiff r b k` for all `r ≥ 1`, strong induction on `n` proves that
   for every `k` and every `r ≥ 1`:
   - `2 ^ xi n ∣ wCat b n k` and `¬ (2 ^ (xi n + 1) ∣ wCat b n k)`,
   - `2 ^ (xi n + r + 1) ∣ fwdDiff r (wCat b n) k`,
   where `xi n = s2 (n + 1) - 1` and `s2` is the binary digit sum.
3. Applying this theorem both to `b k = (2 * k + 1) ^ 2` (which gives `a n`) and to the
   constant sequence `b k = 1` (which gives `catalan n`) yields
   `padicValNat 2 (a n) = xi n = padicValNat 2 (catalan n)`.
-/

namespace OMA.A127823Proof

open OMA.S_oeis_a127823

/-! ## Section 1: Shifted path weights and weighted Catalan recurrence -/

/-- Shifted version of `w` where an up-step at height `h` carries weight `b (k + h)`. -/
def wShift (b : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, h =>
      b (k + h) * wShift b k m (h + 1) + (if h = 0 then 0 else wShift b k m (h - 1))

lemma w_eq_wShift (m h : ℕ) : w m h = wShift (fun j => (2 * j + 1) ^ 2) 0 m h := by
  induction m generalizing h with
  | zero => simp [w, wShift]
  | succ m ih =>
      simp only [w, wShift, zero_add]
      rw [ih (h + 1)]
      split_ifs with hh
      · simp
      · rw [ih (h - 1)]

lemma wShift_parity (b : ℕ → ℕ) (k m h : ℕ) (hpar : m % 2 ≠ h % 2) :
    wShift b k m h = 0 := by
  induction m generalizing h with
  | zero =>
      have hh : h ≠ 0 := by omega
      simp [wShift, hh]
  | succ m ih =>
      simp only [wShift]
      have h1 : wShift b k m (h + 1) = 0 := ih (h + 1) (by omega)
      rw [h1, mul_zero, zero_add]
      split_ifs with hh
      · rfl
      · exact ih (h - 1) (by omega)

lemma wShift_first_hit (b : ℕ → ℕ) (k m h : ℕ) :
    wShift b k (m + 1) (h + 1) =
      ∑ t ∈ Finset.range (m + 1), wShift b (k + 1) t h * wShift b k (m - t) 0 := by
  induction m generalizing h with
  | zero =>
      simp [wShift]
  | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      cases h with
      | zero =>
          conv_lhs => unfold wShift
          simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self]
          rw [ih 1, Finset.mul_sum]
          have h0 : wShift b (k + 1) 0 0 = 1 := by simp [wShift]
          rw [h0, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [wShift, add_zero, ↓reduceIte, zero_add]
          ring
      | succ h' =>
          have h1 : k + (h' + 1 + 1) = k + 1 + (h' + 1) := by omega
          conv_lhs => unfold wShift
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (h' + 2), ih h', Finset.mul_sum, ← Finset.sum_add_distrib]
          have h0 : wShift b (k + 1) 0 (h' + 1) = 0 := by simp [wShift]
          rw [h0, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [wShift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [h1]
          ring

lemma sum_range_two_mul_add_one_of_odd_zero {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (hodd : ∀ j, f (2 * j + 1) = 0) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n + 1), f t = ∑ i ∈ Finset.range (n + 1), f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd n, add_zero]
      rw [Finset.sum_range_succ (fun i => f (2 * i)) (n + 1)]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]

lemma wShift_even_zero_succ (b : ℕ → ℕ) (k n : ℕ) :
    wShift b k (2 * (n + 1)) 0 =
      b k * ∑ i ∈ Finset.range (n + 1),
        wShift b (k + 1) (2 * i) 0 * wShift b k (2 * (n - i)) 0 := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  conv_lhs => unfold wShift
  simp only [add_zero, ↓reduceIte]
  rw [wShift_first_hit b k (2 * n) 0]
  congr 1
  rw [sum_range_two_mul_add_one_of_odd_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * n - 2 * i = 2 * (n - i) by omega]
  · intro j
    rw [wShift_parity b (k + 1) (2 * j + 1) 0 (by omega), zero_mul]

/-- Shifted weighted Catalan numbers over `ℤ`. -/
def wCat (b : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => b k * ∑ i : Fin (n + 1), wCat b i.1 (k + 1) * wCat b (n - i.1) k

lemma wCat_zero (b : ℕ → ℤ) (k : ℕ) : wCat b 0 k = 1 := by simp [wCat]

lemma wCat_succ (b : ℕ → ℤ) (n k : ℕ) :
    wCat b (n + 1) k =
      b k * ∑ i ∈ Finset.range (n + 1), wCat b i (k + 1) * wCat b (n - i) k := by
  simp only [wCat]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => wCat b i (k + 1) * wCat b (n - i) k) (n + 1)

lemma wCat_eq_wShift (b : ℕ → ℕ) :
    ∀ n k, wCat (fun j => (b j : ℤ)) n k = (wShift b k (2 * n) 0 : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero => simp [wCat, wShift]
      | succ n =>
          rw [wCat_succ, wShift_even_zero_succ]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih i (by omega) (k + 1), ih (n - i) (by omega) k]

lemma wCat_one_eq_catalan : ∀ n k, wCat (fun _ => 1) n k = (catalan n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero => simp [wCat, catalan_zero]
      | succ n =>
          rw [wCat_succ, one_mul, catalan_succ',
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) n]
          push_cast
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih i (by omega) (k + 1), ih (n - i) (by omega) k]

/-! ## Section 2: Iterated forward differences and discrete Leibniz rule -/

/-- The `r`-th forward difference operator on `ℕ → ℤ`. -/
def fwdDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, k => f k
  | r + 1, f, k => fwdDiff r f (k + 1) - fwdDiff r f k

lemma fwdDiff_zero (f : ℕ → ℤ) (k : ℕ) : fwdDiff 0 f k = f k := rfl

lemma fwdDiff_succ (r : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    fwdDiff (r + 1) f k = fwdDiff r f (k + 1) - fwdDiff r f k := rfl

lemma fwdDiff_add (r : ℕ) (f g : ℕ → ℤ) (k : ℕ) :
    fwdDiff r (fun j => f j + g j) k = fwdDiff r f k + fwdDiff r g k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
      simp only [fwdDiff, ih]
      ring

lemma fwdDiff_const_mul (r : ℕ) (c : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    fwdDiff r (fun j => c * f j) k = c * fwdDiff r f k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
      simp only [fwdDiff, ih]
      ring

lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (F : ι → ℕ → ℤ) (k : ℕ) :
    fwdDiff r (fun j => ∑ i ∈ s, F i j) k = ∑ i ∈ s, fwdDiff r (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      clear F
      induction r generalizing k with
      | zero => simp [fwdDiff]
      | succ r ih => simp [fwdDiff, ih]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [fwdDiff_add, ih]

lemma fwdDiff_const (r : ℕ) (hr : 1 ≤ r) (c : ℤ) (k : ℕ) :
    fwdDiff r (fun _ => c) k = 0 := by
  cases r with
  | zero => omega
  | succ r =>
      clear hr
      induction r generalizing k with
      | zero => simp [fwdDiff]
      | succ r ih =>
          rw [fwdDiff_succ, ih (k + 1), ih k, sub_self]

lemma fwdDiff_shift (r : ℕ) (f : ℕ → ℤ) (d k : ℕ) :
    fwdDiff r (fun j => f (j + d)) k = fwdDiff r f (k + d) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
      simp only [fwdDiff, ih, Nat.add_right_comm]

lemma fwdDiff_succ_right (r : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    fwdDiff (r + 1) f k = fwdDiff r (fwdDiff 1 f) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
      rw [fwdDiff_succ (r + 1) f k, ih (k + 1), ih k, ← fwdDiff_succ]

lemma fwdDiff_add_order (a b : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    fwdDiff a (fwdDiff b f) k = fwdDiff (a + b) f k := by
  induction a generalizing k with
  | zero => simp [fwdDiff]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [fwdDiff, ih]

lemma sub_eq_sum_fwdDiff_one (f : ℕ → ℤ) (k d : ℕ) :
    f (k + d) - f k = ∑ t ∈ Finset.range d, fwdDiff 1 f (k + t) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [fwdDiff, ← Nat.add_assoc]
      ring

lemma fwdDiff_mul (r : ℕ) (f g : ℕ → ℤ) (k : ℕ) :
    fwdDiff r (fun j => f j * g j) k =
      ∑ p ∈ Finset.range (r + 1),
        (r.choose p : ℤ) * fwdDiff p f k * fwdDiff (r - p) g (k + p) := by
  induction r generalizing f g k with
  | zero => simp [fwdDiff]
  | succ r ih =>
      rw [fwdDiff_succ_right]
      have h1 : fwdDiff 1 (fun j => f j * g j) =
          fun j => f j * fwdDiff 1 g j + fwdDiff 1 f j * g (j + 1) := by
        funext j
        simp only [fwdDiff]
        ring
      rw [h1, fwdDiff_add, ih f (fwdDiff 1 g) k, ih (fwdDiff 1 f) (fun j => g (j + 1)) k]
      have hterm1 : ∀ p ∈ Finset.range (r + 1),
          (r.choose p : ℤ) * fwdDiff p f k * fwdDiff (r - p) (fwdDiff 1 g) (k + p) =
            (r.choose p : ℤ) * fwdDiff p f k * fwdDiff (r + 1 - p) g (k + p) := by
        intro p hp
        rw [Finset.mem_range] at hp
        rw [fwdDiff_add_order, show r - p + 1 = r + 1 - p by omega]
      have hterm2 : ∀ p ∈ Finset.range (r + 1),
          (r.choose p : ℤ) * fwdDiff p (fwdDiff 1 f) k *
              fwdDiff (r - p) (fun j => g (j + 1)) (k + p) =
            (r.choose p : ℤ) * fwdDiff (p + 1) f k * fwdDiff (r - p) g (k + (p + 1)) := by
        intro p _
        rw [fwdDiff_add_order, fwdDiff_shift, Nat.add_assoc]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2]
      rw [Finset.sum_range_succ' (fun p => (r.choose p : ℤ) * fwdDiff p f k *
          fwdDiff (r + 1 - p) g (k + p)) r]
      rw [Finset.sum_range_succ (fun p => (r.choose p : ℤ) * fwdDiff (p + 1) f k *
          fwdDiff (r - p) g (k + (p + 1))) r]
      rw [Finset.sum_range_succ' (fun p => ((r + 1).choose p : ℤ) * fwdDiff p f k *
          fwdDiff (r + 1 - p) g (k + p)) (r + 1)]
      rw [Finset.sum_range_succ (fun p => ((r + 1).choose (p + 1) : ℤ) * fwdDiff (p + 1) f k *
          fwdDiff (r + 1 - (p + 1)) g (k + (p + 1))) r]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      have hmid :
          (∑ p ∈ Finset.range r, (r.choose (p + 1) : ℤ) * fwdDiff (p + 1) f k *
              fwdDiff (r - p) g (k + (p + 1))) +
          (∑ p ∈ Finset.range r, (r.choose p : ℤ) * fwdDiff (p + 1) f k *
              fwdDiff (r - p) g (k + (p + 1))) =
          ∑ p ∈ Finset.range r, ((r + 1).choose (p + 1) : ℤ) * fwdDiff (p + 1) f k *
              fwdDiff (r - p) g (k + (p + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      linear_combination hmid

/-! ## Section 3: Binary digit sum and carry-free decomposition counts -/

/-- Binary digit sum of `n`. -/
def s2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + s2 ((n + 1) / 2)

/-- Expected 2-adic valuation of the `n`-th Catalan number: `s2 (n + 1) - 1`. -/
def xi (n : ℕ) : ℕ := s2 (n + 1) - 1

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_two_mul (m : ℕ) : s2 (2 * m) = s2 m := by
  cases m with
  | zero => simp [s2_zero]
  | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      conv_lhs => unfold s2
      have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hmod, hdiv, zero_add]

lemma s2_two_mul_add_one (m : ℕ) : s2 (2 * m + 1) = s2 m + 1 := by
  conv_lhs => unfold s2
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, add_comm]

lemma s2_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ s2 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · rw [s2_two_mul]
        exact ih q (by omega) (by omega)
      · rw [s2_two_mul_add_one]
        omega

lemma s2_succ_le (m : ℕ) : s2 (m + 1) ≤ s2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · rw [s2_two_mul_add_one, s2_two_mul]
      · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, s2_two_mul, s2_two_mul_add_one]
        have h := ih q (by omega)
        omega

lemma s2_add_le : ∀ a b : ℕ, s2 (a + b) ≤ s2 a + s2 b := by
  intro a b
  have h : ∀ S a b, a + b = S → s2 (a + b) ≤ s2 a + s2 b := by
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
        intro a b hab
        rcases Nat.even_or_odd' a with ⟨qa, rfl | rfl⟩ <;>
          rcases Nat.even_or_odd' b with ⟨qb, rfl | rfl⟩
        · rw [show 2 * qa + 2 * qb = 2 * (qa + qb) by omega,
            s2_two_mul, s2_two_mul, s2_two_mul]
          cases h0 : qa + qb with
          | zero => simp [s2_zero]
          | succ t =>
              rw [← h0]
              exact ih (t + 1) (by omega) qa qb h0
        · rw [show 2 * qa + (2 * qb + 1) = 2 * (qa + qb) + 1 by omega,
            s2_two_mul_add_one, s2_two_mul, s2_two_mul_add_one]
          have hsub := ih (qa + qb) (by omega) qa qb rfl
          omega
        · rw [show 2 * qa + 1 + 2 * qb = 2 * (qa + qb) + 1 by omega,
            s2_two_mul_add_one, s2_two_mul_add_one, s2_two_mul]
          have hsub := ih (qa + qb) (by omega) qa qb rfl
          omega
        · rw [show 2 * qa + 1 + (2 * qb + 1) = 2 * (qa + qb + 1) by omega,
            s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one]
          have h1 := s2_succ_le (qa + qb)
          have h2 := ih (qa + qb) (by omega) qa qb rfl
          omega
  exact h (a + b) a b rfl

lemma s2_add_lt_of_odd_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    s2 (a + b) < s2 a + s2 b := by
  have ha' : a = 2 * (a / 2) + 1 := by omega
  have hb' : b = 2 * (b / 2) + 1 := by omega
  rw [ha', hb', show 2 * (a / 2) + 1 + (2 * (b / 2) + 1) = 2 * (a / 2 + b / 2 + 1) by omega,
    s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one]
  have h1 := s2_succ_le (a / 2 + b / 2)
  have h2 := s2_add_le (a / 2) (b / 2)
  omega

/-- All `A ≤ M` with carry-free binary addition `A + (M - A) = M`. -/
def carryFreeAll (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun A => s2 A + s2 (M - A) = s2 M)

/-- Strictly smaller proper carry-free summands `1 ≤ A < M / 2`. -/
def carryFreeHalf (M : ℕ) : Finset ℕ :=
  (Finset.Ico 1 M).filter (fun A => 2 * A < M ∧ s2 A + s2 (M - A) = s2 M)

lemma card_carryFreeAll (M : ℕ) : (carryFreeAll M).card = 2 ^ s2 M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
      rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
      · cases m with
        | zero =>
            have h0 : carryFreeAll 0 = {0} := by
              ext A
              simp only [carryFreeAll, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
              constructor
              · intro h; omega
              · rintro rfl; simp [s2_zero]
            rw [h0]
            simp [s2_zero]
        | succ m =>
            have hEq : carryFreeAll (2 * (m + 1)) = (carryFreeAll (m + 1)).image (2 * ·) := by
              ext A
              simp only [carryFreeAll, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
              constructor
              · rintro ⟨hA, hs⟩
                have hEven : A % 2 = 0 := by
                  by_contra hne
                  have hoddA : A % 2 = 1 := by omega
                  have hoddB : (2 * (m + 1) - A) % 2 = 1 := by omega
                  have hlt := s2_add_lt_of_odd_odd hoddA hoddB
                  rw [Nat.add_sub_of_le (by omega)] at hlt
                  omega
                refine ⟨A / 2, ⟨by omega, ?_⟩, by omega⟩
                have hAeq : A = 2 * (A / 2) := by omega
                have hBeq : 2 * (m + 1) - A = 2 * (m + 1 - A / 2) := by omega
                rw [hBeq, hAeq, s2_two_mul, s2_two_mul, s2_two_mul] at hs
                simpa [show 2 * (A / 2) / 2 = A / 2 by omega] using hs
              · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
                refine ⟨by omega, ?_⟩
                rw [show 2 * (m + 1) - 2 * a = 2 * (m + 1 - a) by omega,
                  s2_two_mul, s2_two_mul, s2_two_mul]
                exact hs
            rw [hEq, Finset.card_image_of_injective _ (fun x y hxy => by omega),
              ih (m + 1) (by omega), s2_two_mul]
      · have hEq : carryFreeAll (2 * m + 1) =
            (carryFreeAll m).image (2 * ·) ∪ (carryFreeAll m).image (fun a => 2 * a + 1) := by
          ext A
          simp only [carryFreeAll, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨hA, hs⟩
            rcases Nat.even_or_odd' A with ⟨a, rfl | rfl⟩
            · left
              refine ⟨a, ⟨by omega, ?_⟩, rfl⟩
              rw [show 2 * m + 1 - 2 * a = 2 * (m - a) + 1 by omega,
                s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one] at hs
              omega
            · right
              refine ⟨a, ⟨by omega, ?_⟩, rfl⟩
              rw [show 2 * m + 1 - (2 * a + 1) = 2 * (m - a) by omega,
                s2_two_mul_add_one, s2_two_mul, s2_two_mul_add_one] at hs
              omega
          · rintro (⟨a, ⟨ha, hs⟩, rfl⟩ | ⟨a, ⟨ha, hs⟩, rfl⟩)
            · refine ⟨by omega, ?_⟩
              rw [show 2 * m + 1 - 2 * a = 2 * (m - a) + 1 by omega,
                s2_two_mul, s2_two_mul_add_one, s2_two_mul_add_one]
              omega
            · refine ⟨by omega, ?_⟩
              rw [show 2 * m + 1 - (2 * a + 1) = 2 * (m - a) by omega,
                s2_two_mul_add_one, s2_two_mul, s2_two_mul_add_one]
              omega
        have hdisj : Disjoint ((carryFreeAll m).image (2 * ·))
            ((carryFreeAll m).image (fun a => 2 * a + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩
          rcases hx2 with ⟨b, _, hab⟩
          omega
        rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun x y hxy => by omega),
          Finset.card_image_of_injective _ (fun x y hxy => by omega),
          ih m (by omega), s2_two_mul_add_one, pow_succ, mul_two]

lemma two_mul_card_carryFreeHalf (M : ℕ) (hM : 1 ≤ M) :
    2 * (carryFreeHalf M).card + 2 = 2 ^ s2 M := by
  let P : Finset ℕ := (Finset.Ico 1 M).filter (fun A => s2 A + s2 (M - A) = s2 M)
  have hQ : carryFreeAll M = P ∪ {0, M} := by
    ext A
    simp only [carryFreeAll, P, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hs⟩
      by_cases h0 : A = 0
      · right; left; exact h0
      · by_cases hAM : A = M
        · right; right; exact hAM
        · left; exact ⟨⟨by omega, by omega⟩, hs⟩
    · rintro (⟨⟨_, hA⟩, hs⟩ | rfl | rfl)
      · exact ⟨by omega, hs⟩
      · simp [s2_zero]
      · simp [s2_zero]
  have hQdisj : Disjoint P {0, M} := by
    rw [Finset.disjoint_left]
    intro A hA h0M
    simp only [P, Finset.mem_filter, Finset.mem_Ico] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0M
    omega
  have hPcard : P.card + 2 = 2 ^ s2 M := by
    have h := card_carryFreeAll M
    rw [hQ, Finset.card_union_of_disjoint hQdisj, Finset.card_pair (by omega : (0 : ℕ) ≠ M)] at h
    exact h
  have hPsplit : P = carryFreeHalf M ∪ (carryFreeHalf M).image (fun A => M - A) := by
    ext A
    simp only [P, carryFreeHalf, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hs⟩
      have hne : 2 * A ≠ M := by
        intro heq
        have hs' : s2 A + s2 A = s2 A := by
          rw [← heq, show 2 * A - A = A by omega, s2_two_mul] at hs
          exact hs
        have hpos := s2_pos h1
        omega
      by_cases hlt : 2 * A < M
      · left; exact ⟨⟨h1, h2⟩, hlt, hs⟩
      · right
        refine ⟨M - A, ⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
        rw [show M - (M - A) = A by omega, add_comm]
        exact hs
    · rintro (⟨h12, _, hs⟩ | ⟨B, ⟨⟨h1, h2⟩, _, hs⟩, rfl⟩)
      · exact ⟨h12, hs⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show M - (M - B) = B by omega, add_comm]
        exact hs
  have hPdisj : Disjoint (carryFreeHalf M) ((carryFreeHalf M).image (fun A => M - A)) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    simp only [carryFreeHalf, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hA1 hA2
    rcases hA2 with ⟨B, ⟨⟨_, _⟩, hB, _⟩, rfl⟩
    omega
  have hInj : Set.InjOn (fun A => M - A) (carryFreeHalf M : Set ℕ) := by
    intro A hA B hB hEq
    simp only [Finset.mem_coe, carryFreeHalf, Finset.mem_filter, Finset.mem_Ico] at hA hB
    dsimp only at hEq
    omega
  rw [hPsplit, Finset.card_union_of_disjoint hPdisj, Finset.card_image_of_injOn hInj,
    ← two_mul] at hPcard
  exact hPcard

lemma card_carryFreeHalf_odd {M : ℕ} (hM : 1 ≤ M) (hs : 2 ≤ s2 M) :
    (carryFreeHalf M).card % 2 = 1 := by
  have h := two_mul_card_carryFreeHalf M hM
  have hpow : 2 ^ s2 M = 4 * 2 ^ (s2 M - 2) := by
    conv_lhs => rw [show s2 M = (s2 M - 2) + 2 by omega]
    rw [pow_add]
    ring
  omega

lemma card_carryFreeHalf_zero {M : ℕ} (hM : 1 ≤ M) (hs : s2 M = 1) :
    (carryFreeHalf M).card = 0 := by
  have h := two_mul_card_carryFreeHalf M hM
  rw [hs] at h
  omega

/-! ## Section 4: Pairing decomposition of convolution sums and 2-adic helpers -/

lemma sum_range_pair (F : ℕ → ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), F i (n - i) =
      (∑ i ∈ Finset.range ((n + 1) / 2), (F i (n - i) + F (n - i) i)) +
      (if n % 2 = 0 then F (n / 2) (n / 2) else 0) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hmod : (2 * m) % 2 = 0 := by omega
    have hhalf : (2 * m) / 2 = m := by omega
    rw [hdiv, hmod, if_pos rfl, hhalf, Finset.sum_add_distrib]
    rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hupper : ∑ j ∈ Finset.range m, F (m + 1 + j) (2 * m - (m + 1 + j)) =
        ∑ i ∈ Finset.range m, F (2 * m - i) i := by
      rw [← Finset.sum_range_reflect (fun i => F (2 * m - i) i) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      congr 1 <;> omega
    rw [hupper, show 2 * m - m = m by omega]
    ring
  · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [hdiv, if_neg hmod, add_zero, Finset.sum_add_distrib]
    rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
    have hupper : ∑ j ∈ Finset.range (m + 1), F (m + 1 + j) (2 * m + 1 - (m + 1 + j)) =
        ∑ i ∈ Finset.range (m + 1), F (2 * m + 1 - i) i := by
      rw [← Finset.sum_range_reflect (fun i => F (2 * m + 1 - i) i) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      congr 1 <;> omega
    rw [hupper]

lemma pow_two_dvd_mono {a b : ℕ} (hab : a ≤ b) {x : ℤ} (h : (2 : ℤ) ^ b ∣ x) :
    (2 : ℤ) ^ a ∣ x :=
  dvd_trans (pow_dvd_pow (2 : ℤ) hab) h

lemma pow_two_mul_dvd {a b : ℕ} {x y : ℤ}
    (hx : (2 : ℤ) ^ a ∣ x) (hy : (2 : ℤ) ^ b ∣ y) :
    (2 : ℤ) ^ (a + b) ∣ x * y := by
  rw [pow_add]
  exact mul_dvd_mul hx hy

lemma dvd_pow_sub_of_exact {e : ℕ} {x : ℤ}
    (h1 : (2 : ℤ) ^ e ∣ x) (h2 : ¬ (2 : ℤ) ^ (e + 1) ∣ x) :
    (2 : ℤ) ^ (e + 1) ∣ x - (2 : ℤ) ^ e := by
  rcases h1 with ⟨q, rfl⟩
  rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exfalso
    apply h2
    exact ⟨t, by rw [pow_succ]; ring⟩
  · exact ⟨t, by rw [pow_succ]; ring⟩

lemma not_dvd_succ_of_dvd_sub {e : ℕ} {x : ℤ}
    (h : (2 : ℤ) ^ (e + 1) ∣ x - (2 : ℤ) ^ e) :
    ¬ (2 : ℤ) ^ (e + 1) ∣ x := by
  intro hx
  have hd : (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ e := by
    have := dvd_sub hx h
    simpa using this
  have hle := Int.le_of_dvd (by positivity) hd
  have hlt : (2 : ℤ) ^ e < (2 : ℤ) ^ (e + 1) := by
    rw [pow_succ]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
    linarith
  linarith

lemma not_dvd_two_mul_of_not_dvd {x y : ℤ} (hx : ¬ ((2 : ℤ) ∣ x)) (hy : ¬ ((2 : ℤ) ∣ y)) :
    ¬ ((2 : ℤ) ∣ x * y) := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact absurd ⟨a, by ring⟩ hx
  · rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact absurd ⟨b, by ring⟩ hy
    · rintro ⟨c, hc⟩
      have hlin : 2 * (2 * a * b + a + b - c) + 1 = 0 := by linarith
      omega

lemma exact_mul_odd {e : ℕ} {b x : ℤ}
    (hb : ¬ ((2 : ℤ) ∣ b)) (h1 : (2 : ℤ) ^ e ∣ x) (h2 : ¬ (2 : ℤ) ^ (e + 1) ∣ x) :
    (2 : ℤ) ^ e ∣ b * x ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ b * x := by
  refine ⟨dvd_mul_of_dvd_right h1 b, ?_⟩
  rcases h1 with ⟨q, rfl⟩
  have hq : ¬ ((2 : ℤ) ∣ q) := by
    rintro ⟨t, rfl⟩
    apply h2
    exact ⟨t, by rw [pow_succ]; ring⟩
  rintro ⟨t, ht⟩
  have hbq : (2 : ℤ) ∣ b * q := by
    refine ⟨t, ?_⟩
    have hpos : (2 : ℤ) ^ e ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [pow_succ] at ht
    linarith
  exact not_dvd_two_mul_of_not_dvd hb hq hbq

lemma exact_mul_exact {a b : ℕ} {x y : ℤ}
    (hx1 : (2 : ℤ) ^ a ∣ x) (hx2 : ¬ (2 : ℤ) ^ (a + 1) ∣ x)
    (hy1 : (2 : ℤ) ^ b ∣ y) (hy2 : ¬ (2 : ℤ) ^ (b + 1) ∣ y) :
    (2 : ℤ) ^ (a + b) ∣ x * y ∧ ¬ (2 : ℤ) ^ (a + b + 1) ∣ x * y := by
  refine ⟨pow_two_mul_dvd hx1 hy1, ?_⟩
  rcases hx1 with ⟨p, rfl⟩
  rcases hy1 with ⟨q, rfl⟩
  have hp : ¬ ((2 : ℤ) ∣ p) := by
    rintro ⟨t, rfl⟩
    exact hx2 ⟨t, by rw [pow_succ]; ring⟩
  have hq : ¬ ((2 : ℤ) ∣ q) := by
    rintro ⟨t, rfl⟩
    exact hy2 ⟨t, by rw [pow_succ]; ring⟩
  rintro ⟨t, ht⟩
  have hpq : (2 : ℤ) ∣ p * q := by
    refine ⟨t, ?_⟩
    have hpos : (2 : ℤ) ^ (a + b) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [pow_succ, pow_add] at ht
    rw [pow_add]
    linear_combination ht
  exact not_dvd_two_mul_of_not_dvd hp hq hpq

lemma paired_boundary_dvd {f g : ℕ → ℤ} {ef eg e r' : ℕ} (k : ℕ)
    (he : e ≤ ef + eg + 1)
    (hf0 : ∀ j, (2 : ℤ) ^ ef ∣ f j)
    (hf1 : ∀ j, (2 : ℤ) ^ (ef + 2) ∣ fwdDiff 1 f j)
    (hgr : ∀ j, (2 : ℤ) ^ (eg + (r' + 1) + 1) ∣ fwdDiff (r' + 1) g j)
    (hgr1 : ∀ j, (2 : ℤ) ^ (eg + (r' + 2) + 1) ∣ fwdDiff (r' + 2) g j) :
    (2 : ℤ) ^ (e + (r' + 1) + 1) ∣
      f (k + 1) * fwdDiff (r' + 1) g k +
        fwdDiff (r' + 1) g (k + 1) * f (k + (r' + 1)) := by
  have hid :
      f (k + 1) * fwdDiff (r' + 1) g k + fwdDiff (r' + 1) g (k + 1) * f (k + (r' + 1)) =
        2 * f (k + 1) * fwdDiff (r' + 1) g k +
        f (k + 1) * fwdDiff (r' + 2) g k +
        (f ((k + 1) + r') - f (k + 1)) * fwdDiff (r' + 1) g (k + 1) := by
    rw [show (k + 1) + r' = k + (r' + 1) by omega, fwdDiff_succ (r' + 1) g k]
    ring
  rw [hid]
  have h1 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ 2 * f (k + 1) * fwdDiff (r' + 1) g k := by
    have ha := pow_two_mul_dvd (a := 1) (b := ef) (dvd_refl (2 : ℤ)) (hf0 (k + 1))
    have hb := pow_two_mul_dvd ha (hgr k)
    exact pow_two_dvd_mono (by omega) hb
  have h2 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ f (k + 1) * fwdDiff (r' + 2) g k := by
    have hb := pow_two_mul_dvd (hf0 (k + 1)) (hgr1 k)
    exact pow_two_dvd_mono (by omega) hb
  have h3 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣
      (f ((k + 1) + r') - f (k + 1)) * fwdDiff (r' + 1) g (k + 1) := by
    have hdiff : (2 : ℤ) ^ (ef + 2) ∣ f ((k + 1) + r') - f (k + 1) := by
      rw [sub_eq_sum_fwdDiff_one]
      exact Finset.dvd_sum fun t _ => hf1 (k + 1 + t)
    have hb := pow_two_mul_dvd hdiff (hgr (k + 1))
    exact pow_two_dvd_mono (by omega) hb
  exact dvd_add (dvd_add h1 h2) h3

lemma paired_fwdDiff_dvd {f g : ℕ → ℤ} {ef eg e r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (he : e ≤ ef + eg + 1)
    (hf0 : ∀ j, (2 : ℤ) ^ ef ∣ f j)
    (hg0 : ∀ j, (2 : ℤ) ^ eg ∣ g j)
    (hfd : ∀ s ≥ 1, ∀ j, (2 : ℤ) ^ (ef + s + 1) ∣ fwdDiff s f j)
    (hgd : ∀ s ≥ 1, ∀ j, (2 : ℤ) ^ (eg + s + 1) ∣ fwdDiff s g j) :
    (2 : ℤ) ^ (e + r + 1) ∣
      fwdDiff r (fun t => f (t + 1) * g t + g (t + 1) * f t) k := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [fwdDiff_add, fwdDiff_mul, fwdDiff_mul]
  let T1 : ℕ → ℤ := fun q =>
    ((r' + 1).choose q : ℤ) * fwdDiff q f (k + 1) * fwdDiff (r' + 1 - q) g (k + q)
  let T2 : ℕ → ℤ := fun q =>
    ((r' + 1).choose q : ℤ) * fwdDiff q g (k + 1) * fwdDiff (r' + 1 - q) f (k + q)
  have hsum1 :
      ∑ q ∈ Finset.range (r' + 1 + 1),
        ((r' + 1).choose q : ℤ) * fwdDiff q (fun t => f (t + 1)) k *
          fwdDiff (r' + 1 - q) g (k + q) =
      T1 0 + (∑ q ∈ Finset.range r', T1 (q + 1)) + T1 (r' + 1) := by
    have hsh : ∀ q ∈ Finset.range (r' + 1 + 1),
        ((r' + 1).choose q : ℤ) * fwdDiff q (fun t => f (t + 1)) k *
          fwdDiff (r' + 1 - q) g (k + q) = T1 q := by
      intro q _
      simp only [T1, fwdDiff_shift]
    rw [Finset.sum_congr rfl hsh, Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have hsum2 :
      ∑ q ∈ Finset.range (r' + 1 + 1),
        ((r' + 1).choose q : ℤ) * fwdDiff q (fun t => g (t + 1)) k *
          fwdDiff (r' + 1 - q) f (k + q) =
      T2 0 + (∑ q ∈ Finset.range r', T2 (q + 1)) + T2 (r' + 1) := by
    have hsh : ∀ q ∈ Finset.range (r' + 1 + 1),
        ((r' + 1).choose q : ℤ) * fwdDiff q (fun t => g (t + 1)) k *
          fwdDiff (r' + 1 - q) f (k + q) = T2 q := by
      intro q _
      simp only [T2, fwdDiff_shift]
    rw [Finset.sum_congr rfl hsh, Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  rw [hsum1, hsum2]
  have hrearr :
      (T1 0 + (∑ q ∈ Finset.range r', T1 (q + 1)) + T1 (r' + 1)) +
      (T2 0 + (∑ q ∈ Finset.range r', T2 (q + 1)) + T2 (r' + 1)) =
      (T1 0 + T2 (r' + 1)) + (T2 0 + T1 (r' + 1)) +
      (∑ q ∈ Finset.range r', T1 (q + 1)) + (∑ q ∈ Finset.range r', T2 (q + 1)) := by ring
  rw [hrearr]
  have hB1 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ T1 0 + T2 (r' + 1) := by
    simp only [T1, T2, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      fwdDiff_zero, Nat.cast_one, one_mul, add_zero]
    exact paired_boundary_dvd k he hf0 (hfd 1 (by omega)) (hgd (r' + 1) (by omega))
      (hgd (r' + 2) (by omega))
  have hB2 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ T2 0 + T1 (r' + 1) := by
    simp only [T1, T2, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      fwdDiff_zero, Nat.cast_one, one_mul, add_zero]
    exact paired_boundary_dvd k (by omega) hg0 (hgd 1 (by omega)) (hfd (r' + 1) (by omega))
      (hfd (r' + 2) (by omega))
  have hI1 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ ∑ q ∈ Finset.range r', T1 (q + 1) := by
    refine Finset.dvd_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    simp only [T1]
    have hprod := pow_two_mul_dvd
      (hfd (q + 1) (by omega) (k + 1))
      (hgd (r' + 1 - (q + 1)) (by omega) (k + (q + 1)))
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (pow_two_dvd_mono (by omega) hprod) _
  have hI2 : (2 : ℤ) ^ (e + (r' + 1) + 1) ∣ ∑ q ∈ Finset.range r', T2 (q + 1) := by
    refine Finset.dvd_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    simp only [T2]
    have hprod := pow_two_mul_dvd
      (hgd (q + 1) (by omega) (k + 1))
      (hfd (r' + 1 - (q + 1)) (by omega) (k + (q + 1)))
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (pow_two_dvd_mono (by omega) hprod) _
  exact dvd_add (dvd_add (dvd_add hB1 hB2) hI1) hI2

lemma diag_fwdDiff_dvd {f : ℕ → ℤ} {e r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hf0 : ∀ j, (2 : ℤ) ^ e ∣ f j)
    (hfd : ∀ s ≥ 1, ∀ j, (2 : ℤ) ^ (e + s + 1) ∣ fwdDiff s f j) :
    (2 : ℤ) ^ (e + r + 1) ∣ fwdDiff r (fun t => f (t + 1) * f t) k := by
  rw [fwdDiff_mul]
  refine Finset.dvd_sum fun q hq => ?_
  rw [Finset.mem_range] at hq
  rw [fwdDiff_shift, mul_assoc]
  refine dvd_mul_of_dvd_right ?_ _
  by_cases hq0 : q = 0
  · subst hq0
    simp only [fwdDiff_zero, Nat.sub_zero, add_zero]
    exact pow_two_dvd_mono (by omega) (pow_two_mul_dvd (hf0 (k + 1)) (hfd r hr k))
  · by_cases hqr : q = r
    · subst hqr
      simp only [Nat.sub_self, fwdDiff_zero]
      exact pow_two_dvd_mono (by omega) (pow_two_mul_dvd (hfd q hr (k + 1)) (hf0 (k + q)))
    · have hprod := pow_two_mul_dvd
        (hfd q (by omega) (k + 1))
        (hfd (r - q) (by omega) (k + q))
      exact pow_two_dvd_mono (by omega) hprod

/-! ## Section 5: Postnikov-Sagan 2-adic valuation theorem -/

theorem postnikov_sagan (b : ℕ → ℤ)
    (hb_odd : ∀ k, ¬ ((2 : ℤ) ∣ b k))
    (hb_diff : ∀ r ≥ 1, ∀ k, (2 : ℤ) ^ (r + 1) ∣ fwdDiff r b k) :
    ∀ n : ℕ,
      (∀ k, (2 : ℤ) ^ xi n ∣ wCat b n k ∧ ¬ ((2 : ℤ) ^ (xi n + 1) ∣ wCat b n k)) ∧
      (∀ r ≥ 1, ∀ k, (2 : ℤ) ^ (xi n + r + 1) ∣ fwdDiff r (wCat b n) k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      cases N with
      | zero =>
          have hxi0 : xi 0 = 0 := by
            have h1 : s2 1 = 1 := by simpa [s2_zero] using s2_two_mul_add_one 0
            simp [xi, h1]
          refine ⟨fun k => ?_, fun r hr k => ?_⟩
          · rw [hxi0, wCat_zero]
            refine ⟨by simp, ?_⟩
            norm_num
          · have h0 : wCat b 0 = fun _ => 1 := funext (wCat_zero b)
            rw [h0, fwdDiff_const r hr]
            exact dvd_zero _
      | succ n =>
          let e := xi (n + 1)
          have he_def : e = s2 (n + 2) - 1 := rfl
          let S : ℕ → ℤ := fun k =>
            ∑ i ∈ Finset.range (n + 1), wCat b i (k + 1) * wCat b (n - i) k
          have hxi_pair : ∀ i ≤ n, e ≤ xi i + xi (n - i) + 1 := by
            intro i hi
            have hle := s2_add_le (i + 1) (n - i + 1)
            rw [show i + 1 + (n - i + 1) = n + 2 by omega] at hle
            have hp1 := s2_pos (show 1 ≤ i + 1 by omega)
            have hp2 := s2_pos (show 1 ≤ n - i + 1 by omega)
            have hp3 := s2_pos (show 1 ≤ n + 2 by omega)
            rw [he_def]
            dsimp only [xi]
            omega
          -- Part 1: exact 2-adic valuation of S k
          have hS0 : ∀ k, (2 : ℤ) ^ e ∣ S k ∧ ¬ ((2 : ℤ) ^ (e + 1) ∣ S k) := by
            intro k
            let P : ℕ → ℤ := fun i =>
              wCat b i (k + 1) * wCat b (n - i) k + wCat b (n - i) (k + 1) * wCat b i k
            let Mterm : ℤ :=
              if n % 2 = 0 then wCat b (n / 2) (k + 1) * wCat b (n / 2) k else 0
            have hSsplit : S k = (∑ i ∈ Finset.range ((n + 1) / 2), P i) + Mterm := by
              dsimp only [S, P, Mterm]
              exact sum_range_pair (fun i j => wCat b i (k + 1) * wCat b j k) n
            have hP_id : ∀ i,
                P i = 2 * (wCat b i k * wCat b (n - i) k) +
                  (fwdDiff 1 (wCat b i) k * wCat b (n - i) k +
                    fwdDiff 1 (wCat b (n - i)) k * wCat b i k) := by
              intro i
              simp only [P, fwdDiff]
              ring
            have hP_tail : ∀ i ≤ n,
                (2 : ℤ) ^ (e + 1) ∣
                  fwdDiff 1 (wCat b i) k * wCat b (n - i) k +
                  fwdDiff 1 (wCat b (n - i)) k * wCat b i k := by
              intro i hi
              have h1 := pow_two_mul_dvd
                ((ih i (by omega)).2 1 (by omega) k)
                ((ih (n - i) (by omega)).1 k).1
              have h2 := pow_two_mul_dvd
                ((ih (n - i) (by omega)).2 1 (by omega) k)
                ((ih i (by omega)).1 k).1
              have hle := hxi_pair i hi
              exact dvd_add (pow_two_dvd_mono (by omega) h1) (pow_two_dvd_mono (by omega) h2)
            have hP_dvd_e : ∀ i ∈ Finset.range ((n + 1) / 2), (2 : ℤ) ^ e ∣ P i := by
              intro i hi
              rw [Finset.mem_range] at hi
              rw [hP_id i]
              have hle := hxi_pair i (by omega)
              have hmain := pow_two_mul_dvd (dvd_refl ((2 : ℤ) ^ 1))
                (pow_two_mul_dvd ((ih i (by omega)).1 k).1 ((ih (n - i) (by omega)).1 k).1)
              rw [pow_one] at hmain
              exact dvd_add (pow_two_dvd_mono (by omega) hmain)
                (pow_two_dvd_mono (by omega) (hP_tail i (by omega)))
            have hP_good : ∀ i ∈ Finset.range ((n + 1) / 2),
                s2 (i + 1) + s2 (n - i + 1) = s2 (n + 2) →
                (2 : ℤ) ^ (e + 1) ∣ P i - (2 : ℤ) ^ e := by
              intro i hi hcf
              rw [Finset.mem_range] at hi
              have hp1 := s2_pos (show 1 ≤ i + 1 by omega)
              have hp2 := s2_pos (show 1 ≤ n - i + 1 by omega)
              have he_eq : e = 1 + (xi i + xi (n - i)) := by
                rw [he_def]
                dsimp only [xi]
                omega
              have hprod := exact_mul_exact
                ((ih i (by omega)).1 k).1 ((ih i (by omega)).1 k).2
                ((ih (n - i) (by omega)).1 k).1 ((ih (n - i) (by omega)).1 k).2
              have h2prod1 : (2 : ℤ) ^ e ∣ 2 * (wCat b i k * wCat b (n - i) k) := by
                rw [he_eq, pow_add, pow_one]
                exact mul_dvd_mul_left 2 hprod.1
              have h2prod2 : ¬ (2 : ℤ) ^ (e + 1) ∣ 2 * (wCat b i k * wCat b (n - i) k) := by
                rintro ⟨t, ht⟩
                apply hprod.2
                refine ⟨t, ?_⟩
                have ht' : 2 * (wCat b i k * wCat b (n - i) k) =
                    2 * ((2 : ℤ) ^ (xi i + xi (n - i) + 1) * t) := by
                  rw [he_eq, show 1 + (xi i + xi (n - i)) + 1 = 1 + (xi i + xi (n - i) + 1) by omega,
                    pow_add, pow_one, mul_assoc] at ht
                  exact ht
                linarith
              have hmain := dvd_pow_sub_of_exact h2prod1 h2prod2
              have htail := hP_tail i (by omega)
              have hsub : P i - (2 : ℤ) ^ e =
                  (2 * (wCat b i k * wCat b (n - i) k) - (2 : ℤ) ^ e) +
                  (fwdDiff 1 (wCat b i) k * wCat b (n - i) k +
                    fwdDiff 1 (wCat b (n - i)) k * wCat b i k) := by
                rw [hP_id i]
                ring
              rw [hsub]
              exact dvd_add hmain htail
            have hP_bad : ∀ i ∈ Finset.range ((n + 1) / 2),
                s2 (i + 1) + s2 (n - i + 1) ≠ s2 (n + 2) →
                (2 : ℤ) ^ (e + 1) ∣ P i := by
              intro i hi hne
              rw [Finset.mem_range] at hi
              have hle := s2_add_le (i + 1) (n - i + 1)
              rw [show i + 1 + (n - i + 1) = n + 2 by omega] at hle
              have hp1 := s2_pos (show 1 ≤ i + 1 by omega)
              have hp2 := s2_pos (show 1 ≤ n - i + 1 by omega)
              have hge : e + 1 ≤ 1 + (xi i + xi (n - i)) := by
                rw [he_def]
                dsimp only [xi]
                omega
              rw [hP_id i]
              have hmain := pow_two_mul_dvd (dvd_refl ((2 : ℤ) ^ 1))
                (pow_two_mul_dvd ((ih i (by omega)).1 k).1 ((ih (n - i) (by omega)).1 k).1)
              rw [pow_one] at hmain
              exact dvd_add (pow_two_dvd_mono hge hmain) (hP_tail i (by omega))
            have hM_dvd_e : (2 : ℤ) ^ e ∣ Mterm := by
              dsimp only [Mterm]
              split_ifs with hev
              · have hxi_m : xi (n / 2) = e := by
                  rw [he_def]
                  dsimp only [xi]
                  rw [show n + 2 = 2 * (n / 2 + 1) by omega, s2_two_mul]
                have h1 := ((ih (n / 2) (by omega)).1 (k + 1)).1
                have h2 := ((ih (n / 2) (by omega)).1 k).1
                rw [hxi_m] at h1 h2
                exact pow_two_dvd_mono (by omega) (pow_two_mul_dvd h1 h2)
              · exact dvd_zero _
            have hS_dvd_e : (2 : ℤ) ^ e ∣ S k := by
              rw [hSsplit]
              exact dvd_add (Finset.dvd_sum hP_dvd_e) hM_dvd_e
            refine ⟨hS_dvd_e, ?_⟩
            -- Split on s2 (n + 2) = 1 (e = 0) vs s2 (n + 2) ≥ 2 (e ≥ 1)
            have hs_pos := s2_pos (show 1 ≤ n + 2 by omega)
            by_cases hs1 : s2 (n + 2) = 1
            · have he0 : e = 0 := by rw [he_def]; omega
              have hnev : n % 2 = 0 := by
                by_contra hodd
                have hq : n + 2 = 2 * ((n + 1) / 2) + 1 := by omega
                have hqpos : 1 ≤ (n + 1) / 2 := by omega
                have h1 := s2_pos hqpos
                rw [hq, s2_two_mul_add_one] at hs1
                omega
              have hno_good : ∀ i ∈ Finset.range ((n + 1) / 2),
                  s2 (i + 1) + s2 (n - i + 1) ≠ s2 (n + 2) := by
                intro i hi hcf
                rw [Finset.mem_range] at hi
                have hmem : i + 1 ∈ carryFreeHalf (n + 2) := by
                  simp only [carryFreeHalf, Finset.mem_filter, Finset.mem_Ico]
                  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
                  rw [show n + 2 - (i + 1) = n - i + 1 by omega]
                  exact hcf
                have hc0 := card_carryFreeHalf_zero (show 1 ≤ n + 2 by omega) hs1
                exact absurd hmem (by rw [Finset.card_eq_zero.mp hc0]; simp)
              have hsum_dvd : (2 : ℤ) ^ (e + 1) ∣ ∑ i ∈ Finset.range ((n + 1) / 2), P i :=
                Finset.dvd_sum fun i hi => hP_bad i hi (hno_good i hi)
              have hM_exact : ¬ (2 : ℤ) ^ (e + 1) ∣ Mterm := by
                dsimp only [Mterm]
                rw [if_pos hnev]
                have hxi_m : xi (n / 2) = 0 := by
                  dsimp only [xi]
                  rw [show n + 2 = 2 * (n / 2 + 1) by omega, s2_two_mul] at hs1
                  omega
                have h1 := ((ih (n / 2) (by omega)).1 (k + 1)).2
                have h2 := ((ih (n / 2) (by omega)).1 k).2
                rw [hxi_m, zero_add, pow_one] at h1 h2
                rw [he0, zero_add, pow_one]
                exact not_dvd_two_mul_of_not_dvd h1 h2
              intro hdvd
              rw [hSsplit] at hdvd
              have hMdvd : (2 : ℤ) ^ (e + 1) ∣ Mterm := by
                have := dvd_sub hdvd hsum_dvd
                simpa using this
              exact hM_exact hMdvd
            · have hs2 : 2 ≤ s2 (n + 2) := by omega
              have he1 : 1 ≤ e := by rw [he_def]; omega
              have hM_dvd : (2 : ℤ) ^ (e + 1) ∣ Mterm := by
                dsimp only [Mterm]
                split_ifs with hev
                · have hxi_m : xi (n / 2) = e := by
                    rw [he_def]
                    dsimp only [xi]
                    rw [show n + 2 = 2 * (n / 2 + 1) by omega, s2_two_mul]
                  have h1 := ((ih (n / 2) (by omega)).1 (k + 1)).1
                  have h2 := ((ih (n / 2) (by omega)).1 k).1
                  rw [hxi_m] at h1 h2
                  exact pow_two_dvd_mono (by omega) (pow_two_mul_dvd h1 h2)
                · exact dvd_zero _
              let good := (Finset.range ((n + 1) / 2)).filter
                (fun i => s2 (i + 1) + s2 (n - i + 1) = s2 (n + 2))
              let bad := (Finset.range ((n + 1) / 2)).filter
                (fun i => s2 (i + 1) + s2 (n - i + 1) ≠ s2 (n + 2))
              have hgood_eq : carryFreeHalf (n + 2) = good.image (· + 1) := by
                ext A
                simp only [carryFreeHalf, good, Finset.mem_filter, Finset.mem_Ico,
                  Finset.mem_image, Finset.mem_range]
                constructor
                · rintro ⟨⟨h1, h2⟩, hlt, hs⟩
                  refine ⟨A - 1, ⟨by omega, ?_⟩, by omega⟩
                  rw [show A - 1 + 1 = A by omega, show n - (A - 1) + 1 = n + 2 - A by omega]
                  exact hs
                · rintro ⟨i, ⟨hi, hs⟩, rfl⟩
                  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
                  rw [show n + 2 - (i + 1) = n - i + 1 by omega]
                  exact hs
              have hgood_odd : good.card % 2 = 1 := by
                have h := card_carryFreeHalf_odd (show 1 ≤ n + 2 by omega) hs2
                rw [hgood_eq, Finset.card_image_of_injective _ (fun x y hxy => by omega)] at h
                exact h
              have hsplit_sum : ∑ i ∈ Finset.range ((n + 1) / 2), P i =
                  (∑ i ∈ good, P i) + (∑ i ∈ bad, P i) := by
                dsimp only [good, bad]
                exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hbad_dvd : (2 : ℤ) ^ (e + 1) ∣ ∑ i ∈ bad, P i := by
                refine Finset.dvd_sum fun i hi => ?_
                simp only [bad, Finset.mem_filter] at hi
                exact hP_bad i hi.1 hi.2
              have hgood_sub : (2 : ℤ) ^ (e + 1) ∣ (∑ i ∈ good, P i) - (2 : ℤ) ^ e := by
                have h1 : (2 : ℤ) ^ (e + 1) ∣ ∑ i ∈ good, (P i - (2 : ℤ) ^ e) := by
                  refine Finset.dvd_sum fun i hi => ?_
                  simp only [good, Finset.mem_filter] at hi
                  exact hP_good i hi.1 hi.2
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
                have h2 : (2 : ℤ) ^ (e + 1) ∣ ((good.card : ℤ) - 1) * (2 : ℤ) ^ e := by
                  refine ⟨((good.card / 2 : ℕ) : ℤ), ?_⟩
                  have hc : (good.card : ℤ) = 2 * ((good.card / 2 : ℕ) : ℤ) + 1 := by omega
                  rw [hc, pow_succ]
                  ring
                have hEq : (∑ i ∈ good, P i) - (2 : ℤ) ^ e =
                    ((∑ i ∈ good, P i) - (good.card : ℤ) * (2 : ℤ) ^ e) +
                    ((good.card : ℤ) - 1) * (2 : ℤ) ^ e := by ring
                rw [hEq]
                exact dvd_add h1 h2
              have hS_sub : (2 : ℤ) ^ (e + 1) ∣ S k - (2 : ℤ) ^ e := by
                rw [hSsplit, hsplit_sum]
                have hEq : (∑ i ∈ good, P i) + (∑ i ∈ bad, P i) + Mterm - (2 : ℤ) ^ e =
                    ((∑ i ∈ good, P i) - (2 : ℤ) ^ e) + (∑ i ∈ bad, P i) + Mterm := by ring
                rw [hEq]
                exact dvd_add (dvd_add hgood_sub hbad_dvd) hM_dvd
              exact not_dvd_succ_of_dvd_sub hS_sub
          -- Part 2: higher forward differences of S
          have hSr : ∀ r ≥ 1, ∀ k, (2 : ℤ) ^ (e + r + 1) ∣ fwdDiff r S k := by
            intro r hr k
            have hSfun : S = fun j =>
                (∑ i ∈ Finset.range ((n + 1) / 2),
                  (wCat b i (j + 1) * wCat b (n - i) j +
                    wCat b (n - i) (j + 1) * wCat b i j)) +
                (if n % 2 = 0 then wCat b (n / 2) (j + 1) * wCat b (n / 2) j else 0) := by
              funext j
              exact sum_range_pair (fun i l => wCat b i (j + 1) * wCat b l j) n
            rw [hSfun, fwdDiff_add, fwdDiff_sum]
            refine dvd_add ?_ ?_
            · refine Finset.dvd_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              exact paired_fwdDiff_dvd hr k (hxi_pair i (by omega))
                (fun j => ((ih i (by omega)).1 j).1)
                (fun j => ((ih (n - i) (by omega)).1 j).1)
                (ih i (by omega)).2
                (ih (n - i) (by omega)).2
            · split_ifs with hev
              · have hxi_m : xi (n / 2) = e := by
                  rw [he_def]
                  dsimp only [xi]
                  rw [show n + 2 = 2 * (n / 2 + 1) by omega, s2_two_mul]
                refine diag_fwdDiff_dvd hr k ?_ ?_
                · intro j
                  rw [← hxi_m]
                  exact ((ih (n / 2) (by omega)).1 j).1
                · intro s hs j
                  rw [← hxi_m]
                  exact (ih (n / 2) (by omega)).2 s hs j
              · rw [fwdDiff_const r hr]
                exact dvd_zero _
          -- Combine b * S for wCat b (n + 1)
          have hwCat_eq : wCat b (n + 1) = fun k => b k * S k := by
            funext k
            exact wCat_succ b n k
          refine ⟨fun k => ?_, fun r hr k => ?_⟩
          · rw [hwCat_eq]
            exact exact_mul_odd (hb_odd k) (hS0 k).1 (hS0 k).2
          · rw [hwCat_eq, fwdDiff_mul]
            refine Finset.dvd_sum fun p hp => ?_
            rw [Finset.mem_range] at hp
            rw [mul_assoc]
            refine dvd_mul_of_dvd_right ?_ _
            by_cases hp0 : p = 0
            · subst hp0
              simp only [fwdDiff_zero, Nat.sub_zero, add_zero]
              exact dvd_mul_of_dvd_right (hSr r hr k) _
            · by_cases hpr : p = r
              · subst hpr
                simp only [Nat.sub_self, fwdDiff_zero]
                exact pow_two_dvd_mono (by omega)
                  (pow_two_mul_dvd (hb_diff p hr k) (hS0 (k + p)).1)
              · exact pow_two_dvd_mono (by omega)
                  (pow_two_mul_dvd (hb_diff p (by omega) k) (hSr (r - p) (by omega) (k + p)))

/-! ## Section 6: Specialization to Morse weights and ordinary Catalan numbers -/

def bMorse (j : ℕ) : ℤ := (2 * (j : ℤ) + 1) ^ 2

lemma bMorse_odd (k : ℕ) : ¬ ((2 : ℤ) ∣ bMorse k) := by
  rintro ⟨t, ht⟩
  dsimp only [bMorse] at ht
  have h : (2 * (k : ℤ) + 1) ^ 2 = 2 * (2 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) + 1 := by ring
  omega

lemma fwdDiff_bMorse_one (k : ℕ) : fwdDiff 1 bMorse k = 8 * ((k : ℤ) + 1) := by
  simp only [fwdDiff, bMorse]
  push_cast
  ring

lemma fwdDiff_bMorse_two (k : ℕ) : fwdDiff 2 bMorse k = 8 := by
  rw [fwdDiff_succ, fwdDiff_bMorse_one, fwdDiff_bMorse_one]
  push_cast
  ring

lemma fwdDiff_bMorse_dvd (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    (2 : ℤ) ^ (r + 1) ∣ fwdDiff r bMorse k := by
  rcases r with _ | _ | r'
  · omega
  · rw [fwdDiff_bMorse_one]
    exact ⟨2 * ((k : ℤ) + 1), by ring⟩
  · cases r' with
    | zero =>
        rw [fwdDiff_bMorse_two]
        exact ⟨1, by ring⟩
    | succ r'' =>
        have hEq : fwdDiff (r'' + 3) bMorse k = fwdDiff (r'' + 1) (fwdDiff 2 bMorse) k := by
          rw [fwdDiff_add_order]
        have hconst : fwdDiff 2 bMorse = fun _ => 8 := funext fwdDiff_bMorse_two
        rw [hEq, hconst, fwdDiff_const (r'' + 1) (by omega)]
        exact dvd_zero _

lemma padicValNat_two_eq_of_int_exact {m e : ℕ}
    (h1 : (2 : ℤ) ^ e ∣ (m : ℤ)) (h2 : ¬ ((2 : ℤ) ^ (e + 1) ∣ (m : ℤ))) :
    padicValNat 2 m = e := by
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    exact h2 (dvd_zero _)
  have hn1 : 2 ^ e ∣ m := by
    rw [← Int.ofNat_dvd]
    simpa using h1
  have hn2 : ¬ (2 ^ (e + 1) ∣ m) := by
    intro hd
    apply h2
    have hd' : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hd
    simpa using hd'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle1 : e ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp hn1
  have hle2 : ¬ (e + 1 ≤ padicValNat 2 m) := fun h => hn2 ((padicValNat_dvd_iff_le hm0).mpr h)
  omega

theorem main_proof : ∀ n : ℕ, padicValNat 2 (a n) = padicValNat 2 (catalan n) := by
  intro n
  have hMorse := (postnikov_sagan bMorse bMorse_odd fwdDiff_bMorse_dvd n).1 0
  have hOne := (postnikov_sagan (fun _ => 1)
    (fun _ => by norm_num)
    (fun r hr k => by rw [fwdDiff_const r hr]; exact dvd_zero _) n).1 0
  have ha_eq : wCat bMorse n 0 = (a n : ℤ) := by
    have hb : bMorse = fun j => (((2 * j + 1) ^ 2 : ℕ) : ℤ) := by
      funext j
      simp [bMorse]
    rw [hb, wCat_eq_wShift, a, w_eq_wShift]
  have hc_eq : wCat (fun _ => 1) n 0 = (catalan n : ℤ) := wCat_one_eq_catalan n 0
  rw [ha_eq] at hMorse
  rw [hc_eq] at hOne
  rw [padicValNat_two_eq_of_int_exact hMorse.1 hMorse.2,
    padicValNat_two_eq_of_int_exact hOne.1 hOne.2]

end OMA.A127823Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127823.main :=
  OMA.A127823Proof.main_proof
