import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Step OeisA4290.conjecture.R1.H1.R1.H3.R1.H4.R1.H1: for 2 ≤ a ≤ 9 and j ≥ 5, the number 10 ^ j - a has
-- a multiple with digits 0 and 1 only and at most 9 j digits. Write x = 10 ^ j and R = (x - 1) / 9 (the
-- repunit). The multiple is b₀ + b₁ x + b₂ x² + ... with blocks bᵢ < x of the form R - c or c, where c is
-- a short 0/1 number, so all its digits are 0 or 1. Since x ≡ a modulo x - a, it is congruent to
-- b₀ + b₁ a + b₂ a² + ..., and the blocks are chosen (one list for each a, found by a small search) so that
-- this sum is t (x - a) for every j: for a = 7, the blocks R - 10, 111, 101, R - 1, R - 10, 1 give
-- 305 (x - 7).

namespace OMAa4290H1

/-- All decimal digits of `m` are 0 or 1. -/
def Z (m : ℕ) : Prop := ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

theorem z_zero : Z 0 := by simp [Z]

theorem z_cons {n : ℕ} (hn : n ≠ 0) : Z n ↔ (n % 10 = 0 ∨ n % 10 = 1) ∧ Z (n / 10) := by
  unfold Z
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), List.forall_mem_cons]

theorem z_one : Z 1 := by
  rw [z_cons one_ne_zero]
  exact ⟨Or.inr rfl, by simpa using z_zero⟩

theorem z_low {n : ℕ} (h : Z n) : (n % 10 = 0 ∨ n % 10 = 1) ∧ Z (n / 10) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Or.inl rfl, z_zero⟩
  · exact (z_cons hn).1 h

/-- Appending a block `b` of `k` digits below a 0/1 number keeps all digits 0 or 1. -/
theorem z_block : ∀ k b m : ℕ, b < 10 ^ k → Z b → Z m → Z (b + 10 ^ k * m) := by
  intro k
  induction k with
  | zero =>
    intro b m hb _ hm
    have : b = 0 := by simpa using hb
    subst this
    simpa using hm
  | succ k ih =>
    intro b m hb hzb hzm
    have hP : 10 ^ (k + 1) * m = 10 * (10 ^ k * m) := by ring
    have hb' : b / 10 < 10 ^ k := by
      rw [pow_succ] at hb
      omega
    have e1 : (b + 10 * (10 ^ k * m)) % 10 = b % 10 := by omega
    have e2 : (b + 10 * (10 ^ k * m)) / 10 = b / 10 + 10 ^ k * m := by omega
    rw [hP]
    by_cases h0 : b + 10 * (10 ^ k * m) = 0
    · rw [h0]
      exact z_zero
    · rw [z_cons h0, e1, e2]
      obtain ⟨hb0, hb1⟩ := z_low hzb
      exact ⟨hb0, ih (b / 10) m hb' hb1 hzm⟩

/-- A check of the digits of `n` below `10 ^ f`. -/
def zc : ℕ → ℕ → Bool
  | 0, n => n == 0
  | f + 1, n => decide (n % 10 ≤ 1) && zc f (n / 10)

theorem z_of_zc : ∀ f n : ℕ, zc f n = true → Z n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have : n = 0 := by simpa [zc] using h
    subst this
    exact z_zero
  | succ f ih =>
    intro n h
    simp only [zc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn : n = n % 10 + 10 ^ 1 * (n / 10) := by omega
    rw [hn]
    refine z_block 1 (n % 10) (n / 10) (by omega) ?_ (ih _ h.2)
    have h1 : n % 10 = 0 ∨ n % 10 = 1 := by omega
    rcases h1 with h1 | h1
    · rw [h1]
      exact z_zero
    · rw [h1]
      exact z_one

/-- The repunit with `k` ones. -/
def rep : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 10 * rep k

theorem rep_spec : ∀ k : ℕ, 9 * rep k + 1 = 10 ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep, pow_succ]
    omega

theorem rep_z : ∀ k : ℕ, Z (rep k) := by
  intro k
  induction k with
  | zero => exact z_zero
  | succ k ih =>
    have h := z_block 1 1 (rep k) (by norm_num) z_one ih
    rw [pow_one] at h
    rw [rep]
    exact h

theorem rep_shift (k : ℕ) : rep (k + 5) = 11111 + 10 ^ 5 * rep k := by
  simp only [rep]
  omega

theorem rep_ge {j : ℕ} (hj : 5 ≤ j) : 11111 ≤ rep j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
  rw [rep_shift]
  omega

theorem z_rep_sub (j c : ℕ) (hj : 5 ≤ j) (hc : c ≤ 11111) (hz : Z (11111 - c)) : Z (rep j - c) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
  rw [rep_shift]
  have : 11111 + 10 ^ 5 * rep k - c = (11111 - c) + 10 ^ 5 * rep k := by omega
  rw [this]
  exact z_block 5 _ _ (lt_of_le_of_lt (Nat.sub_le 11111 c) (by norm_num)) hz (rep_z k)

/-- `horner x [b₀, b₁, ...] = b₀ + x * (b₁ + x * ...)`. -/
def horner (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => b + x * horner x l

theorem horner_z (j : ℕ) : ∀ l : List ℕ, (∀ b ∈ l, b < 10 ^ j ∧ Z b) → Z (horner (10 ^ j) l) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact z_zero
  | cons b l ih =>
    intro h
    have hb := h b (by simp)
    exact z_block j b _ hb.1 hb.2 (ih fun c hc => h c (by simp [hc]))

theorem horner_lt (x : ℕ) : ∀ l : List ℕ, (∀ b ∈ l, b < x) → horner x l < x ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [horner]
  | cons b l ih =>
    intro h
    have hb := h b (by simp)
    have ih' := ih fun c hc => h c (by simp [hc])
    simp only [horner, List.length_cons, pow_succ]
    calc b + x * horner x l < x + x * horner x l := by omega
      _ = x * (horner x l + 1) := by ring
      _ ≤ x * x ^ l.length := Nat.mul_le_mul_left x ih'
      _ = x ^ l.length * x := by ring

theorem horner_mod (x a N : ℕ) (hx : x ≡ a [MOD N]) :
    ∀ l : List ℕ, horner x l ≡ horner a l [MOD N] := by
  intro l
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons b l ih =>
    simp only [horner]
    exact Nat.ModEq.add_left b (Nat.ModEq.mul hx ih)

theorem bound (x n m : ℕ) (hx : 10 ≤ x) (hm : m < x ^ n) (hn : n ≤ 8) : m < (x ^ 9 - 1) / 9 := by
  have h1 : x ^ n ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) hn
  have h2 : x ^ 8 * 10 ≤ x ^ 8 * x := Nat.mul_le_mul_left _ hx
  have h3 : x ^ 9 = x ^ 8 * x := pow_succ x 8
  have h4 : 1 ≤ x ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h5 : x ^ 8 ≤ (x ^ 9 - 1) / 9 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  omega

/-- A block of `j` digits: `(true, c)` is `rep j - c` and `(false, c)` is `c`. -/
def blk (j : ℕ) : Bool × ℕ → ℕ
  | (true, c) => rep j - c
  | (false, c) => c

def okc : Bool × ℕ → Bool
  | (true, c) => decide (c ≤ 11111) && zc 5 (11111 - c)
  | (false, c) => decide (c < 100000) && zc 5 c

theorem blk_ok (j : ℕ) (hj : 5 ≤ j) (p : Bool × ℕ) (hp : okc p = true) :
    blk j p < 10 ^ j ∧ Z (blk j p) := by
  obtain ⟨k, c⟩ := p
  have hR := rep_spec j
  have h5 : 10 ^ 5 ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h5' : (10 : ℕ) ^ 5 = 100000 := by norm_num
  cases k with
  | true =>
    simp only [okc, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨?_, z_rep_sub j c hj hp.1 (z_of_zc 5 _ hp.2)⟩
    simp only [blk]
    omega
  | false =>
    simp only [okc, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨?_, z_of_zc 5 _ hp.2⟩
    simp only [blk]
    omega

/-- The blocks `l` (from the lowest up) give a 0/1 multiple of `10 ^ j - a` when their values at
`x = a` add up to a multiple of `10 ^ j - a`, because `10 ^ j ≡ a`. -/
theorem near (a j t : ℕ) (hj : 5 ≤ j) (ha : a ≤ 9) (l : List (Bool × ℕ)) (hok : l.all okc = true)
    (hlen : l.length ≤ 8) (hval : horner a (l.map (blk j)) = t * (10 ^ j - a))
    (hpos : 0 < horner (10 ^ j) (l.map (blk j))) :
    ∃ m < (10 ^ (9 * j) - 1) / 9, 0 < m ∧ (10 ^ j - a) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  have hx10 : 10 ≤ 10 ^ j := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hblk : ∀ b ∈ l.map (blk j), b < 10 ^ j ∧ Z b := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact blk_ok j hj p (List.all_eq_true.1 hok p hp)
  refine ⟨horner (10 ^ j) (l.map (blk j)), ?_, hpos, ?_, horner_z j _ hblk⟩
  · have hlt := horner_lt (10 ^ j) (l.map (blk j)) fun b hb => (hblk b hb).1
    rw [List.length_map] at hlt
    rw [show 9 * j = j * 9 by ring, pow_mul]
    exact bound (10 ^ j) _ _ hx10 hlt hlen
  · have hN : 10 ^ j ≡ a [MOD 10 ^ j - a] := by
      have h := (Nat.modEq_sub_modulus_iff (n := 10 ^ j - a) (a := a) (b := 10 ^ j) (by omega)).1
      rw [show 10 ^ j - (10 ^ j - a) = a by omega] at h
      exact (h (Nat.ModEq.refl a)).symm
    have h1 := horner_mod _ _ _ hN (l.map (blk j))
    rw [hval] at h1
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans ((Nat.modEq_zero_iff_dvd).2 (dvd_mul_left _ t)))

end OMAa4290H1

open OMAa4290H1 in
theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro a j ha hb hj
  have hR := rep_spec j
  have hR5 := rep_ge hj
  interval_cases a
  · exact near 2 j 1 hj (by norm_num) [(true, 1), (false, 0), (false, 0), (true, 0)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 3 j 4 hj (by norm_num) [(false, 1), (false, 0), (true, 1), (true, 0)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 4 j 9 hj (by norm_num) [(true, 11), (false, 0), (true, 1), (true, 0)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 5 j 14 hj (by norm_num) [(true, 11), (false, 11), (false, 1), (true, 1)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 6 j 4 hj (by norm_num) [(false, 10), (false, 1), (true, 1)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 7 j 305 hj (by norm_num)
      [(true, 10), (false, 111), (false, 101), (true, 1), (true, 10), (false, 1)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 8 j 513 hj (by norm_num)
      [(true, 111), (true, 11), (false, 11), (true, 0), (true, 1)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
  · exact near 9 j 1 hj (by norm_num) [(false, 1), (true, 1)] (by decide)
      (by decide) (by simp only [List.map, blk, horner]; omega)
      (by simp only [List.map, blk, horner]; omega)
