import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Step OeisA4290.conjecture.R1.H1.R1.H3.R1.H4.R1.H3: for d ≤ 9 and a 0/1 number q with at most j digits
-- (and d q < 10 ^ j - 1), the number d q has a 0/1 multiple below the repunit with 9 j ones. The multiple
-- is q * e(10 ^ j) for a pattern e of zeros and ones: the copies of q sit in separate blocks of j digits,
-- so no carries occur. The pattern depends on d: 1, x, 1 + x + x², x², x, x + x² + x³, x³ for d = 1, 2, 3, 4,
-- 5, 6, 8 (with x = 10 ^ j), nine ones for d = 9 (where q < (10 ^ j - 1) / 9 gives the bound), and for d = 7
-- one of 1 + ... + x⁶, 1 + x + x², 1 + x³, 1 + x according to 10 ^ j mod 7.

namespace OMAa4290H3

/-- All decimal digits of `m` are 0 or 1. -/
def Z (m : ℕ) : Prop := ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

theorem z_zero : Z 0 := by simp [Z]

theorem z_cons {n : ℕ} (hn : n ≠ 0) : Z n ↔ (n % 10 = 0 ∨ n % 10 = 1) ∧ Z (n / 10) := by
  unfold Z
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), List.forall_mem_cons]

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

theorem horner_map_mul (x q : ℕ) : ∀ e : List ℕ, horner x (e.map (q * ·)) = q * horner x e := by
  intro e
  induction e with
  | nil => simp [horner]
  | cons c e ih =>
    simp only [List.map_cons, horner, ih]
    ring

/-- Divisibility of a Horner value by `d` only depends on `x % d`. -/
theorem dvd_of_horner (x d : ℕ) (e : List ℕ) (h : horner (x % d) e % d = 0) : d ∣ horner x e := by
  have h1 := horner_mod x (x % d) d (Nat.mod_modEq x d).symm e
  exact (Nat.modEq_zero_iff_dvd).1 (h1.trans ((Nat.modEq_zero_iff_dvd).2 (Nat.dvd_of_mod_eq_zero h)))

theorem bound (x n m : ℕ) (hx : 10 ≤ x) (hm : m < x ^ n) (hn : n ≤ 8) : m < (x ^ 9 - 1) / 9 := by
  have h1 : x ^ n ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) hn
  have h2 : x ^ 8 * 10 ≤ x ^ 8 * x := Nat.mul_le_mul_left _ hx
  have h3 : x ^ 9 = x ^ 8 * x := pow_succ x 8
  have h4 : 1 ≤ x ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h5 : x ^ 8 ≤ (x ^ 9 - 1) / 9 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  omega

/-- With a pattern `e` of zeros and ones (at most 8 blocks) whose value at `x = 10 ^ j` is a multiple of
`d`, the number `q * e(10 ^ j)` is a 0/1 multiple of `d * q`: the copies of `q` do not overlap. -/
theorem pattern (d q j : ℕ) (e : List ℕ) (he : ∀ c ∈ e, c = 0 ∨ c = 1) (hlen : e.length ≤ 8)
    (hq0 : 0 < q) (hq : q ≤ (10 ^ j - 1) / 9) (hzq : Z q) (hd : d ∣ horner (10 ^ j) e)
    (hpos : 0 < horner (10 ^ j) e) :
    ∃ m < (10 ^ (9 * j) - 1) / 9, 0 < m ∧ (d * q) ∣ m ∧ ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1 := by
  have hx10 : 10 ≤ 10 ^ j := by
    have : 1 ≤ (10 ^ j - 1) / 9 := le_trans hq0 hq
    omega
  have hqx : q < 10 ^ j := by omega
  have hblk : ∀ b ∈ e.map (q * ·), b < 10 ^ j ∧ Z b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    rcases he c hc with rfl | rfl
    · simp only [mul_zero]
      exact ⟨by positivity, z_zero⟩
    · simp only [mul_one]
      exact ⟨hqx, hzq⟩
  refine ⟨horner (10 ^ j) (e.map (q * ·)), ?_, ?_, ?_, horner_z j _ hblk⟩
  · have hlt := horner_lt (10 ^ j) (e.map (q * ·)) fun b hb => (hblk b hb).1
    rw [List.length_map] at hlt
    rw [show 9 * j = j * 9 by ring, pow_mul]
    exact bound (10 ^ j) _ _ hx10 hlt hlen
  · rw [horner_map_mul]
    exact Nat.mul_pos hq0 hpos
  · rw [horner_map_mul, mul_comm d q]
    exact Nat.mul_dvd_mul_left q hd

def nine : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- For `d = 9` the pattern has nine blocks; the bound uses `q < (10 ^ j - 1) / 9`. -/
theorem pattern9 (q j : ℕ) (hq0 : 0 < q) (hq : q ≤ (10 ^ j - 1) / 9) (hdq : 9 * q < 10 ^ j - 1)
    (hzq : Z q) :
    ∃ m < (10 ^ (9 * j) - 1) / 9, 0 < m ∧ (9 * q) ∣ m ∧ ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1 := by
  have hx10 : 10 ≤ 10 ^ j := by
    have : 1 ≤ (10 ^ j - 1) / 9 := le_trans hq0 hq
    omega
  have hqx : q < 10 ^ j := by omega
  have hR := rep_spec j
  have hqR : q < rep j := by omega
  have h91 : 10 ^ j % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hblk : ∀ b ∈ nine.map (q * ·), b < 10 ^ j ∧ Z b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hc1 : c = 1 := by simpa [nine] using hc
    subst hc1
    simp only [mul_one]
    exact ⟨hqx, hzq⟩
  have h9 : 9 ∣ horner (10 ^ j) nine := dvd_of_horner _ _ _ (by rw [h91]; decide)
  have hS : 9 * (rep j * horner (10 ^ j) nine) + 1 = (10 ^ j) ^ 9 := by
    rw [← hR]
    simp only [nine, horner]
    ring
  have hSpos : 0 < horner (10 ^ j) nine := by
    simp only [nine, horner]
    positivity
  refine ⟨horner (10 ^ j) (nine.map (q * ·)), ?_, ?_, ?_, horner_z j _ hblk⟩
  · rw [horner_map_mul, show 9 * j = j * 9 by ring, pow_mul]
    have : q * horner (10 ^ j) nine < rep j * horner (10 ^ j) nine :=
      Nat.mul_lt_mul_of_pos_right hqR hSpos
    omega
  · rw [horner_map_mul]
    exact Nat.mul_pos hq0 hSpos
  · rw [horner_map_mul, mul_comm 9 q]
    exact Nat.mul_dvd_mul_left q h9

end OMAa4290H3

open OMAa4290H3 in
theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro d q j hd0 hd9 hq0 hq hdq hzq
  have hx10 : 10 ≤ 10 ^ j := by
    have : 1 ≤ (10 ^ j - 1) / 9 := le_trans hq0 hq
    omega
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hx10
  have h2 : 2 ∣ 10 ^ j := dvd_pow (by norm_num) hj0
  have h3 : 10 ^ j % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  interval_cases d
  · exact pattern 1 q j [1] (by decide) (by decide) hq0 hq hzq (one_dvd _) (by simp [horner])
  · exact pattern 2 q j [0, 1] (by decide) (by decide) hq0 hq hzq
      (by simp only [horner, mul_zero, add_zero, mul_one, zero_add]; exact h2)
      (by simp only [horner]; positivity)
  · exact pattern 3 q j [1, 1, 1] (by decide) (by decide) hq0 hq hzq
      (dvd_of_horner _ _ _ (by rw [h3]; decide)) (by simp only [horner]; positivity)
  · exact pattern 4 q j [0, 0, 1] (by decide) (by decide) hq0 hq hzq
      (by simp only [horner, mul_zero, add_zero, mul_one, zero_add]; exact Nat.mul_dvd_mul h2 h2)
      (by simp only [horner]; positivity)
  · exact pattern 5 q j [0, 1] (by decide) (by decide) hq0 hq hzq
      (by simp only [horner, mul_zero, add_zero, mul_one, zero_add]; exact dvd_pow (by norm_num) hj0)
      (by simp only [horner]; positivity)
  · refine pattern 6 q j [0, 1, 1, 1] (by decide) (by decide) hq0 hq hzq ?_
      (by simp only [horner]; positivity)
    have h2' : 2 ∣ horner (10 ^ j) [0, 1, 1, 1] := by
      simp only [horner, zero_add]
      exact Dvd.dvd.mul_right h2 _
    have h3' : 3 ∣ horner (10 ^ j) [0, 1, 1, 1] := dvd_of_horner _ _ _ (by rw [h3]; decide)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2' h3'
  · obtain ⟨r, hr, hr7⟩ : ∃ r, 10 ^ j % 7 = r ∧ r < 7 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h7 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) (Nat.dvd_of_mod_eq_zero hr)
      omega
    interval_cases r
    · exact absurd rfl hr0
    · exact pattern 7 q j [1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
    · exact pattern 7 q j [1, 1, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
    · exact pattern 7 q j [1, 0, 0, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
    · exact pattern 7 q j [1, 1, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
    · exact pattern 7 q j [1, 0, 0, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
    · exact pattern 7 q j [1, 1] (by decide) (by decide) hq0 hq hzq
        (dvd_of_horner _ _ _ (by rw [hr]; decide)) (by simp only [horner]; positivity)
  · exact pattern 8 q j [0, 0, 0, 1] (by decide) (by decide) hq0 hq hzq
      (by
        simp only [horner, mul_zero, add_zero, mul_one, zero_add]
        exact Nat.mul_dvd_mul h2 (Nat.mul_dvd_mul h2 h2))
      (by simp only [horner]; positivity)
  · exact pattern9 q j hq0 hq hdq hzq
