import OMAStatements.S_oeis_a360145
import Mathlib

/-!
Proof of Bernard Schott's conjecture on OEIS A360145: for `1 ≤ k ≤ n`,
`T(n,k) = 3^(k-1) * n - 2 * A132894(k-1)`.

Write `m = k - 1`. Unfolding the pyramid rule `m` times, the middle entry is the sum of
`n - |x|` over the `3^m` walks of length `m` with steps `-1, 0, 1` from `0` ending at `x`
(no truncation happens because `|x| ≤ m < n`). So `T(n,k) = 3^m * n - e m 0`, where `e m i`
is the sum of `|i + x|` over those walks. It remains to show `e m 0 = 2 * A132894(m)`.

* `s m i` is the same sum with `sign (i + x)`. Then `e m (i+1) - e m (i-1) = 2 * s m i`.
* Reflection: the number of walks from height `h` that stay nonnegative is `s m (h+1)`,
  because `s m` is odd, hence vanishes at `0`.
* Marking a horizontal step: `horizontal (m+1) h = (m+1) * walks m h`.
* An Euler-type identity: `e (m+1) i = i * s (m+1) i + (m+1) * (s m (i+1) - s m (i-1))`.

At `i = 0` the last identity gives `e (m+1) 0 = 2 * (m+1) * s m 1 = 2 * horizontal (m+1) 0`.
-/

namespace OMA.A360145Proof

open OMA.S_oeis_a360145

/-- Sum of `|i + x|` over the endpoints `x` of the `3^m` walks of length `m`. -/
def e : ℕ → ℤ → ℤ
  | 0, i => if 0 ≤ i then i else -i
  | m + 1, i => e m (i - 1) + e m i + e m (i + 1)

/-- Sum of `sign (i + x)` over the endpoints `x` of the `3^m` walks of length `m`. -/
def s : ℕ → ℤ → ℤ
  | 0, i => if 0 < i then 1 else if i = 0 then 0 else -1
  | m + 1, i => s m (i - 1) + s m i + s m (i + 1)

theorem e_succ (m : ℕ) (i : ℤ) : e (m + 1) i = e m (i - 1) + e m i + e m (i + 1) := rfl

theorem s_succ (m : ℕ) (i : ℤ) : s (m + 1) i = s m (i - 1) + s m i + s m (i + 1) := rfl

theorem s_neg : ∀ (m : ℕ) (i : ℤ), s m (-i) = -s m i := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [s]
    split_ifs <;> omega
  | succ m ih =>
    intro i
    rw [s_succ, s_succ]
    have h1 := ih (i + 1)
    have h2 := ih i
    have h3 := ih (i - 1)
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, h1, h2, h3]
    ring

theorem s_zero (m : ℕ) : s m 0 = 0 := by
  have h := s_neg m 0
  rw [neg_zero] at h
  omega

theorem e_diff : ∀ (m : ℕ) (i : ℤ), e m (i + 1) - e m (i - 1) = 2 * s m i := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [e, s]
    split_ifs <;> omega
  | succ m ih =>
    intro i
    have h1 := ih (i + 1)
    have h2 := ih i
    have h3 := ih (i - 1)
    simp only [e_succ, s_succ, add_sub_cancel_right, sub_add_cancel] at h1 h3 ⊢
    linarith

theorem e_euler : ∀ (m : ℕ) (i : ℤ),
    e (m + 1) i = i * s (m + 1) i + ((m : ℤ) + 1) * (s m (i + 1) - s m (i - 1)) := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [e, s]
    split_ifs <;> push_cast <;> omega
  | succ m ih =>
    intro i
    have h1 := ih (i - 1)
    have h2 := ih i
    have h3 := ih (i + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3
    have a1 : s (m + 1 + 1) i = s (m + 1) (i - 1) + s (m + 1) i + s (m + 1) (i + 1) := rfl
    have a2 : s (m + 1) (i + 1) = s m i + s m (i + 1) + s m (i + 1 + 1) := by
      simp only [s_succ, add_sub_cancel_right]
    have a3 : s (m + 1) (i - 1) = s m (i - 1 - 1) + s m (i - 1) + s m i := by
      simp only [s_succ, sub_add_cancel]
    rw [e_succ, h1, h2, h3, a1]
    push_cast
    linear_combination (((m : ℤ) + 1) * (-1)) * a2 + ((m : ℤ) + 1) * a3

theorem walks_eq : ∀ (m h : ℕ), (walks m h : ℤ) = s m ((h : ℤ) + 1) := by
  intro m
  induction m with
  | zero =>
    intro h
    simp only [walks, s]
    split_ifs <;> push_cast <;> omega
  | succ m ih =>
    intro h
    cases h with
    | zero =>
      have h0 := ih 0
      have h1 := ih 1
      have hz := s_zero m
      show ((walks m 0 + walks m 1 : ℕ) : ℤ) = s (m + 1) (((0 : ℕ) : ℤ) + 1)
      rw [s_succ]
      norm_num at h0 h1 ⊢
      linarith
    | succ h =>
      have h0 := ih h
      have h1 := ih (h + 1)
      have h2 := ih (h + 2)
      show ((walks m h + walks m (h + 1) + walks m (h + 2) : ℕ) : ℤ) = s (m + 1) (((h + 1 : ℕ) : ℤ) + 1)
      rw [s_succ]
      push_cast at h0 h1 h2 ⊢
      rw [show (h : ℤ) + 1 + 1 - 1 = (h : ℤ) + 1 by ring,
        show (h : ℤ) + 1 + 1 + 1 = (h : ℤ) + 2 + 1 by ring]
      linarith

theorem horizontal_eq : ∀ (m h : ℕ), horizontal (m + 1) h = (m + 1) * walks m h := by
  intro m
  induction m with
  | zero =>
    intro h
    cases h <;> simp [horizontal, walks]
  | succ m ih =>
    intro h
    cases h with
    | zero =>
      show horizontal (m + 1) 0 + horizontal (m + 1) 1 + walks (m + 1) 0
        = (m + 1 + 1) * walks (m + 1) 0
      rw [ih 0, ih 1]
      show (m + 1) * walks m 0 + (m + 1) * walks m 1 + (walks m 0 + walks m 1)
        = (m + 1 + 1) * (walks m 0 + walks m 1)
      ring
    | succ h =>
      show horizontal (m + 1) h + horizontal (m + 1) (h + 1) + horizontal (m + 1) (h + 2)
        + walks (m + 1) (h + 1) = (m + 1 + 1) * walks (m + 1) (h + 1)
      rw [ih h, ih (h + 1), ih (h + 2)]
      show (m + 1) * walks m h + (m + 1) * walks m (h + 1) + (m + 1) * walks m (h + 2)
        + (walks m h + walks m (h + 1) + walks m (h + 2))
        = (m + 1 + 1) * (walks m h + walks m (h + 1) + walks m (h + 2))
      ring

theorem e_zero (m : ℕ) : e m 0 = 2 * (horizontal m 0 : ℤ) := by
  cases m with
  | zero => simp [e, horizontal]
  | succ m =>
    have h1 := e_euler m 0
    have h3 := walks_eq m 0
    have h5 : (horizontal (m + 1) 0 : ℤ) = ((m : ℤ) + 1) * (walks m 0 : ℤ) := by
      exact_mod_cast horizontal_eq m 0
    rw [zero_add, zero_sub, s_neg m 1] at h1
    rw [Nat.cast_zero, zero_add] at h3
    rw [h1, h5, h3]
    ring

theorem row_eq (n : ℕ) : ∀ (m : ℕ) (i : ℤ), i.natAbs + m ≤ n →
    (row n m i : ℤ) = 3 ^ m * (n : ℤ) - e m i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp only [row, e]
    split_ifs <;> omega
  | succ m ih =>
    intro i hi
    have h1 := ih (i - 1) (by omega)
    have h2 := ih i (by omega)
    have h3 := ih (i + 1) (by omega)
    show ((row n m (i - 1) + row n m i + row n m (i + 1) : ℕ) : ℤ) = 3 ^ (m + 1) * (n : ℤ) - e (m + 1) i
    rw [e_succ]
    push_cast
    rw [h1, h2, h3]
    ring

end OMA.A360145Proof

open OMA.A360145Proof OMA.S_oeis_a360145 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360145.main := by
  intro n k hk1 hkn
  have h1 := row_eq n (k - 1) 0 (by simp only [Int.natAbs_zero]; omega)
  rw [e_zero] at h1
  refine Nat.eq_sub_of_add_eq ?_
  exact_mod_cast (by linarith : (row n (k - 1) 0 : ℤ) + 2 * (horizontal (k - 1) 0 : ℤ) =
    3 ^ (k - 1) * (n : ℤ))
