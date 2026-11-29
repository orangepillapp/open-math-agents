import OMAStatements.S_mo_373581
import Mathlib

/-!
Proof for MathOverflow 373581. With `m = 2n + 1` and `g(x) = |m - 2|x||`, two values `g(u), g(v)`
with `|u|, |v| < m` agree exactly when `m` divides `u - v` or `u + v`. Counting coincidences
between `{g(c₁ + c₂), g(c₁ - c₂)}` and `{g(c₃ + c₄), g(c₃ - c₄)}` shows that `fₙ + 4` is the number
of sign choices `(e₂, e₃, e₄)` with `m ∣ c₁ + e₂ c₂ + e₃ c₃ + e₄ c₄`, and half the count over all
sixteen sign vectors is visibly invariant under permuting the `cᵢ`.
-/

namespace OMA.P373581

open OMA.S_mo_373581

def g (m x : ℤ) : ℤ := abs (m - 2 * |x|)

lemma geq {m x y : ℤ} (hx : |x| < m) (hy : |y| < m) :
    g m x = g m y ↔ (x = y ∨ x = -y ∨ x - y = m ∨ y - x = m ∨ x + y = m ∨ x + y = -m) := by
  unfold g
  rw [abs_eq_abs]
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
  · rw [abs_of_nonneg h1] at hx ⊢; rw [abs_of_nonneg h2] at hy ⊢; omega
  · rw [abs_of_nonneg h1] at hx ⊢; rw [abs_of_nonpos h2] at hy ⊢; omega
  · rw [abs_of_nonpos h1] at hx ⊢; rw [abs_of_nonneg h2] at hy ⊢; omega
  · rw [abs_of_nonpos h1] at hx ⊢; rw [abs_of_nonpos h2] at hy ⊢; omega

def T (m x : ℤ) : ℤ := if m ∣ x then 1 else 0

lemma Tlin {m x : ℤ} (hx : -2 * m < x) (hx' : x < 2 * m) :
    T m x = if x = 0 ∨ x = m ∨ x = -m then 1 else 0 := by
  unfold T
  congr 1
  apply propext
  constructor
  · rintro ⟨k, rfl⟩
    have h1 : -2 < k := by nlinarith
    have h2 : k < 2 := by nlinarith
    interval_cases k <;> simp
  · rintro (h | h | h) <;> subst h <;> simp

lemma Tneg (m x : ℤ) : T m (-x) = T m x := by
  unfold T; simp [Int.dvd_neg]

lemma card4 (w x y z : ℤ) (h1 : w ≠ y) (h2 : x ≠ z) :
    ((({w, x, y, z} : Finset ℤ)).card : ℤ) =
      4 - ((if w = x then 1 else 0) + (if w = z then 1 else 0) +
        (if y = x then 1 else 0) + (if y = z then 1 else 0)) := by
  simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton]
  split_ifs <;> simp_all <;> omega

def M (m : ℤ) (c : Fin 4 → ℤ) : ℤ :=
  T m (c 0 + c 1 + c 2 + c 3) +
    T m (-(c 0 + c 1 + c 2 + c 3)) +
    T m (c 0 + c 1 + c 2 - c 3) +
    T m (-(c 0 + c 1 + c 2 - c 3)) +
    T m (c 0 + c 1 - c 2 + c 3) +
    T m (-(c 0 + c 1 - c 2 + c 3)) +
    T m (c 0 + c 1 - c 2 - c 3) +
    T m (-(c 0 + c 1 - c 2 - c 3)) +
    T m (c 0 - c 1 + c 2 + c 3) +
    T m (-(c 0 - c 1 + c 2 + c 3)) +
    T m (c 0 - c 1 + c 2 - c 3) +
    T m (-(c 0 - c 1 + c 2 - c 3)) +
    T m (c 0 - c 1 - c 2 + c 3) +
    T m (-(c 0 - c 1 - c 2 + c 3)) +
    T m (c 0 - c 1 - c 2 - c 3) +
    T m (-(c 0 - c 1 - c 2 - c 3))

def N (m a b c d : ℤ) : ℤ :=
  T m (a + b - (c + d)) + T m (a + b + (c + d)) + T m (a + b - (c - d)) + T m (a + b + (c - d)) +
    T m (a - b - (c + d)) + T m (a - b + (c + d)) + T m (a - b - (c - d)) + T m (a - b + (c - d))

lemma ind {m u v : ℤ} (hodd : m % 2 = 1) (hu : |u| < m) (hv : |v| < m) :
    (if g m u = g m v then (1 : ℤ) else 0) + (if u = 0 ∧ v = 0 then 1 else 0) =
      T m (u - v) + T m (u + v) := by
  have hu' := abs_lt.mp hu
  have hv' := abs_lt.mp hv
  rw [Tlin (x := u - v) (by omega) (by omega), Tlin (x := u + v) (by omega) (by omega)]
  simp only [geq hu hv]
  split_ifs <;> omega

lemma key (n : ℕ) (c : Fin 4 → ℤ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ n) :
    f n c + 4 = N (2 * n + 1) (c 0) (c 1) (c 2) (c 3) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  set m : ℤ := 2 * n + 1 with hm
  have bd : ∀ x : ℤ, -n ≤ x → x ≤ 2 * n → |x| < m := fun x h h' =>
    abs_lt.mpr ⟨by omega, by omega⟩
  have e1 := ind (by omega) (bd (c 0 + c 1) (by omega) (by omega)) (bd (c 2 + c 3) (by omega) (by omega))
  have e2 := ind (by omega) (bd (c 0 + c 1) (by omega) (by omega)) (bd (c 2 - c 3) (by omega) (by omega))
  have e3 := ind (by omega) (bd (c 0 - c 1) (by omega) (by omega)) (bd (c 2 + c 3) (by omega) (by omega))
  have e4 := ind (by omega) (bd (c 0 - c 1) (by omega) (by omega)) (bd (c 2 - c 3) (by omega) (by omega))
  have n1 : g m (c 0 + c 1) ≠ g m (c 0 - c 1) := by
    rw [Ne, geq (bd _ (by omega) (by omega)) (bd _ (by omega) (by omega))]; omega
  have n2 : g m (c 2 + c 3) ≠ g m (c 2 - c 3) := by
    rw [Ne, geq (bd _ (by omega) (by omega)) (bd _ (by omega) (by omega))]; omega
  have hf : f n c = (if c 0 = c 1 then 1 else 0) * (if c 2 = c 3 then 1 else 0) -
      ((({g m (c 0 + c 1), g m (c 2 + c 3), g m (c 0 - c 1), g m (c 2 - c 3)} : Finset ℤ)).card : ℤ) := by
    simp only [f, Finset.image_insert, Finset.image_singleton, g, hm]
  rw [hf, card4 _ _ _ _ n1 n2]
  unfold N
  rw [if_neg (show ¬(c 0 + c 1 = 0 ∧ c 2 + c 3 = 0) by omega)] at e1
  rw [if_neg (show ¬(c 0 + c 1 = 0 ∧ c 2 - c 3 = 0) by omega)] at e2
  rw [if_neg (show ¬(c 0 - c 1 = 0 ∧ c 2 + c 3 = 0) by omega)] at e3
  have hd : (if c 0 = c 1 then (1 : ℤ) else 0) * (if c 2 = c 3 then 1 else 0) =
      if c 0 - c 1 = 0 ∧ c 2 - c 3 = 0 then 1 else 0 := by
    split_ifs <;> first | rfl | omega | simp
  rw [hd]
  linarith

lemma MN (m : ℤ) (c : Fin 4 → ℤ) : M m c = 2 * N m (c 0) (c 1) (c 2) (c 3) := by
  simp only [M, N, Tneg]
  ring_nf

lemma Mswap (m : ℤ) (c : Fin 4 → ℤ) (x y : Fin 4) : M m (c ∘ Equiv.swap x y) = M m c := by
  fin_cases x <;> fin_cases y <;> simp [M, Equiv.swap_apply_def] <;> ring_nf

lemma Mperm (m : ℤ) (σ : Equiv.Perm (Fin 4)) : ∀ c : Fin 4 → ℤ, M m (c ∘ σ) = M m c := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro c; rfl
  | swap_mul f x y _ ih =>
    intro c
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, Mswap]

theorem solution' : ∀ n : ℕ, 1 ≤ n → ∀ c : Fin 4 → ℤ, (∀ i, 1 ≤ c i ∧ c i ≤ n) →
    ∀ σ : Equiv.Perm (Fin 4), f n (c ∘ σ) = f n c := by
  intro n _ c hc σ
  have k1 := key n c hc
  have k2 := key n (c ∘ σ) (fun i => hc (σ i))
  have h := Mperm (2 * n + 1) σ c
  rw [MN, MN] at h
  simp only [Function.comp_apply] at k2 h
  linarith

end OMA.P373581

theorem OMA.solution : type_of% @OMA.S_mo_373581.main := OMA.P373581.solution'
