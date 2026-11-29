import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1
import Mathlib

namespace OMA.P_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1_H2

open Finset
open scoped BigOperators

section CharProps

variable {p : ℕ} [Fact p.Prime]

private noncomputable def eChar (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))

private lemma eChar_zero : eChar (p := p) 0 = 1 := by
  simp [eChar]

private lemma eChar_add (a b : ZMod p) : eChar (a + b) = eChar a * eChar b := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hcast : (((a + b).val : ℕ) : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) - (q : ℂ) * (p : ℂ) := by
    have h1 : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
      rw [hval]
      exact_mod_cast hdiv
    linear_combination h1
  unfold eChar
  rw [← Complex.exp_add]
  have hexp_eq :
      2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) +
          ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hp]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eChar_mul_neg (a : ZMod p) : eChar a * eChar (-a) = 1 := by
  rw [← eChar_add, add_neg_cancel, eChar_zero]

private lemma eChar_conj (a : ZMod p) : starRingEnd ℂ (eChar a) = eChar (-a) := by
  have hnorm : ‖eChar a‖ = 1 := by
    unfold eChar
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmul : eChar a * starRingEnd ℂ (eChar a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : eChar a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans (eChar_mul_neg a).symm)

private lemma eChar_ne_one {a : ZMod p} (ha : a ≠ 0) : eChar a ≠ 1 := by
  unfold eChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact_mod_cast hpi.ne'
    · exact Complex.I_ne_zero
  have hdiv : ((a.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℕ) : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
  have hreal : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    have h1' : (((a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      push_cast; exact hdiv
    exact Complex.ofReal_injective h1'
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hz : a.val = 0 := by omega
    exact ha ((ZMod.val_eq_zero a).mp hz)
  have ha_lt : a.val < p := a.val_lt
  have h0lt : (0 : ℝ) < (n : ℝ) := by rw [← hreal]; positivity
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hreal, div_lt_one hp_pos]
    exact_mod_cast ha_lt
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h0lt
  have hn1 : n < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_eChar_mul (k : ZMod p) :
    (∑ r : ZMod p, eChar (k * r)) = if k = 0 then (p : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [eChar_zero, ZMod.card]
  · have hshift : eChar k * (∑ r : ZMod p, eChar (k * r)) = ∑ r : ZMod p, eChar (k * r) := by
      rw [Finset.mul_sum]
      have h1 : ∀ r : ZMod p, eChar k * eChar (k * r) = eChar (k * (r + 1)) := fun r => by
        rw [← eChar_add]; congr 1; ring
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun r => eChar (k * r))
    have hmul0 : (eChar k - 1) * (∑ r : ZMod p, eChar (k * r)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (eChar_ne_one hk))

private lemma norm_sq_sum_eChar (g : ZMod p → ℝ) (r : ZMod p) :
    ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r) := by
  set S := ∑ x : ZMod p, (g x : ℂ) * eChar (x * r)
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  simp only [S, map_sum, map_mul, Complex.conj_ofReal, eChar_conj]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsub : x * r + -(y * r) = (x - y) * r := by ring
  calc (g x : ℂ) * eChar (x * r) * ((g y : ℂ) * eChar (-(y * r)))
      = ((g x * g y : ℝ) : ℂ) * (eChar (x * r) * eChar (-(y * r))) := by push_cast; ring
    _ = ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r) := by rw [← eChar_add, hsub]

private lemma parseval_eChar (g : ZMod p → ℝ) :
    (∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2) =
      (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  have hC : ((∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_sum_eChar]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    have hinner : ∀ x y : ZMod p,
        (∑ r : ZMod p, ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r)) =
          if x = y then ((g x * g x : ℝ) : ℂ) * (p : ℂ) else 0 := fun x y => by
      rw [← Finset.mul_sum, sum_eChar_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, hne]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    push_cast
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  exact_mod_cast hC

private lemma u2_eq_sum_fourier_fourth (g : ZMod p → ℝ) :
    (p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) =
      ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4 := by
  have hC : (((p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) : ℝ) : ℂ) =
      ((∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have h4 : ∀ r : ZMod p, ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4 : ℝ) : ℂ) =
        ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, ∑ x4 : ZMod p,
          ((g x1 * g x2 * g x3 * g x4 : ℝ) : ℂ) * eChar ((x1 - x2 + x3 - x4) * r) := fun r => by
      have hsq2 : ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4 : ℝ) : ℂ) =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq2, norm_sq_sum_eChar, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      conv_lhs => arg 2; ext x3; rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
      have he : (x1 - x2) * r + (x3 - x4) * r = (x1 - x2 + x3 - x4) * r := by ring
      calc ((g x1 * g x2 : ℝ) : ℂ) * eChar ((x1 - x2) * r) *
            (((g x3 * g x4 : ℝ) : ℂ) * eChar ((x3 - x4) * r))
          = ((g x1 * g x2 * g x3 * g x4 : ℝ) : ℂ) * (eChar ((x1 - x2) * r) * eChar ((x3 - x4) * r)) := by
              push_cast; ring
        _ = _ := by rw [← eChar_add, he]
    simp_rw [h4]
    -- Move ∑ r inside all 4 sums
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext x1; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext x1; arg 2; ext x2; arg 2; ext x3; rw [Finset.sum_comm]
    have hinner : ∀ x1 x2 x3 x4 : ZMod p,
        (∑ r : ZMod p, ((g x1 * g x2 * g x3 * g x4 : ℝ) : ℂ) * eChar ((x1 - x2 + x3 - x4) * r)) =
          if x3 = x2 + x4 - x1 then ((g x1 * g x2 * g x3 * g x4 : ℝ) : ℂ) * (p : ℂ) else 0 := by
      intro x1 x2 x3 x4
      rw [← Finset.mul_sum, sum_eChar_mul]
      by_cases hx : x3 = x2 + x4 - x1
      · have hz : x1 - x2 + x3 - x4 = 0 := by rw [hx]; ring
        rw [if_pos hz, if_pos hx]
      · have hnz : x1 - x2 + x3 - x4 ≠ 0 := by
          intro h0; apply hx; linear_combination h0
        rw [if_neg hnz, if_neg hx, mul_zero]
    simp_rw [hinner]
    -- Collapse x3 sum using sum_ite_eq
    have hcol : ∀ x1 x2 : ZMod p,
        (∑ x3 : ZMod p, ∑ x4 : ZMod p,
          if x3 = x2 + x4 - x1 then ((g x1 * g x2 * g x3 * g x4 : ℝ) : ℂ) * (p : ℂ) else 0) =
        ∑ x4 : ZMod p, ((g x1 * g x2 * g (x2 + x4 - x1) * g x4 : ℝ) : ℂ) * (p : ℂ) := by
      intro x1 x2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x4 _ => by
        rw [Finset.sum_ite_eq']
        simp
    simp_rw [hcol]
    -- Reindex x2 = x1 + h2, x4 = x1 + h3
    have hreidx : ∀ x1 : ZMod p,
        (∑ x2 : ZMod p, ∑ x4 : ZMod p,
          ((g x1 * g x2 * g (x2 + x4 - x1) * g x4 : ℝ) : ℂ) * (p : ℂ)) =
        (p : ℂ) * ∑ h2 : ZMod p, ∑ h3 : ZMod p,
          ((g x1 * g (x1 + h2) * g (x1 + h3) * g (x1 + h2 + h3) : ℝ) : ℂ) := by
      intro x1
      rw [← Equiv.sum_comp (Equiv.addLeft x1)]
      conv_lhs =>
        arg 2; ext h2
        rw [← Equiv.sum_comp (Equiv.addLeft x1)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h3 _ => ?_
      have harg : x1 + h2 + (x1 + h3) - x1 = x1 + h2 + h3 := by ring
      change ((g x1 * g (x1 + h2) * g (x1 + h2 + (x1 + h3) - x1) * g (x1 + h3) : ℝ) : ℂ) * (p : ℂ) = _
      rw [harg]
      push_cast; ring
    simp_rw [hreidx, ← Finset.mul_sum]
    push_cast
    rfl
  exact_mod_cast hC

theorem u3_parseval_extract (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hex_max : ∀ h : ZMod p, ∃ r0 : ZMod p,
      ∀ r : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar (x * r)‖ ^ 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar (x * r0)‖ ^ 2 := by
    intro h
    obtain ⟨r0, _, hr0⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
      (fun r => ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar (x * r)‖ ^ 2) Finset.univ_nonempty
    exact ⟨r0, fun r => hr0 r (Finset.mem_univ r)⟩
  choose ξ hξ using hex_max
  refine ⟨ξ, ?_⟩
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  let g : ZMod p → ℝ := fun x => f x * f (x + h₁)
  have hrew : (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
    dsimp only [g]
    have a1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
    have a2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
    have a3 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
    rw [a1, a2, a3]; ring
  rw [hrew]
  have hu2 := u2_eq_sum_fourier_fourth g
  have hparseval : ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    rw [parseval_eChar g]
    have hsum : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
      calc ∑ x : ZMod p, (g x) ^ 2
          ≤ ∑ _x : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only [g]
            have h1 : |f x| ^ 2 ≤ 1 := by nlinarith [hf x, abs_nonneg (f x)]
            have h2 : |f (x + h₁)| ^ 2 ≤ 1 := by nlinarith [hf (x + h₁), abs_nonneg (f (x + h₁))]
            rw [sq_abs] at h1 h2
            nlinarith [sq_nonneg (f x), sq_nonneg (f (x + h₁))]
        _ = (p : ℝ) := by simp [ZMod.card]
    nlinarith
  have hbound : (p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) ≤
      (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 := by
    rw [hu2]
    calc ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4
        ≤ ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hle := hξ h₁ r
          have h0 : 0 ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := sq_nonneg _
          calc ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4
              = ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 *
                ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hle h0
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 *
            ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hparseval (sq_nonneg _)
      _ = (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 := by ring
  have hmul : (p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2) := by
    linarith [show (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2) =
      (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * ξ h₁)‖ ^ 2 by ring]
  exact le_of_mul_le_mul_left hmul hp_pos

lemma u2_le_p_mul_max_fourier_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r0 : ZMod p,
      ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨r0, _, hr0⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun r => ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2) Finset.univ_nonempty
  refine ⟨r0, ?_⟩
  have hcomm : (∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) =
      ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
    conv_lhs => arg 2; ext h₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hcomm]
  have hu2 := u2_eq_sum_fourier_fourth g
  have hparseval : ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    rw [parseval_eChar g]
    have hsum : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
      calc ∑ x : ZMod p, (g x) ^ 2
          ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              have h := hg x; nlinarith [sq_abs (g x), abs_nonneg (g x)]
        _ = (p : ℝ) := by simp [ZMod.card]
    nlinarith
  have hbound : (p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) ≤
      (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 := by
    rw [hu2]
    calc ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4
        ≤ ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => by
            have hle := hr0 r (Finset.mem_univ r)
            calc ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 4
                = ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 *
                  ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 *
            ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hparseval (sq_nonneg _)
      _ = (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 := by ring
  have hmul : (p : ℝ) * (∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃)) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2) := by
    linarith [show (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2) =
      (p : ℝ) ^ 2 * ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r0)‖ ^ 2 by ring]
  exact le_of_mul_le_mul_left hmul hp_pos

theorem u4_parseval_extract (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have habs_mul : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hex : ∀ h₁ h₂ : ZMod p, ∃ r0 : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        eChar (x * r0)‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod p → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := fun x =>
      habs_mul _ _ (habs_mul _ _ (habs_mul _ _ (hf _) (hf _)) (hf _)) (hf _)
    obtain ⟨r0, hr0⟩ := u2_le_p_mul_max_fourier_sq g hg
    refine ⟨r0, ?_⟩
    convert hr0 using 1
    refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
      Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g]
    have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
    have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
    have e3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
    have e4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
    have e5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
    have e6 : x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ := by ring
    have e7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
    have e8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
    have e9 : x + h₃ + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
    rw [e3, e6, e9, e1, e2, e4, e5, e7, e8]
    ring
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

theorem u5_parseval_extract (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro g1 g2 g3 g4
  have habs_mul : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hg3_bd : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x =>
    habs_mul _ _
      (habs_mul _ _ (habs_mul _ _ (hf _) (hf _)) (habs_mul _ _ (hf _) (hf _)))
      (habs_mul _ _ (habs_mul _ _ (hf _) (hf _)) (habs_mul _ _ (hf _) (hf _)))
  have hex : ∀ h₁ h₂ h₃ : ZMod p, ∃ r0 : ZMod p,
      ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * eChar (x * r0)‖ ^ 2 := by
    intro h₁ h₂ h₃
    obtain ⟨r0, hr0⟩ := u2_le_p_mul_max_fourier_sq (g3 h₁ h₂ h₃) (hg3_bd h₁ h₂ h₃)
    refine ⟨r0, ?_⟩
    convert hr0 using 1
    refine Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun h₅ _ =>
      Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g4]
    have e1 : x + h₅ + h₄ = x + h₄ + h₅ := by ring
    rw [e1]; ring
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₃ _ => hξ h₁ h₂ h₃

end CharProps

end OMA.P_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1_H2.u3_parseval_extract
