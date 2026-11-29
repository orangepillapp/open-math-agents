import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11
import Mathlib
namespace OMA.S17b
open Finset
theorem ortho (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    ∑ ξ : ZMod p, ((ZMod.stdAddChar (N := p) (x * ξ) : ℂ) *
      (starRingEnd ℂ) (ZMod.stdAddChar (N := p) (y * ξ))) = if x = y then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar p)
  calc ∑ ξ : ZMod p, ((ZMod.stdAddChar (N := p) (x * ξ) : ℂ) *
      (starRingEnd ℂ) (ZMod.stdAddChar (N := p) (y * ξ)))
      = ∑ ξ : ZMod p, (ZMod.stdAddChar (N := p) (ξ * (x - y)) : ℂ) := by
        refine sum_congr rfl fun ξ _ => ?_
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
    _ = if x = y then (p : ℂ) else 0 := by
        rw [h]
        simp [sub_eq_zero, ZMod.card]
theorem pars (p : ℕ) [Fact p.Prime] (a : ZMod p → ℂ) :
    ∑ ξ : ZMod p, (∑ x, a x * ZMod.stdAddChar (N := p) (x * ξ)) *
      (starRingEnd ℂ) (∑ x, a x * ZMod.stdAddChar (N := p) (x * ξ))
      = p * ∑ x, a x * (starRingEnd ℂ) (a x) := by
  calc ∑ ξ : ZMod p, (∑ x, a x * ZMod.stdAddChar (N := p) (x * ξ)) *
      (starRingEnd ℂ) (∑ x, a x * ZMod.stdAddChar (N := p) (x * ξ))
      = ∑ ξ : ZMod p, ∑ x, ∑ y, (a x * (starRingEnd ℂ) (a y)) *
          ((ZMod.stdAddChar (N := p) (x * ξ) : ℂ) *
            (starRingEnd ℂ) (ZMod.stdAddChar (N := p) (y * ξ))) := by
        simp only [map_sum, map_mul, Finset.sum_mul_sum]
        exact sum_congr rfl fun ξ _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, ∑ ξ : ZMod p, (a x * (starRingEnd ℂ) (a y)) *
          ((ZMod.stdAddChar (N := p) (x * ξ) : ℂ) *
            (starRingEnd ℂ) (ZMod.stdAddChar (N := p) (y * ξ))) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, a x * (starRingEnd ℂ) (a x) * p := by
        refine sum_congr rfl fun x _ => ?_
        simp only [← Finset.mul_sum, ortho]
        simp
    _ = p * ∑ x, a x * (starRingEnd ℂ) (a x) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun x _ => by ring
end OMA.S17b
open Finset OMA.S17b in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11.H2 := by
  intro p _ g hg
  have hψ : ∀ t : ZMod p, (ZMod.stdAddChar (N := p) t : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) := by
    intro t
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [← hψ]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξ₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖) ⟨0, mem_univ _⟩
  refine ⟨ξ₀, ?_⟩
  have hU : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) =
      ∑ h : ZMod p, (∑ x : ZMod p, g x * g (x + h)) ^ 2 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sq, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => g y * g (y + h)), Finset.mul_sum]
    refine sum_congr rfl fun h2 _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [show x + h + h2 = x + h2 + h by ring]
    ring
  have h2 : ∀ ξ : ZMod p, ∑ h : ZMod p, ((∑ x : ZMod p, g x * g (x + h) : ℝ) : ℂ) *
      ZMod.stdAddChar (N := p) (h * ξ) =
      (starRingEnd ℂ) (∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)) *
        ∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ) := by
    intro ξ
    rw [map_sum, Finset.sum_mul_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => (starRingEnd ℂ) ((g x : ℂ) *
      ZMod.stdAddChar (N := p) (x * ξ)) * ((g y : ℂ) * ZMod.stdAddChar (N := p) (y * ξ)))]
    refine sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal]
    have hc : (starRingEnd ℂ) (ZMod.stdAddChar (N := p) (x * ξ) : ℂ) *
        ZMod.stdAddChar (N := p) (x * ξ) = 1 := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    rw [add_mul, AddChar.map_add_eq_mul]
    linear_combination (-((g x : ℂ) * (g (x + h) : ℂ) * ZMod.stdAddChar (N := p) (h * ξ))) * hc
  have e3 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 4
      = (p : ℝ) * ∑ h : ZMod p, (∑ x : ZMod p, g x * g (x + h)) ^ 2 := by
    have := pars p (fun h => ((∑ x : ZMod p, g x * g (x + h) : ℝ) : ℂ))
    simp only [h2, Complex.conj_ofReal] at this
    have e : ∑ ξ : ZMod p, ((‖∑ x : ZMod p, ((g x : ℝ) : ℂ) *
        ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
        ((p : ℝ) : ℂ) * ∑ h : ZMod p, (((∑ x : ZMod p, g x * g (x + h)) ^ 2 : ℝ) : ℂ) := by
      rw [show (((p : ℝ) : ℂ)) = (p : ℂ) by simp]
      rw [show (∑ h : ZMod p, (((∑ x : ZMod p, g x * g (x + h)) ^ 2 : ℝ) : ℂ)) =
        ∑ h : ZMod p, ((∑ x : ZMod p, g x * g (x + h) : ℝ) : ℂ) *
          ((∑ x : ZMod p, g x * g (x + h) : ℝ) : ℂ) from
        sum_congr rfl fun h _ => by push_cast; ring]
      rw [← this]
      refine sum_congr rfl fun ξ _ => ?_
      rw [Complex.conj_mul']
      simp only [map_pow, Complex.conj_ofReal]
      push_cast
      ring
    exact_mod_cast e
  have e4 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
    have := pars p (fun x => ((g x : ℝ) : ℂ))
    simp only [Complex.conj_ofReal] at this
    have e : ∑ ξ : ZMod p, ((‖∑ x : ZMod p, ((g x : ℝ) : ℂ) *
        ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
        ((p : ℝ) : ℂ) * ∑ x : ZMod p, ((g x ^ 2 : ℝ) : ℂ) := by
      rw [show (((p : ℝ) : ℂ)) = (p : ℂ) by simp]
      rw [show (∑ x : ZMod p, ((g x ^ 2 : ℝ) : ℂ)) = ∑ x : ZMod p, ((g x : ℝ) : ℂ) * ((g x : ℝ) : ℂ)
        from sum_congr rfl fun h _ => by push_cast; ring]
      rw [← this]
      refine sum_congr rfl fun ξ _ => ?_
      rw [Complex.mul_conj']
      push_cast
      ring
    exact_mod_cast e
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ p := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ x : ZMod p, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            have := abs_le.mp (hg x)
            nlinarith
      _ = p := by simp [ZMod.card]
  rw [hU]
  set M := ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ₀)‖ with hM
  have h5 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 4
      ≤ ∑ ξ : ZMod p, M ^ 2 *
        ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 2 := by
    refine sum_le_sum fun ξ _ => ?_
    have h := hmax ξ (mem_univ _)
    have h0 := norm_nonneg (∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ))
    have : ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg ‖∑ x : ZMod p, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (N := p) (x * ξ)‖]
  rw [← Finset.mul_sum, e3, e4] at h5
  have h6 : (p : ℝ) * ∑ h : ZMod p, (∑ x : ZMod p, g x * g (x + h)) ^ 2 ≤ (p : ℝ) * (p * M ^ 2) := by
    nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_left hg2 (mul_nonneg hp.le (sq_nonneg M))]
  exact le_of_mul_le_mul_left h6 hp
