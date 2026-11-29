import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R8.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R8.H2.R3
-- Credit: @futurum-dev

/-! Inversion q -> q / |q|^2 is injective on the nonzero points and turns the circle condition
|q|^2 = <u, q> into the unit dot-product condition <p, u> = 1, so P is the image of Sstar. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H1 := by
  classical
  intro S U h0 hle heq
  have hpos : ∀ q ∈ S, 0 < q 0 ^ 2 + q 1 ^ 2 := by
    intro q hq
    by_contra hc
    have h1 : q 0 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), not_lt.mp hc]
    have h2 : q 1 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), not_lt.mp hc]
    have h1' : q 0 = 0 := by simpa using h1
    have h2' : q 1 = 0 := by simpa using h2
    have hq0 : q = 0 := by
      ext i
      fin_cases i <;> simp [h1', h2']
    exact h0 (hq0 ▸ hq)
  have hkey : ∀ q ∈ S, ∀ u : EuclideanSpace ℝ (Fin 2),
      ((((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 0 * u 0 + ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 1 * u 1 = 1) ↔
        q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
    intro q hq u
    have hp := hpos q hq
    simp only [PiLp.smul_apply, smul_eq_mul]
    have e : (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 0 * u 0 + (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 1 * u 1
        = (q 0 ^ 2 + q 1 ^ 2)⁻¹ * (u 0 * q 0 + u 1 * q 1) := by ring
    rw [e, inv_mul_eq_one₀ hp.ne']
  have hinj : Set.InjOn (fun q : EuclideanSpace ℝ (Fin 2) => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q)
      (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb hab
    have ha' := hpos a ha
    have hb' := hpos b hb
    have e0 : (a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 0 = (b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
      simpa only [PiLp.smul_apply, smul_eq_mul] using this
    have e1 : (a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 1 = (b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
      simpa only [PiLp.smul_apply, smul_eq_mul] using this
    have hA : ((a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 0) ^ 2 + ((a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 1) ^ 2
        = (a 0 ^ 2 + a 1 ^ 2)⁻¹ := by
      have e : ((a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 0) ^ 2 + ((a 0 ^ 2 + a 1 ^ 2)⁻¹ * a 1) ^ 2
          = (a 0 ^ 2 + a 1 ^ 2)⁻¹ * ((a 0 ^ 2 + a 1 ^ 2)⁻¹ * (a 0 ^ 2 + a 1 ^ 2)) := by ring
      rw [e, inv_mul_cancel₀ ha'.ne', mul_one]
    have hB : ((b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 0) ^ 2 + ((b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 1) ^ 2
        = (b 0 ^ 2 + b 1 ^ 2)⁻¹ := by
      have e : ((b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 0) ^ 2 + ((b 0 ^ 2 + b 1 ^ 2)⁻¹ * b 1) ^ 2
          = (b 0 ^ 2 + b 1 ^ 2)⁻¹ * ((b 0 ^ 2 + b 1 ^ 2)⁻¹ * (b 0 ^ 2 + b 1 ^ 2)) := by ring
      rw [e, inv_mul_cancel₀ hb'.ne', mul_one]
    have hAB : (a 0 ^ 2 + a 1 ^ 2)⁻¹ = (b 0 ^ 2 + b 1 ^ 2)⁻¹ := by
      rw [← hA, ← hB, e0, e1]
    rw [hAB] at e0 e1
    have hne : (b 0 ^ 2 + b 1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero hb'.ne'
    have c0 : a 0 = b 0 := mul_left_cancel₀ hne e0
    have c1 : a 1 = b 1 := mul_left_cancel₀ hne e1
    ext i
    fin_cases i
    · simpa using c0
    · simpa using c1
  have hcard : ∀ u : EuclideanSpace ℝ (Fin 2),
      ((S.image (fun q : EuclideanSpace ℝ (Fin 2) => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q)).filter
        (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card
      = (S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    intro u
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    congr 1
    exact Finset.filter_congr (fun q hq => hkey q hq u)
  refine ⟨S.image (fun q : EuclideanSpace ℝ (Fin 2) => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q),
    Finset.card_image_of_injOn hinj, fun u => ?_, fun u hu => ?_⟩
  · by_cases hu : u = 0
    · subst hu
      simp
    · rw [hcard]
      exact hle u hu
  · rw [hcard]
    exact (heq u hu).2
