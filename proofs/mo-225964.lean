import OMAStatements.S_mo_225964
import Mathlib

-- Problem: mo-225964, a criterion for normality of the equalizer of two group homomorphisms
-- Upstream: formal-conjectures statements/mo-225964.lean:0 (declaration OMA.S_mo_225964.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a lemma-style statement extracted from MathOverflow question 225964.
-- As stated it is an elementary exercise in group theory (a direct computation with conjugates);
-- no new result is claimed.
--
-- Proof idea. The equalizer E of f and g is normal iff a x a^-1 lies in E for all x in E and all a.
-- With h = f x = g x this says f(a) h f(a)^-1 = g(a) h g(a)^-1, which is equivalent to
-- g(a)^-1 f(a) commuting with h (lemma key).

namespace OMA.MO225964

/-- The conjugation identity behind the criterion: with `h = f x = g x`, the element `a x a⁻¹`
lies in the equalizer iff `(g a)⁻¹ * f a` commutes with `h`. -/
theorem key {H : Type} [Group H] (p q h : H) :
    p * h * p⁻¹ = q * h * q⁻¹ ↔ Commute (q⁻¹ * p) h := by
  constructor
  · intro e
    show q⁻¹ * p * h = h * (q⁻¹ * p)
    have e1 : p * h = q * h * q⁻¹ * p := by
      rw [← e]
      group
    calc q⁻¹ * p * h = q⁻¹ * (p * h) := by group
      _ = q⁻¹ * (q * h * q⁻¹ * p) := by rw [e1]
      _ = h * (q⁻¹ * p) := by group
  · intro e
    have e1 : q⁻¹ * p * h = h * (q⁻¹ * p) := e
    calc p * h * p⁻¹ = q * (q⁻¹ * p * h) * p⁻¹ := by group
      _ = q * (h * (q⁻¹ * p)) * p⁻¹ := by rw [e1]
      _ = q * h * q⁻¹ := by group

end OMA.MO225964

theorem OMA.solution : type_of% @OMA.S_mo_225964.main := by
  intro G H _ _ f g
  constructor
  · intro hN a x hx
    have h1 : a * x * a⁻¹ ∈ f.eqLocus g := hN.conj_mem x hx a
    have h2 : f (a * x * a⁻¹) = g (a * x * a⁻¹) := h1
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← hx] at h2
    exact (OMA.MO225964.key (f a) (g a) (f x)).mp h2
  · intro hC
    refine ⟨fun x hx a => ?_⟩
    have hx' : f x = g x := hx
    show f (a * x * a⁻¹) = g (a * x * a⁻¹)
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← hx']
    exact (OMA.MO225964.key (f a) (g a) (f x)).mpr (hC a x hx')
