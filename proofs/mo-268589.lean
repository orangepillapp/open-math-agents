import OMAStatements.S_mo_268589
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Module

open scoped TensorProduct

private theorem send_nonzero {W : Type*} [AddCommGroup W] [Module ℂ W] {w u : W}
    (hw : w ≠ 0) (hu : u ≠ 0) : ∃ g : W ≃ₗ[ℂ] W, g w = u := by
  let e₁ := LinearEquiv.toSpanNonzeroSingleton ℂ W w hw
  let e₂ := LinearEquiv.toSpanNonzeroSingleton ℂ W u hu
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e₁.symm.trans e₂)
  have he₁ : (e₁ 1 : W) = w := by simp [e₁, LinearEquiv.toSpanNonzeroSingleton_apply]
  have he₂ : (e₂ 1 : W) = u := by simp [e₂, LinearEquiv.toSpanNonzeroSingleton_apply]
  refine ⟨g, ?_⟩
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he₁, he₂] using (hg (e₁ 1)).symm

theorem OMA.solution : type_of% @OMA.S_mo_268589.main := by
  intro V W _ _ _ _ f hcomm
  by_cases hn : ∃ w : W, w ≠ 0
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
    let J : V →ₗ[ℂ] V ⊗[ℂ] W := (TensorProduct.mk ℂ V W).flip w
    let K : V ⊗[ℂ] W →ₗ[ℂ] V :=
      (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map LinearMap.id φ)
    have hJ (v : V) : J v = v ⊗ₜ[ℂ] w := rfl
    have hK (v : V) (u : W) : K (v ⊗ₜ[ℂ] u) = φ u • v := by simp [K]
    have hKJ (v : V) : K (J v) = v := by rw [hJ, hK, hφ, one_smul]
    -- The involution acting as -1 on the chosen line and as 1 on the kernel of φ.
    let R : W →ₗ[ℂ] W := LinearMap.id - (2 : ℂ) • φ.smulRight w
    have hR (x : W) : R x = x - (2 * φ x) • w := by simp [R, mul_smul]
    have hinv : Function.Involutive R := by
      intro x
      rw [hR, hR]
      simp only [map_sub, map_smul, hφ, smul_eq_mul, mul_one]
      module
    let g : W ≃ₗ[ℂ] W := { R with invFun := R, left_inv := hinv, right_inv := hinv }
    let G := TensorProduct.congr (LinearEquiv.refl ℂ V) g
    have hG : G.toLinearMap = LinearMap.id - (2 : ℂ) • J.comp K := by
      apply TensorProduct.ext'
      intro v u
      change G (v ⊗ₜ[ℂ] u) = (v ⊗ₜ[ℂ] u) - (2 : ℂ) • J (K (v ⊗ₜ[ℂ] u))
      simp only [G, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hJ, hK]
      change (v ⊗ₜ[ℂ] R u) = (v ⊗ₜ[ℂ] u) - (2 : ℂ) • ((φ u • v) ⊗ₜ[ℂ] w)
      rw [hR, TensorProduct.tmul_sub, TensorProduct.tmul_smul, mul_smul,
        TensorProduct.smul_tmul']
    have hG' (z : V ⊗[ℂ] W) : G z = z - (2 : ℂ) • J (K z) :=
      LinearMap.congr_fun hG z
    have hproj (z : V ⊗[ℂ] W) : f (J (K z)) = J (K (f z)) := by
      have hz : f (G z) = G (f z) := hcomm g z
      rw [hG', hG', map_sub, map_smul] at hz
      exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) (sub_right_inj.mp hz)
    let H : V →ₗ[ℂ] V := K.comp (f.toLinearMap.comp J)
    have hline (v : V) : f (J v) = J (H v) := by
      change f (J v) = J (K (f (J v)))
      simpa only [hKJ] using hproj (J v)
    have htmul (v : V) (u : W) : f (v ⊗ₜ[ℂ] u) = H v ⊗ₜ[ℂ] u := by
      by_cases hu : u = 0
      · simp [hu]
      obtain ⟨a, ha⟩ := send_nonzero hw hu
      have hc := hcomm a (J v)
      rw [hline] at hc
      simpa only [hJ, TensorProduct.congr_tmul, LinearEquiv.refl_apply, ha] using hc
    have hKf : K.comp f.toLinearMap = H.comp K := by
      apply TensorProduct.ext'
      intro v u
      change K (f (v ⊗ₜ[ℂ] u)) = H (K (v ⊗ₜ[ℂ] u))
      rw [htmul, hK, hK, map_smul]
    have hinj : Function.Injective H := by
      intro v v' hv
      have hEq : f (J v) = f (J v') := by rw [hline, hline, hv]
      simpa only [hKJ] using congrArg K (f.injective hEq)
    have hsurj : Function.Surjective H := by
      intro v
      obtain ⟨z, hz⟩ := f.surjective (J v)
      refine ⟨K z, ?_⟩
      have hEq : K (f z) = H (K z) := LinearMap.congr_fun hKf z
      rw [← hEq, hz, hKJ]
    refine ⟨LinearEquiv.ofBijective H ⟨hinj, hsurj⟩, ?_⟩
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro v u
    change f (v ⊗ₜ[ℂ] u) = TensorProduct.congr (LinearEquiv.ofBijective H ⟨hinj, hsurj⟩)
      (LinearEquiv.refl ℂ W) (v ⊗ₜ[ℂ] u)
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    exact htmul v u
  · have hzero (u : W) : u = 0 := by
      by_contra h
      exact hn ⟨u, h⟩
    refine ⟨LinearEquiv.refl ℂ V, ?_⟩
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro v u
    simp [hzero u]
