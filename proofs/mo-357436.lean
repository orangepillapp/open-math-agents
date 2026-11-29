import OMAStatements.S_mo_357436

namespace OMA.P_mo_357436

open OMA.S_mo_357436 Matrix Set

private lemma sqDot_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqDot x :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (x i)

private lemma sqDot_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : sqDot (r • x) = r ^ 2 * sqDot x := by
  simp only [sqDot, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma sqDot_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    sqDot (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [sqDot, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

private lemma sqDot_single {n : ℕ} (i : Fin n) : sqDot (Pi.single i (1 : ℝ)) = 1 := by
  simp [sqDot, dotProduct, Pi.single_apply]

lemma main_proof : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∃ f : ℝ → ℝ, ConvexOn ℝ (Ici 0) f ∧ DifferentiableOn ℝ f (Ici 0) ∧
      ∀ x : Fin n → ℝ, sqDot (A *ᵥ x) = derivWithin f (Ici 0) (sqDot x)) ↔
    ∃ c : ℝ, 0 ≤ c ∧ Aᵀ * A = c • 1 := by
  intro n A
  constructor
  · rintro ⟨f, _, _, hf⟩
    cases n with
    | zero => exact ⟨0, le_rfl, by ext i; exact Fin.elim0 i⟩
    | succ n =>
      let c : ℝ := derivWithin f (Ici 0) 1
      have hc0 : 0 ≤ c := by
        have h := hf (Pi.single 0 1)
        rw [sqDot_single] at h
        dsimp only [c]
        rw [← h]
        exact sqDot_nonneg _
      have hquad : ∀ x : Fin (n + 1) → ℝ, x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = c * sqDot x := by
        intro x
        rw [← sqDot_mulVec]
        by_cases hx : x = 0
        · subst hx; simp [sqDot]
        · have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          have hpos : 0 < sqDot x :=
            Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
          let r := Real.sqrt (sqDot x)
          have hr2 : r ^ 2 = sqDot x := Real.sq_sqrt hpos.le
          have hy1 : sqDot (r⁻¹ • x) = 1 := by
            rw [sqDot_smul, inv_pow, hr2, inv_mul_cancel₀ hpos.ne']
          have hfy := hf (r⁻¹ • x)
          rw [hy1, mulVec_smul, sqDot_smul, inv_pow, hr2] at hfy
          have hmul := congrArg (fun z => sqDot x * z) hfy
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul
          exact hmul
      refine ⟨c, hc0, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        have h := hquad (Pi.single i 1)
        simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        rw [sqDot_single, mul_one] at h
        simpa [Matrix.smul_apply, Matrix.one_apply] using h
      · have hi := hquad (Pi.single i 1)
        have hj := hquad (Pi.single j 1)
        have hij' := hquad (Pi.single i 1 + Pi.single j 1)
        rw [sqDot_single, mul_one] at hi hj
        simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi hj
        rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at hij'
        simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij'
        have hsym : (Aᵀ * A) j i = (Aᵀ * A) i j := by
          have := congrFun (congrFun (Matrix.transpose_mul Aᵀ A) i) j
          simpa [Matrix.transpose_apply] using this
        have hdot : sqDot (Pi.single i (1 : ℝ) + Pi.single j 1) = 2 := by
          rw [sqDot, dotProduct_add, add_dotProduct, add_dotProduct]
          simp [dotProduct, Pi.single_apply, hij, Ne.symm hij]
          norm_num
        rw [hdot, hi, hj, hsym] at hij'
        simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero]
        linarith
  · rintro ⟨c, hc0, hA⟩
    refine ⟨fun t => (c / 2) * t ^ 2, (convexOn_pow 2).smul (by linarith),
      ((differentiable_pow 2).const_mul (c / 2)).differentiableOn, fun x => ?_⟩
    have hd : HasDerivAt (fun t : ℝ => (c / 2) * t ^ 2) (c * sqDot x) (sqDot x) := by
      simpa using ((hasDerivAt_pow 2 (sqDot x)).const_mul (c / 2)).congr_deriv (by ring)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ (sqDot_nonneg x)),
      sqDot_mulVec, hA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sqDot]

end OMA.P_mo_357436

theorem OMA.solution : type_of% @OMA.S_mo_357436.main :=
  OMA.P_mo_357436.main_proof
