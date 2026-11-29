import OMAStatements.S_mo_453430

open Matrix

open OMA.S_mo_453430

lemma cast_single {n : ℕ} (j : Fin n) :
    intVector (Pi.single j 1) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst i
    simp [intVector]
  · simp [intVector, Pi.single_eq_of_ne h]

lemma intVector_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    intVector (M *ᵥ v) = intMatrix M *ᵥ intVector v := by
  ext i
  simp [intVector, intMatrix, mulVec, dotProduct, Int.cast_sum]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453430.main) := by
  intro h
  let Q : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1 / 2; 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1 / 2; 0, 1]
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
  have hQdet : Q.det = 1 := by norm_num [Q, det_fin_two]
  have hQR : Q * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, R, mul_apply, Fin.sum_univ_two]
  have hRQ : R * Q = 1 := mul_eq_one_comm.mp hQR
  have hR : Q⁻¹ = R := inv_eq_right_inv hQR
  have hRS : R * R = intMatrix S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, S, intMatrix, mul_apply, Fin.sum_univ_two]
  obtain ⟨M, N, hM, hN, hfac, hlat⟩ := h 2 Q (by rw [hQdet]; norm_num)
  let U := intMatrix M
  let V := intMatrix N
  let C := U⁻¹ * V⁻¹
  have hdetCast (A : Matrix (Fin 2) (Fin 2) ℤ) : (intMatrix A).det = (A.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det A).symm
  have hU : IsUnit U.det := by
    apply isUnit_iff_ne_zero.mpr
    change (intMatrix M).det ≠ 0
    rw [hdetCast]
    exact_mod_cast hM
  have hV : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    change (intMatrix N).det ≠ 0
    rw [hdetCast]
    exact_mod_cast hN
  have hcol (j : Fin 2) :
      ∃ x y : Fin 2 → ℤ, C.col j = Q *ᵥ intVector x + R *ᵥ intVector y := by
    have hv : C.col j ∈ imageLattice C := by
      refine ⟨Pi.single j 1, ?_⟩
      change C *ᵥ intVector (Pi.single j 1) = C.col j
      rw [cast_single, mulVec_single_one]
    rw [← hlat] at hv
    simpa only [sumLattice, Set.mem_ofPred_eq, hR] using hv
  choose x y hxy using hcol
  let Z : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (x j + S *ᵥ y j) i
  have hZ : R * C = intMatrix Z := by
    ext i j
    have hc : (R * C).col j = R *ᵥ C.col j := by
      simp only [← mulVec_single_one, mulVec_mulVec]
    rw [hxy, mulVec_add, mulVec_mulVec, mulVec_mulVec, hRQ, one_mulVec, hRS,
      ← intVector_mulVec] at hc
    change (R * C) i j = ((x j i + (S *ᵥ y j) i : ℤ) : ℚ)
    simpa only [col_apply, Pi.add_apply, intVector, Int.cast_add] using congrFun hc i
  have hI : V * U * Q * (R * C) = 1 := by
    rw [mul_assoc (V * U) Q, ← mul_assoc Q R, hQR, one_mul]
    dsimp only [C]
    rw [mul_assoc V U, mul_nonsing_inv_cancel_left _ _ hU, mul_nonsing_inv _ hV]
  have hprodRat := congrArg det hI
  rw [hZ, det_mul, det_mul, det_mul, hQdet, mul_one, det_one] at hprodRat
  change (intMatrix N).det * (intMatrix M).det * (intMatrix Z).det = 1 at hprodRat
  simp only [hdetCast] at hprodRat
  have hprod : N.det * M.det * Z.det = 1 := by exact_mod_cast hprodRat
  have hNu : IsUnit N.det := isUnit_iff_dvd_one.2 ⟨M.det * Z.det, by
    rw [← mul_assoc, hprod]⟩
  have hinv : V⁻¹ = intMatrix (N⁻¹) := by
    apply inv_eq_right_inv
    change N.map (Int.castRingHom ℚ) * (N⁻¹).map (Int.castRingHom ℚ) = 1
    rw [← Matrix.map_mul (f := Int.castRingHom ℚ), mul_nonsing_inv _ hNu]
    simp
  have hhalf : (Q 0 1).den = 2 := by norm_num [Q]
  have hint : (Q 0 1).den = 1 := by
    rw [hfac, hinv]
    change ((M.map (Int.castRingHom ℚ) * (N⁻¹).map (Int.castRingHom ℚ)) 0 1).den = 1
    rw [← Matrix.map_mul (f := Int.castRingHom ℚ)]
    exact Rat.den_intCast _
  omega
