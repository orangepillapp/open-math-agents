import OMAStatements.S_mo_326021

open Polynomial OMA.S_mo_326021

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326021.main) := by
  intro h
  have hdet : (gram 1 1 1 (-1) 2 2).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := 3) (by decide)
    funext k
    fin_cases k
    · rfl
    · rfl
    · change (1 : ℂ) = gramEntry (-1)
      norm_num [gramEntry]
    · change gramEntry (-1) = (1 : ℂ)
      norm_num [gramEntry]
  obtain ⟨t, ht, hp, hd⟩ :=
    (h 1 1 1 (-1) 2 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 hdet
  have hpoly : gramPolynomial 1 1 1 (-1) 2 2 = 2 * X^3 + 8 * X := by
    norm_num [gramPolynomial, C_neg, C_ofNat] <;> ring
  rw [hpoly] at hp hd
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow] at hp hd
  have ht0 : (16 : ℂ) * t = 0 := by linear_combination 3 * hp - t * hd
  exact ht ((mul_eq_zero.mp ht0).resolve_left (by norm_num))
