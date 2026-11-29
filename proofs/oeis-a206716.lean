import OMAStatements.S_oeis_a206716

namespace OMA.A206716Proof

open OMA.S_oeis_a206716

private lemma eval_foldr_two (l : List ℕ) :
    (l.foldr (fun (d : ℕ) p => Polynomial.C (d : ℤ) + Polynomial.X * p) 0).eval (2 : ℤ) =
      ((Nat.ofDigits 2 l : ℕ) : ℤ) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [List.foldr_cons, Nat.ofDigits, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih]
    push_cast; ring

private lemma binPoly_eval_two (n : ℕ) : (binPoly n).eval (2 : ℤ) = (n : ℤ) := by
  unfold binPoly
  rw [eval_foldr_two, Nat.ofDigits_digits]

private lemma dvd_X_sq_add_one_of_aeval_I {P : Polynomial ℤ}
    (hI : Polynomial.aeval Complex.I P = 0) :
    (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ∣ P := by
  set D : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hmon : D.Monic := by
    have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
    dsimp only [D]; rw [h1]
    exact Polynomial.monic_X_pow_add_C 1 (by omega)
  set q := P /ₘ D
  set r := P %ₘ D
  have hdiv : r + D * q = P := Polynomial.modByMonic_add_div P D
  have hDI : Polynomial.aeval Complex.I D = 0 := by
    simp [D, Complex.I_sq]
  have hrI : Polynomial.aeval Complex.I r = 0 := by
    have h := congrArg (Polynomial.aeval Complex.I) hdiv
    rw [map_add, map_mul, hDI, zero_mul, add_zero, hI] at h
    exact h
  have hr_deg : r.degree < ((2 : ℕ) : WithBot ℕ) := by
    have h1 := Polynomial.degree_modByMonic_lt P hmon
    have hDdeg : D.degree = ((2 : ℕ) : WithBot ℕ) := by
      dsimp only [D]
      have h1C : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
      rw [h1C, Polynomial.degree_X_pow_add_C (by omega)]
    rwa [hDdeg] at h1
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        apply Polynomial.coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (by omega : 2 ≤ k'' + 2))
  rw [hr_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hrI
  have hre := congrArg Complex.re hrI
  have him := congrArg Complex.im hrI
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.add_im, Complex.mul_im, Complex.zero_im, eq_intCast, Complex.intCast_re,
    Complex.intCast_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  have hc0 : r.coeff 0 = 0 := Int.cast_eq_zero.mp hre
  have hc1 : r.coeff 1 = 0 := Int.cast_eq_zero.mp him
  have hr0 : r = 0 := by rw [hr_eq, hc0, hc1]; simp
  rw [hr0, zero_add] at hdiv
  exact ⟨q, hdiv.symm⟩

theorem main_proof :
    ∀ n : ℕ, IsA206715 n → ∃ m : ℤ, (n : ℚ) / 5 = (m : ℚ) := by
  intro n ⟨_, hI⟩
  rcases dvd_X_sq_add_one_of_aeval_I hI with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval (2 : ℤ)) hq
  rw [binPoly_eval_two, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  refine ⟨q.eval (2 : ℤ), ?_⟩
  have hevz : (n : ℤ) = 5 * q.eval (2 : ℤ) := by linarith
  have hevq : (n : ℚ) = 5 * ((q.eval (2 : ℤ) : ℤ) : ℚ) := by exact_mod_cast hevz
  rw [hevq]
  ring

end OMA.A206716Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a206716.main :=
  OMA.A206716Proof.main_proof
