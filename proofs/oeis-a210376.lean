import OMAStatements.S_oeis_a210376
import Mathlib

/-!
# A210376: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 4*X^1 + 6*X^2 - 4*X^3 + X^4`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 6` of the generating-function identity says that
`a 6 - 4 a 5 + 6 a 4 - 4 a 3 + a 2 = 6`,
while the recurrence at `n = 6` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a210376 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210376.main) := by
  rintro ⟨h, -, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 6) h
  simp [show (1 - X) ^ 4 = (1 - 4*X^1 + 6*X^2 - 4*X^3 + X^4 : ℤ⟦X⟧) by ring, mul_add, mul_sub,
    ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 6 (by norm_num)]
