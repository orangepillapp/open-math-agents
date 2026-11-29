import OMAStatements.S_oeis_a003243

/-! Disproof: the conjectured identity fails at z^11. With a(7) = 9, a(8) = 19, a(9) = 30,
a(10) = 61, a(11) = 99 and a(12) = 198 (computed from the definition), the coefficient of z^11
on the left is a(12) - a(11) - a(10) - 2 a(9) - 6 a(8) + 14 a(7) = -10, while the right side
has degree 6. (Plouffe's series has 208 in place of a(12) = 198.) -/

namespace OMAA003243Helpers
open OMA.S_oeis_a003243

theorem v7 : a 7 = 9 := by decide
theorem v8 : a 8 = 19 := by decide
theorem v9 : a 9 = 30 := by decide
theorem v10 : a 10 = 61 := by decide
theorem v11 : a 11 = 99 := by decide
theorem v12 : a 12 = 198 := by decide

end OMAA003243Helpers

open OMAA003243Helpers OMA.S_oeis_a003243 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003243.main) := by
  intro h
  have h11 := congrArg (coeff 11) h
  have hL : ((PowerSeries.mk fun n => a (n + 1)) *
      (1 - X - X ^ 2 - 2 * X ^ 3 - 6 * X ^ 4 + 14 * X ^ 5)) =
      (PowerSeries.mk fun n => a (n + 1)) - X ^ 1 * (PowerSeries.mk fun n => a (n + 1))
        - X ^ 2 * (PowerSeries.mk fun n => a (n + 1))
        - C (2 : ℤ) * (X ^ 3 * (PowerSeries.mk fun n => a (n + 1)))
        - C (6 : ℤ) * (X ^ 4 * (PowerSeries.mk fun n => a (n + 1)))
        + C (14 : ℤ) * (X ^ 5 * (PowerSeries.mk fun n => a (n + 1))) := by
    simp only [map_ofNat]; ring
  have hR : (1 - X ^ 2 - 2 * X ^ 3 - 8 * X ^ 4 + 7 * X ^ 5 + 4 * X ^ 6 : PowerSeries ℤ) =
      X ^ 0 - X ^ 2 - C (2 : ℤ) * X ^ 3 - C (8 : ℤ) * X ^ 4 + C (7 : ℤ) * X ^ 5
        + C (4 : ℤ) * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hL, hR] at h11
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at h11
  norm_num [v7, v8, v9, v10, v11, v12] at h11
