import OMAStatements.S_oeis_a025248
open PowerSeries Finset Finset.Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a025248.main := by
  intro a _ _ _ _ n hn
  set G : ℚ⟦X⟧ := X * .mk (a ∘ .succ)
  have hQ : G * G = X * G + G - X - X ^ 3 - X ^ 3 := by
    ext n
    rcases n with _ | _ | _ | _ | m
    iterate 4 norm_num [coeff_mul, sum_antidiagonal_succ, G, coeff_X, *]
    rw [coeff_mul, sum_antidiagonal_succ]
    iterate 3 rw [sum_antidiagonal_succ']
    simp [G, coeff_X, *, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    grind
  have hD := congrArg (d⁄dX ℚ) hQ
  simp [Derivation.leibniz] at hD
  set D := d⁄dX ℚ G
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := congrArg (coeff (m+4)) (by linear_combination (2*G-1-X)*hD - (4*D-2)*hQ : D + G + X * (X * (D + 12 • G - X * 8 • D) - 2 • D - G) = 1 - X + 6 • X^2 + 2 • X^3)
  simp [coeff_X, G, D, -nsmul_eq_mul, coeff_derivative] at this ⊢
  linear_combination this
