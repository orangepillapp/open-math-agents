import OMAStatements.S_oeis_a381670

namespace OMA.S_oeis_a381670

/-- Rationals whose reduced denominators divide powers of two. -/
private def dyadic : Subring ℚ where
  carrier := {q | ∃ k : ℕ, q.den ∣ 2 ^ k}
  zero_mem' := ⟨0, by decide⟩
  one_mem' := ⟨0, by decide⟩
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, (Rat.add_den_dvd x y).trans (pow_add 2 i j ▸ mul_dvd_mul hi hj)⟩
  neg_mem' := by
    rintro x ⟨i, hi⟩
    exact ⟨i, by simpa only [Rat.neg_den] using hi⟩
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, (Rat.mul_den_dvd x y).trans (pow_add 2 i j ▸ mul_dvd_mul hi hj)⟩

private lemma half_mem_dyadic : (2 : ℚ)⁻¹ ∈ dyadic := by
  refine ⟨1, ?_⟩
  have h : (2 : ℚ)⁻¹.den = 2 := Rat.inv_natCast_den_of_pos (a := 2) (by decide)
  simpa only [h, pow_one] using (dvd_rfl : 2 ∣ (2 : ℕ))

private lemma composition_coeff_mem_dyadic {p : Polynomial ℚ}
    (hp : p ∈ Polynomial.lifts dyadic.subtype) (n : ℕ) :
    (p.comp p).coeff n ∈ dyadic := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).mp hp
  rw [← Polynomial.map_comp, Polynomial.coeff_map]
  exact ((q.comp q).coeff n).property

private lemma coefficient_mem_dyadic (n : ℕ) : coefficient n ∈ dyadic := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coefficient]
    split
    · rename_i hn
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl
      · exact dyadic.zero_mem
      · exact dyadic.one_mem
    · rename_i hn
      let p : Polynomial ℚ :=
        ∑ i : Fin n, Polynomial.monomial i.val (coefficient i.val)
      have hp : p ∈ Polynomial.lifts dyadic.subtype := by
        apply sum_mem
        intro i _
        exact Polynomial.monomial_mem_lifts _ ⟨⟨coefficient i.val, ih i.val i.isLt⟩, rfl⟩
      rw [div_eq_mul_inv]
      exact dyadic.mul_mem
        (dyadic.sub_mem (ih (n - 1) (by omega)) (composition_coeff_mem_dyadic hp n))
        half_mem_dyadic

end OMA.S_oeis_a381670

theorem OMA.solution : type_of% @OMA.S_oeis_a381670.main := by
  intro n
  obtain ⟨m, hm⟩ := OMA.S_oeis_a381670.coefficient_mem_dyadic n
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  exact ⟨k, hk⟩
