import OMAStatements.S_oeis_a165204

namespace OMA.S_oeis_a165204

open PowerSeries Matrix
open scoped BigOperators

/-! ### Part 1: Catalan series identity and substitution at `g = X / (1 + X)^2` -/

private lemma coeff_mul_range (F G : ℚ⟦X⟧) (p : ℕ) :
    PowerSeries.coeff p (F * G) =
      ∑ k ∈ Finset.range (p + 1), PowerSeries.coeff k F * PowerSeries.coeff (p - k) G := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G) p

private lemma catalanSeries_eq : catalanSeries = 1 + X * catalanSeries ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [catalanSeries]
  | succ n =>
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul, sq,
      coeff_mul_range]
    simp only [catalanSeries, coeff_mk, catalan_succ']
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) n]
    push_cast
    rfl

private lemma one_add_X_mul_inv : ((1 : ℚ⟦X⟧) + X) * ((1 : ℚ⟦X⟧) + X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) + X) (by simp)

private lemma one_sub_X_sub_X2_mul_inv :
    ((1 : ℚ⟦X⟧) - X - X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) - X - X ^ 2) (by simp)

private lemma one_sub_X_cat3_mul_inv :
    ((1 : ℚ⟦X⟧) - X * catalanSeries ^ 3) * ((1 : ℚ⟦X⟧) - X * catalanSeries ^ 3)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) - X * catalanSeries ^ 3) (by simp)

private noncomputable def gSer : ℚ⟦X⟧ := X * ((1 : ℚ⟦X⟧) + X)⁻¹ ^ 2

private noncomputable def phiSer : ℚ⟦X⟧ := (1 - X - X ^ 2) * ((1 : ℚ⟦X⟧) + X)⁻¹

private noncomputable def BSer : ℚ⟦X⟧ :=
  (1 + X) * (1 + 3 * X + X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹

private lemma gSer_mul_sq : gSer * (1 + X) ^ 2 = X := by
  unfold gSer
  calc X * ((1 : ℚ⟦X⟧) + X)⁻¹ ^ 2 * (1 + X) ^ 2
      = X * (((1 : ℚ⟦X⟧) + X) * ((1 : ℚ⟦X⟧) + X)⁻¹) ^ 2 := by ring
    _ = X := by rw [one_add_X_mul_inv]; ring

private lemma phiSer_mul_one_add_X : phiSer * (1 + X) = 1 - X - X ^ 2 := by
  unfold phiSer
  calc (1 - X - X ^ 2) * ((1 : ℚ⟦X⟧) + X)⁻¹ * (1 + X)
      = (1 - X - X ^ 2) * (((1 : ℚ⟦X⟧) + X) * ((1 : ℚ⟦X⟧) + X)⁻¹) := by ring
    _ = 1 - X - X ^ 2 := by rw [one_add_X_mul_inv]; ring

private lemma phiSer_mul_BSer : phiSer * BSer = 1 + 3 * X + X ^ 2 := by
  unfold phiSer BSer
  calc (1 - X - X ^ 2) * ((1 : ℚ⟦X⟧) + X)⁻¹ *
        ((1 + X) * (1 + 3 * X + X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹)
      = (1 + 3 * X + X ^ 2) *
          (((1 : ℚ⟦X⟧) + X) * ((1 : ℚ⟦X⟧) + X)⁻¹) *
          (((1 : ℚ⟦X⟧) - X - X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹) := by ring
    _ = 1 + 3 * X + X ^ 2 := by
        rw [one_add_X_mul_inv, one_sub_X_sub_X2_mul_inv]; ring

private lemma coeff_gSer_pow_eq_zero {p i : ℕ} (h : p < i) :
    PowerSeries.coeff p (gSer ^ i) = 0 := by
  have h1 : gSer ^ i = X ^ i * (((1 : ℚ⟦X⟧) + X)⁻¹ ^ 2) ^ i := by
    unfold gSer; ring
  rw [h1, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ i ≤ p by omega]

private lemma coeff_phi_gSer_pow_eq_zero {p i : ℕ} (h : p < i) :
    PowerSeries.coeff p (phiSer * gSer ^ i) = 0 := by
  have h1 : phiSer * gSer ^ i = X ^ i * (phiSer * (((1 : ℚ⟦X⟧) + X)⁻¹ ^ 2) ^ i) := by
    unfold gSer; ring
  rw [h1, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ i ≤ p by omega]

private lemma constantCoeff_one_add_X_inv :
    PowerSeries.constantCoeff (((1 : ℚ⟦X⟧) + X)⁻¹) = 1 := by
  have h0 := congrArg PowerSeries.constantCoeff one_add_X_mul_inv
  simp only [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul] at h0
  exact h0

private lemma coeff_phi_gSer_pow_diag (i : ℕ) :
    PowerSeries.coeff i (phiSer * gSer ^ i) = 1 := by
  have h1 : phiSer * gSer ^ i = X ^ i * (phiSer * (((1 : ℚ⟦X⟧) + X)⁻¹ ^ 2) ^ i) := by
    unfold gSer; ring
  rw [h1, PowerSeries.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  simp [phiSer]

private noncomputable def evalG (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun p =>
    ∑ i ∈ Finset.range (p + 1), PowerSeries.coeff i F * PowerSeries.coeff p (gSer ^ i)

private lemma evalG_one : evalG 1 = 1 := by
  ext p
  simp only [evalG, coeff_mk, coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h

private lemma evalG_X : evalG X = gSer := by
  ext p
  simp only [evalG, coeff_mk]
  cases p with
  | zero =>
    simp [gSer]
  | succ p =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i _ hi
      rw [PowerSeries.coeff_X, if_neg hi, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma evalG_add (F G : ℚ⟦X⟧) : evalG (F + G) = evalG F + evalG G := by
  ext p
  simp only [evalG, map_add, coeff_mk, add_mul, Finset.sum_add_distrib]

private lemma evalG_sub (F G : ℚ⟦X⟧) : evalG (F - G) = evalG F - evalG G := by
  ext p
  simp only [evalG, map_sub, coeff_mk, sub_mul, Finset.sum_sub_distrib]

private lemma evalG_mul (F G : ℚ⟦X⟧) : evalG (F * G) = evalG F * evalG G := by
  ext p
  rw [coeff_mul_range]
  simp only [evalG, coeff_mk]
  have hL :
      ∑ k ∈ Finset.range (p + 1),
          PowerSeries.coeff k (F * G) * PowerSeries.coeff p (gSer ^ k) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
          PowerSeries.coeff a F * PowerSeries.coeff b G * PowerSeries.coeff p (gSer ^ (a + b)) := by
    have h1 : ∀ k ∈ Finset.range (p + 1),
        PowerSeries.coeff k (F * G) * PowerSeries.coeff p (gSer ^ k) =
        ∑ a ∈ Finset.range (k + 1),
          PowerSeries.coeff a F * PowerSeries.coeff (k - a) G *
            PowerSeries.coeff p (gSer ^ (a + (k - a))) := by
      intro k _
      rw [coeff_mul_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [show a + (k - a) = k by omega]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_sigma' (Finset.range (p + 1)) (fun k => Finset.range (k + 1))
      (fun k a => PowerSeries.coeff a F * PowerSeries.coeff (k - a) G *
        PowerSeries.coeff p (gSer ^ (a + (k - a)))), ← Finset.sum_product']
    set T := ((Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter fun ab => ab.1 + ab.2 ≤ p)
    have hbij :
        ∑ s ∈ (Finset.range (p + 1)).sigma (fun k => Finset.range (k + 1)),
          PowerSeries.coeff s.2 F * PowerSeries.coeff (s.1 - s.2) G *
            PowerSeries.coeff p (gSer ^ (s.2 + (s.1 - s.2))) =
        ∑ ab ∈ T,
          PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G *
            PowerSeries.coeff p (gSer ^ (ab.1 + ab.2)) := by
      refine Finset.sum_nbij' (fun s => (s.2, s.1 - s.2)) (fun ab => ⟨ab.1 + ab.2, ab.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ab hab
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        rcases s with ⟨k, a⟩
        dsimp only at hs ⊢
        ext
        · dsimp; omega
        · simp
      · intro ab _
        ext <;> simp
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
    simp only [T, Finset.mem_filter] at hnot
    have hgt : p < ab.1 + ab.2 := by
      have : ¬ ab.1 + ab.2 ≤ p := fun h => hnot ⟨hab, h⟩
      omega
    rw [coeff_gSer_pow_eq_zero hgt, mul_zero]
  have hR :
      ∑ u ∈ Finset.range (p + 1),
          (∑ i ∈ Finset.range (u + 1), PowerSeries.coeff i F * PowerSeries.coeff u (gSer ^ i)) *
          (∑ j ∈ Finset.range (p - u + 1), PowerSeries.coeff j G * PowerSeries.coeff (p - u) (gSer ^ j)) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
          PowerSeries.coeff a F * PowerSeries.coeff b G * PowerSeries.coeff p (gSer ^ (a + b)) := by
    have hpad : ∀ u ∈ Finset.range (p + 1),
        (∑ i ∈ Finset.range (u + 1), PowerSeries.coeff i F * PowerSeries.coeff u (gSer ^ i)) *
        (∑ j ∈ Finset.range (p - u + 1), PowerSeries.coeff j G * PowerSeries.coeff (p - u) (gSer ^ j)) =
        (∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a F * PowerSeries.coeff u (gSer ^ a)) *
        (∑ b ∈ Finset.range (p + 1), PowerSeries.coeff b G * PowerSeries.coeff (p - u) (gSer ^ b)) := by
      intro u hu
      rw [Finset.mem_range] at hu
      congr 1
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        rw [Finset.mem_range] at hi
        rw [coeff_gSer_pow_eq_zero (by omega), mul_zero]
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        rw [coeff_gSer_pow_eq_zero (by omega), mul_zero]
    rw [Finset.sum_congr rfl hpad]
    have hexp : ∀ u ∈ Finset.range (p + 1),
        (∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a F * PowerSeries.coeff u (gSer ^ a)) *
        (∑ b ∈ Finset.range (p + 1), PowerSeries.coeff b G * PowerSeries.coeff (p - u) (gSer ^ b)) =
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
          PowerSeries.coeff a F * PowerSeries.coeff b G *
            (PowerSeries.coeff u (gSer ^ a) * PowerSeries.coeff (p - u) (gSer ^ b)) := by
      intro u _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, pow_add, coeff_mul_range]
  rw [hL, hR]

private lemma evalG_pow (F : ℚ⟦X⟧) (k : ℕ) : evalG (F ^ k) = (evalG F) ^ k := by
  induction k with
  | zero => simp [evalG_one]
  | succ k ih => rw [pow_succ, pow_succ, evalG_mul, ih]

private lemma evalG_catalan : evalG catalanSeries = 1 + X := by
  set Cg := evalG catalanSeries
  have hCg_eq : Cg = 1 + gSer * Cg ^ 2 := by
    have h := congrArg evalG catalanSeries_eq
    simp only [evalG_add, evalG_one, evalG_mul, evalG_X, evalG_pow] at h
    exact h
  have h1X_eq : (1 : ℚ⟦X⟧) + X = 1 + gSer * (1 + X) ^ 2 := by
    rw [gSer_mul_sq]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg0 : PowerSeries.coeff 0 gSer = 0 := by simp [gSer]
    cases n with
    | zero =>
      have h1 := congrArg (PowerSeries.coeff 0) hCg_eq
      have h2 := congrArg (PowerSeries.coeff 0) h1X_eq
      rw [map_add, coeff_mul_range, Finset.sum_range_one, hg0, zero_mul, add_zero] at h1
      rw [map_add, map_add, coeff_mul_range, Finset.sum_range_one, hg0, zero_mul, add_zero] at h2
      rw [h1, map_add, h2]
    | succ n =>
      have h1 := congrArg (PowerSeries.coeff (n + 1)) hCg_eq
      have h2 := congrArg (PowerSeries.coeff (n + 1)) h1X_eq
      rw [h1, h2, map_add, map_add, coeff_mul_range, coeff_mul_range]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · rw [hk0, hg0, zero_mul, zero_mul]
      · congr 1
        rw [sq, sq, coeff_mul_range, coeff_mul_range]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ih j (by omega), ih (n + 1 - k - j) (by omega)]

private lemma evalG_bSeries : evalG bSeries = BSer := by
  have hb_mul : bSeries * (1 - X * catalanSeries ^ 3) = (1 + X) * catalanSeries ^ 3 := by
    unfold bSeries
    calc (1 + X) * catalanSeries ^ 3 * (1 - X * catalanSeries ^ 3)⁻¹ *
          (1 - X * catalanSeries ^ 3)
        = (1 + X) * catalanSeries ^ 3 *
            ((1 - X * catalanSeries ^ 3) * (1 - X * catalanSeries ^ 3)⁻¹) := by ring
      _ = (1 + X) * catalanSeries ^ 3 := by rw [one_sub_X_cat3_mul_inv]; ring
  have h := congrArg evalG hb_mul
  simp only [evalG_mul, evalG_sub, evalG_add, evalG_one, evalG_X, evalG_pow,
    evalG_catalan] at h
  have hg3 : gSer * (1 + X) ^ 3 = X * (1 + X) := by
    calc gSer * (1 + X) ^ 3 = (gSer * (1 + X) ^ 2) * (1 + X) := by ring
      _ = X * (1 + X) := by rw [gSer_mul_sq]
  have hL : (1 : ℚ⟦X⟧) - gSer * (1 + X) ^ 3 = 1 - X - X ^ 2 := by
    rw [hg3]; ring
  have hR : ((1 : ℚ⟦X⟧) + gSer) * (1 + X) ^ 3 = (1 + X) * (1 + 3 * X + X ^ 2) := by
    calc ((1 : ℚ⟦X⟧) + gSer) * (1 + X) ^ 3
        = (1 + X) ^ 3 + gSer * (1 + X) ^ 3 := by ring
      _ = (1 + X) ^ 3 + X * (1 + X) := by rw [hg3]
      _ = (1 + X) * (1 + 3 * X + X ^ 2) := by ring
  rw [hL, hR] at h
  have hmul := congrArg (· * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹) h
  calc evalG bSeries
      = evalG bSeries * ((1 - X - X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹) := by
        rw [one_sub_X_sub_X2_mul_inv, mul_one]
    _ = evalG bSeries * (1 - X - X ^ 2) * ((1 : ℚ⟦X⟧) - X - X ^ 2)⁻¹ := by ring
    _ = BSer := hmul

private lemma coeff_mul_evalG (A F : ℚ⟦X⟧) (p : ℕ) :
    PowerSeries.coeff p (A * evalG F) =
      ∑ i ∈ Finset.range (p + 1), PowerSeries.coeff i F * PowerSeries.coeff p (A * gSer ^ i) := by
  rw [coeff_mul_range]
  have hpad : ∀ u ∈ Finset.range (p + 1),
      PowerSeries.coeff u A * PowerSeries.coeff (p - u) (evalG F) =
      ∑ i ∈ Finset.range (p + 1),
        PowerSeries.coeff i F * (PowerSeries.coeff u A * PowerSeries.coeff (p - u) (gSer ^ i)) := by
    intro u hu
    rw [Finset.mem_range] at hu
    simp only [evalG, coeff_mk]
    have hsub :
        ∑ i ∈ Finset.range (p - u + 1), PowerSeries.coeff i F * PowerSeries.coeff (p - u) (gSer ^ i) =
        ∑ i ∈ Finset.range (p + 1), PowerSeries.coeff i F * PowerSeries.coeff (p - u) (gSer ^ i) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
      rw [Finset.mem_range] at hi
      rw [coeff_gSer_pow_eq_zero (by omega), mul_zero]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, coeff_mul_range]

/-! ### Part 2: Exact congruence `R * H_b * Rᵀ = Z` via finite difference uniqueness -/

private noncomputable def RCoeff (p i : ℕ) : ℚ :=
  PowerSeries.coeff p (phiSer * gSer ^ i)

private noncomputable def MVal (p q : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
    RCoeff p i * b (i + j) * RCoeff q j

private def ZVal (p q : ℕ) : ℚ :=
  if p = 0 ∧ q = 0 then 1
  else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then 3
  else if p = 1 ∧ q = 1 then 4
  else if p = q then 5
  else if p + 1 = q ∨ q + 1 = p then 4
  else if p + 2 = q ∨ q + 2 = p then 1
  else 0

private lemma MVal_zero_right (p : ℕ) : MVal p 0 = ZVal p 0 := by
  unfold MVal
  simp only [zero_add, Finset.sum_range_one, add_zero]
  have hR0 : RCoeff 0 0 = 1 := coeff_phi_gSer_pow_diag 0
  rw [hR0]
  have hsum :
      ∑ i ∈ Finset.range (p + 1), RCoeff p i * b i * 1 =
        PowerSeries.coeff p (phiSer * evalG bSeries) := by
    rw [coeff_mul_evalG]
    refine Finset.sum_congr rfl fun i _ => by unfold RCoeff b; ring
  rw [hsum, evalG_bSeries, phiSer_mul_BSer]
  have h3 : (1 : ℚ⟦X⟧) + 3 * X + X ^ 2 = 1 + PowerSeries.C 3 * X + X ^ 2 := by
    simp only [map_ofNat]
  rw [h3]
  rcases p with _ | _ | _ | p
  · simp [ZVal]
  · simp [ZVal]
  · simp [ZVal, PowerSeries.coeff_X_pow]
  · simp [ZVal, PowerSeries.coeff_X_pow]

private lemma MVal_symm (p q : ℕ) : MVal p q = MVal q p := by
  unfold MVal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm i j]; ring

private lemma g_conv_RCoeff (p i : ℕ) :
    ∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a gSer * RCoeff (p - a) i = RCoeff p (i + 1) := by
  unfold RCoeff
  have h1 : gSer * (phiSer * gSer ^ i) = phiSer * gSer ^ (i + 1) := by ring
  rw [← h1, coeff_mul_range]

private lemma MVal_g_diff (p q : ℕ) :
    (∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a gSer * MVal (p - a) q) -
      (∑ c ∈ Finset.range (q + 1), PowerSeries.coeff c gSer * MVal p (q - c)) =
    PowerSeries.coeff p (gSer * phiSer * BSer) * PowerSeries.coeff q phiSer -
      PowerSeries.coeff p phiSer * PowerSeries.coeff q (gSer * phiSer * BSer) := by
  have hL : ∀ p q : ℕ,
      ∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a gSer * MVal (p - a) q =
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (q + 1),
          RCoeff p i * b (i - 1 + j) * RCoeff q j := by
    intro p q
    have hpad : ∀ a ∈ Finset.range (p + 1),
        PowerSeries.coeff a gSer * MVal (p - a) q =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (PowerSeries.coeff a gSer * RCoeff (p - a) i) * b (i + j) * RCoeff q j := by
      intro a ha
      unfold MVal
      have hsub :
          ∑ i ∈ Finset.range (p - a + 1), ∑ j ∈ Finset.range (q + 1),
            RCoeff (p - a) i * b (i + j) * RCoeff q j =
          ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            RCoeff (p - a) i * b (i + j) * RCoeff q j := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        rw [Finset.mem_range] at hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz : RCoeff (p - a) i = 0 := coeff_phi_gSer_pow_eq_zero (by omega)
        rw [hz, zero_mul, zero_mul]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hmid :
        ∑ i ∈ Finset.range (p + 1), ∑ a ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (PowerSeries.coeff a gSer * RCoeff (p - a) i) * b (i + j) * RCoeff q j =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          RCoeff p (i + 1) * b (i + j) * RCoeff q j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfac :
          ∑ a ∈ Finset.range (p + 1),
            (PowerSeries.coeff a gSer * RCoeff (p - a) i) * b (i + j) * RCoeff q j =
          (∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a gSer * RCoeff (p - a) i) *
            b (i + j) * RCoeff q j := by
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hfac, g_conv_RCoeff]
    rw [hmid, Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range (q + 1), RCoeff p (p + 1) * b (p + j) * RCoeff q j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : RCoeff p (p + 1) = 0 := coeff_phi_gSer_pow_eq_zero (by omega)
      rw [hz, zero_mul, zero_mul]
    rw [hlast, add_zero]
    refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ h; dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro i _; simp
  have hR :
      ∑ c ∈ Finset.range (q + 1), PowerSeries.coeff c gSer * MVal p (q - c) =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.Icc 1 q,
          RCoeff p i * b (i + (j - 1)) * RCoeff q j := by
    have h1 := hL q p
    have hsym : ∀ c ∈ Finset.range (q + 1),
        PowerSeries.coeff c gSer * MVal p (q - c) =
        PowerSeries.coeff c gSer * MVal (q - c) p := fun c _ => by rw [MVal_symm]
    rw [Finset.sum_congr rfl hsym, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (j - 1) i]; ring
  rw [hL p q, hR]
  have hsplit : ∀ (m : ℕ) (f : ℕ → ℚ),
      ∑ j ∈ Finset.range (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 m, f j := by
    intro m f
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j1 _ j2 _ h; dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j _; rfl
  have hL2 :
      ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (q + 1),
        RCoeff p i * b (i - 1 + j) * RCoeff q j =
      (∑ i ∈ Finset.Icc 1 p, RCoeff p i * b (i - 1) * RCoeff q 0) +
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 q,
          RCoeff p i * b (i - 1 + j) * RCoeff q j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => hsplit q _
  have hR2 :
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.Icc 1 q,
        RCoeff p i * b (i + (j - 1)) * RCoeff q j =
      (∑ j ∈ Finset.Icc 1 q, RCoeff p 0 * b (0 + (j - 1)) * RCoeff q j) +
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 q,
          RCoeff p i * b (i + (j - 1)) * RCoeff q j := hsplit p _
  have hcancel :
      ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 q, RCoeff p i * b (i - 1 + j) * RCoeff q j =
      ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 q, RCoeff p i * b (i + (j - 1)) * RCoeff q j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hi hj
    rw [show i - 1 + j = i + (j - 1) by omega]
  rw [hL2, hR2, hcancel]
  have h_edge : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, RCoeff m i * b (i - 1) = PowerSeries.coeff m (gSer * phiSer * BSer) := by
    intro m
    rw [show gSer * phiSer * BSer = (gSer * phiSer) * evalG bSeries by rw [evalG_bSeries]]
    rw [coeff_mul_evalG, Finset.sum_range_succ]
    have hlast : PowerSeries.coeff m bSeries * PowerSeries.coeff m (gSer * phiSer * gSer ^ m) = 0 := by
      have h1 : gSer * phiSer * gSer ^ m = phiSer * gSer ^ (m + 1) := by ring
      rw [h1, coeff_phi_gSer_pow_eq_zero (by omega), mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi1 hi2; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      unfold RCoeff b
      have hpow : gSer * phiSer * gSer ^ (i - 1) = phiSer * gSer ^ i := by
        rw [show gSer * phiSer * gSer ^ (i - 1) = phiSer * (gSer ^ (i - 1) * gSer) by ring,
          ← pow_succ, show i - 1 + 1 = i by omega]
      rw [hpow]; ring
  have hE1 :
      ∑ i ∈ Finset.Icc 1 p, RCoeff p i * b (i - 1) * RCoeff q 0 =
        PowerSeries.coeff p (gSer * phiSer * BSer) * PowerSeries.coeff q phiSer := by
    rw [← Finset.sum_mul, h_edge p]
    unfold RCoeff; simp
  have hE2 :
      ∑ j ∈ Finset.Icc 1 q, RCoeff p 0 * b (0 + (j - 1)) * RCoeff q j =
        PowerSeries.coeff p phiSer * PowerSeries.coeff q (gSer * phiSer * BSer) := by
    have h1 :
        ∑ j ∈ Finset.Icc 1 q, RCoeff p 0 * b (0 + (j - 1)) * RCoeff q j =
        RCoeff p 0 * ∑ j ∈ Finset.Icc 1 q, RCoeff q j * b (j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [zero_add]; ring
    rw [h1, h_edge q]
    unfold RCoeff; simp
  linarith

private def deltaOp (F : ℕ → ℕ → ℚ) (p q : ℕ) : ℚ :=
  (if 1 ≤ p then F (p - 1) q else 0) +
    (if 1 ≤ p ∧ 2 ≤ q then F (p - 1) (q - 2) else 0) -
    (if 1 ≤ q then F p (q - 1) else 0) -
    (if 2 ≤ p ∧ 1 ≤ q then F (p - 2) (q - 1) else 0)

private def polyA (p : ℕ) : ℚ :=
  if p = 1 then 1 else if p = 2 then 3 else if p = 3 then 1 else 0

private def polyB (q : ℕ) : ℚ :=
  if q = 0 then 1 else if q = 2 then -2 else if q = 3 then -1 else 0

private lemma coeff_hSer (k : ℕ) :
    PowerSeries.coeff k (((1 : ℚ⟦X⟧) + X) ^ 2) =
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 0 := by
  have h : ((1 : ℚ⟦X⟧) + X) ^ 2 = 1 + PowerSeries.C 2 * X + X ^ 2 := by
    rw [sq]; simp only [map_ofNat]; ring
  rw [h]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow]

private lemma coeff_polyA (p : ℕ) :
    PowerSeries.coeff p (X * (1 + 3 * X + X ^ 2)) = polyA p := by
  have h : X * ((1 : ℚ⟦X⟧) + 3 * X + X ^ 2) = X + PowerSeries.C 3 * X ^ 2 + X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [h]
  rcases p with _ | _ | _ | _ | p
  · simp [polyA]
  · simp [polyA, PowerSeries.coeff_X_pow]
  · simp [polyA, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · simp [polyA, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · simp [polyA, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

private lemma coeff_polyB (q : ℕ) :
    PowerSeries.coeff q (((1 : ℚ⟦X⟧) + X) * (1 - X - X ^ 2)) = polyB q := by
  have h : ((1 : ℚ⟦X⟧) + X) * (1 - X - X ^ 2) = 1 - PowerSeries.C 2 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [h]
  rcases q with _ | _ | _ | _ | q
  · simp [polyB]
  · simp [polyB, PowerSeries.coeff_X_pow]
  · simp [polyB, PowerSeries.coeff_X_pow]
  · simp [polyB, PowerSeries.coeff_X_pow]
  · simp [polyB, PowerSeries.coeff_X_pow]

private lemma deltaOp_MVal (p q : ℕ) :
    deltaOp MVal p q = polyA p * polyB q - polyB p * polyA q := by
  set hSer : ℚ⟦X⟧ := (1 + X) ^ 2
  have hsum :
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          ((∑ a ∈ Finset.range (p - u + 1), PowerSeries.coeff a gSer * MVal (p - u - a) (q - v)) -
           (∑ c ∈ Finset.range (q - v + 1), PowerSeries.coeff c gSer * MVal (p - u) (q - v - c))) =
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          (PowerSeries.coeff (p - u) (gSer * phiSer * BSer) * PowerSeries.coeff (q - v) phiSer -
           PowerSeries.coeff (p - u) phiSer * PowerSeries.coeff (q - v) (gSer * phiSer * BSer)) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [MVal_g_diff]
  have hhgphiB : hSer * (gSer * phiSer * BSer) = X * (1 + 3 * X + X ^ 2) := by
    dsimp only [hSer]
    calc (1 + X) ^ 2 * (gSer * phiSer * BSer)
        = (gSer * (1 + X) ^ 2) * (phiSer * BSer) := by ring
      _ = X * (1 + 3 * X + X ^ 2) := by rw [gSer_mul_sq, phiSer_mul_BSer]
  have hhphi : hSer * phiSer = (1 + X) * (1 - X - X ^ 2) := by
    dsimp only [hSer]
    calc (1 + X) ^ 2 * phiSer = (1 + X) * (phiSer * (1 + X)) := by ring
      _ = (1 + X) * (1 - X - X ^ 2) := by rw [phiSer_mul_one_add_X]
  have hRHS :
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          (PowerSeries.coeff (p - u) (gSer * phiSer * BSer) * PowerSeries.coeff (q - v) phiSer -
           PowerSeries.coeff (p - u) phiSer * PowerSeries.coeff (q - v) (gSer * phiSer * BSer)) =
      polyA p * polyB q - polyB p * polyA q := by
    have h1 : ∀ F G : ℚ⟦X⟧,
        ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (PowerSeries.coeff (p - u) F * PowerSeries.coeff (q - v) G) =
        PowerSeries.coeff p (hSer * F) * PowerSeries.coeff q (hSer * G) := by
      intro F G
      have heq :
          ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
            PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
              (PowerSeries.coeff (p - u) F * PowerSeries.coeff (q - v) G) =
          (∑ u ∈ Finset.range (p + 1), PowerSeries.coeff u hSer * PowerSeries.coeff (p - u) F) *
          (∑ v ∈ Finset.range (q + 1), PowerSeries.coeff v hSer * PowerSeries.coeff (q - v) G) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [heq, ← coeff_mul_range, ← coeff_mul_range]
    have hsplit :
        ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (PowerSeries.coeff (p - u) (gSer * phiSer * BSer) * PowerSeries.coeff (q - v) phiSer -
             PowerSeries.coeff (p - u) phiSer * PowerSeries.coeff (q - v) (gSer * phiSer * BSer)) =
        (∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (PowerSeries.coeff (p - u) (gSer * phiSer * BSer) * PowerSeries.coeff (q - v) phiSer)) -
        (∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (PowerSeries.coeff (p - u) phiSer * PowerSeries.coeff (q - v) (gSer * phiSer * BSer))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit, h1, h1, hhgphiB, hhphi, coeff_polyA, coeff_polyB, coeff_polyB, coeff_polyA]
  have hconv_assoc : ∀ (m : ℕ) (f : ℕ → ℚ),
      ∑ u ∈ Finset.range (m + 1), PowerSeries.coeff u hSer *
        (∑ a ∈ Finset.range (m - u + 1), PowerSeries.coeff a gSer * f (m - u - a)) =
      if 1 ≤ m then f (m - 1) else 0 := by
    intro m f
    have hre :
        ∑ u ∈ Finset.range (m + 1), PowerSeries.coeff u hSer *
          (∑ a ∈ Finset.range (m - u + 1), PowerSeries.coeff a gSer * f (m - u - a)) =
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k (hSer * gSer) * f (m - k) := by
      have h1 : ∀ u ∈ Finset.range (m + 1),
          PowerSeries.coeff u hSer *
            (∑ a ∈ Finset.range (m - u + 1), PowerSeries.coeff a gSer * f (m - u - a)) =
          ∑ a ∈ Finset.range (m - u + 1),
            PowerSeries.coeff u hSer * PowerSeries.coeff a gSer * f (m - (u + a)) := by
        intro u _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [Nat.sub_sub]; ring
      rw [Finset.sum_congr rfl h1]
      rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun u => Finset.range (m - u + 1))
        (fun u a => PowerSeries.coeff u hSer * PowerSeries.coeff a gSer * f (m - (u + a)))]
      have h2 : ∀ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k (hSer * gSer) * f (m - k) =
          ∑ u ∈ Finset.range (k + 1),
            PowerSeries.coeff u hSer * PowerSeries.coeff (k - u) gSer * f (m - k) := by
        intro k _
        rw [coeff_mul_range, Finset.sum_mul]
      rw [Finset.sum_congr rfl h2]
      rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun k => Finset.range (k + 1))
        (fun k u => PowerSeries.coeff u hSer * PowerSeries.coeff (k - u) gSer * f (m - k))]
      refine Finset.sum_nbij'
        (fun s => ⟨s.1 + s.2, s.1⟩)
        (fun t => ⟨t.2, t.1 - t.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢
        omega
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢
        omega
      · intro s _
        rcases s with ⟨u, a⟩
        ext <;> simp
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_range] at ht
        rcases t with ⟨k, u⟩
        dsimp only at ht ⊢
        ext
        · dsimp; omega
        · simp
      · intro s _
        rcases s with ⟨u, a⟩
        simp
    rw [hre, show hSer * gSer = X by dsimp only [hSer]; rw [mul_comm, gSer_mul_sq]]
    by_cases hm : 1 ≤ m
    · rw [if_pos hm, Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; rw [PowerSeries.coeff_X, if_neg hk, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [PowerSeries.coeff_X, if_neg (by omega), zero_mul]
  have hLHS1 :
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          (∑ a ∈ Finset.range (p - u + 1), PowerSeries.coeff a gSer * MVal (p - u - a) (q - v)) =
      ∑ v ∈ Finset.range (q + 1), PowerSeries.coeff v hSer *
        (if 1 ≤ p then MVal (p - 1) (q - v) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 :
        ∑ u ∈ Finset.range (p + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (∑ a ∈ Finset.range (p - u + 1), PowerSeries.coeff a gSer * MVal (p - u - a) (q - v)) =
        PowerSeries.coeff v hSer *
          ∑ u ∈ Finset.range (p + 1), PowerSeries.coeff u hSer *
            (∑ a ∈ Finset.range (p - u + 1), PowerSeries.coeff a gSer * MVal (p - u - a) (q - v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, hconv_assoc p (fun m => MVal m (q - v))]
  have hLHS2 :
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          (∑ c ∈ Finset.range (q - v + 1), PowerSeries.coeff c gSer * MVal (p - u) (q - v - c)) =
      ∑ u ∈ Finset.range (p + 1), PowerSeries.coeff u hSer *
        (if 1 ≤ q then MVal (p - u) (q - 1) else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 :
        ∑ v ∈ Finset.range (q + 1),
          PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
            (∑ c ∈ Finset.range (q - v + 1), PowerSeries.coeff c gSer * MVal (p - u) (q - v - c)) =
        PowerSeries.coeff u hSer *
          ∑ v ∈ Finset.range (q + 1), PowerSeries.coeff v hSer *
            (∑ c ∈ Finset.range (q - v + 1), PowerSeries.coeff c gSer * MVal (p - u) (q - v - c)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, hconv_assoc q (fun m => MVal (p - u) m)]
  have hLHS_split :
      ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        PowerSeries.coeff u hSer * PowerSeries.coeff v hSer *
          ((∑ a ∈ Finset.range (p - u + 1), PowerSeries.coeff a gSer * MVal (p - u - a) (q - v)) -
           (∑ c ∈ Finset.range (q - v + 1), PowerSeries.coeff c gSer * MVal (p - u) (q - v - c))) =
      (∑ v ∈ Finset.range (q + 1), PowerSeries.coeff v hSer *
        (if 1 ≤ p then MVal (p - 1) (q - v) else 0)) -
      (∑ u ∈ Finset.range (p + 1), PowerSeries.coeff u hSer *
        (if 1 ≤ q then MVal (p - u) (q - 1) else 0)) := by
    rw [← hLHS1, ← hLHS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hconv_h : ∀ (m : ℕ) (f : ℕ → ℚ),
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k hSer * f (m - k) =
      f m + (if 1 ≤ m then 2 * f (m - 1) else 0) + (if 2 ≤ m then f (m - 2) else 0) := by
    intro m f
    have hstep : ∀ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k hSer * f (m - k) =
        (if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 0) * f (m - k) :=
      fun k _ => by rw [coeff_hSer]
    rw [Finset.sum_congr rfl hstep]
    rcases m with _ | _ | m
    · simp
    · simp [Finset.sum_range_succ]
    · simp only [Finset.sum_range_succ']
      have hrest :
          ∑ k ∈ Finset.range m,
            (if k + 1 + 1 + 1 = 0 then (1 : ℚ) else if k + 1 + 1 + 1 = 1 then 2
              else if k + 1 + 1 + 1 = 2 then 1 else 0) * f (m + 2 - (k + 1 + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => by simp
      rw [hrest, zero_add]
      simp only [show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega, ↓reduceIte,
        show m + 2 - 0 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 2 - 2 = m by omega, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      ring
  rw [hLHS_split, hRHS] at hsum
  rw [hconv_h q (fun m => if 1 ≤ p then MVal (p - 1) m else 0),
    hconv_h p (fun m => if 1 ≤ q then MVal m (q - 1) else 0)] at hsum
  unfold deltaOp
  by_cases hp1 : 1 ≤ p <;> by_cases hq1 : 1 ≤ q <;>
    by_cases hp2 : 2 ≤ p <;> by_cases hq2 : 2 ≤ q <;>
    simp only [hp1, hq1, hp2, hq2, and_self, and_true, and_false,
      ↓reduceIte, mul_zero, add_zero, sub_zero] at hsum ⊢ <;> linarith

private lemma ZVal_eq_zero_of_far {p q : ℕ} (h : p + 2 < q ∨ q + 2 < p) : ZVal p q = 0 := by
  unfold ZVal
  split_ifs <;> first | rfl | omega

private lemma ZVal_shift {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ZVal (a + 1) (b + 1) = ZVal a b := by
  unfold ZVal
  simp only [show a + 1 ≠ 0 by omega, show b + 1 ≠ 0 by omega, show a + 1 ≠ 1 by omega,
    show b + 1 ≠ 1 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega, show a ≠ 1 by omega,
    show b ≠ 1 by omega, and_false, or_self, ↓reduceIte]
  split_ifs <;> first | rfl | omega

private lemma deltaOp_ZVal_small :
    ∀ p ∈ Finset.range 7, ∀ q ∈ Finset.range 7,
      deltaOp ZVal p q = polyA p * polyB q - polyB p * polyA q := by
  intro p hp q hq
  rw [Finset.mem_range] at hp hq
  interval_cases p <;> interval_cases q <;> norm_num [deltaOp, ZVal, polyA, polyB]

private lemma deltaOp_ZVal (p q : ℕ) :
    deltaOp ZVal p q = polyA p * polyB q - polyB p * polyA q := by
  by_cases hsmall : p < 7 ∧ q < 7
  · exact deltaOp_ZVal_small p (Finset.mem_range.mpr hsmall.1) q (Finset.mem_range.mpr hsmall.2)
  · by_cases hbig : 4 ≤ p ∧ 4 ≤ q
    · have hpolyAp : polyA p = 0 := by unfold polyA; split_ifs <;> first | rfl | omega
      have hpolyBp : polyB p = 0 := by unfold polyB; split_ifs <;> first | rfl | omega
      rw [hpolyAp, hpolyBp, zero_mul, zero_mul, sub_self]
      unfold deltaOp
      simp only [show 1 ≤ p by omega, show 2 ≤ p by omega, show 1 ≤ q by omega,
        show 2 ≤ q by omega, and_self, ↓reduceIte]
      have h1 : ZVal (p - 1) q = ZVal (p - 2) (q - 1) := by
        have := ZVal_shift (a := p - 2) (b := q - 1) (by omega) (by omega)
        rwa [show p - 2 + 1 = p - 1 by omega, show q - 1 + 1 = q by omega] at this
      have h2 : ZVal p (q - 1) = ZVal (p - 1) (q - 2) := by
        have := ZVal_shift (a := p - 1) (b := q - 2) (by omega) (by omega)
        rwa [show p - 1 + 1 = p by omega, show q - 2 + 1 = q - 1 by omega] at this
      linarith
    · by_cases hp4 : p < 4
      · have hq7 : 7 ≤ q := by omega
        have hpolyAq : polyA q = 0 := by unfold polyA; split_ifs <;> first | rfl | omega
        have hpolyBq : polyB q = 0 := by unfold polyB; split_ifs <;> first | rfl | omega
        rw [hpolyAq, hpolyBq, mul_zero, mul_zero, sub_self]
        unfold deltaOp
        have hz1 : (if 1 ≤ p then ZVal (p - 1) q else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inl (by omega))
          · rfl
        have hz2 : (if 1 ≤ p ∧ 2 ≤ q then ZVal (p - 1) (q - 2) else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inl (by omega))
          · rfl
        have hz3 : (if 1 ≤ q then ZVal p (q - 1) else 0) = 0 := by
          rw [if_pos (by omega)]; exact ZVal_eq_zero_of_far (Or.inl (by omega))
        have hz4 : (if 2 ≤ p ∧ 1 ≤ q then ZVal (p - 2) (q - 1) else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inl (by omega))
          · rfl
        rw [hz1, hz2, hz3, hz4]; ring
      · have hp7 : 7 ≤ p := by omega
        have hq4 : q < 4 := by omega
        have hpolyAp : polyA p = 0 := by unfold polyA; split_ifs <;> first | rfl | omega
        have hpolyBp : polyB p = 0 := by unfold polyB; split_ifs <;> first | rfl | omega
        rw [hpolyAp, hpolyBp, zero_mul, zero_mul, sub_self]
        unfold deltaOp
        have hz1 : (if 1 ≤ p then ZVal (p - 1) q else 0) = 0 := by
          rw [if_pos (by omega)]; exact ZVal_eq_zero_of_far (Or.inr (by omega))
        have hz2 : (if 1 ≤ p ∧ 2 ≤ q then ZVal (p - 1) (q - 2) else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inr (by omega))
          · rfl
        have hz3 : (if 1 ≤ q then ZVal p (q - 1) else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inr (by omega))
          · rfl
        have hz4 : (if 2 ≤ p ∧ 1 ≤ q then ZVal (p - 2) (q - 1) else 0) = 0 := by
          split_ifs
          · exact ZVal_eq_zero_of_far (Or.inr (by omega))
          · rfl
        rw [hz1, hz2, hz3, hz4]; ring

private lemma MVal_eq_ZVal (p q : ℕ) : MVal p q = ZVal p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    cases q with
    | zero => exact MVal_zero_right p
    | succ q =>
      have hM := deltaOp_MVal (p + 1) (q + 1)
      have hZ := deltaOp_ZVal (p + 1) (q + 1)
      have heq : deltaOp MVal (p + 1) (q + 1) = deltaOp ZVal (p + 1) (q + 1) := hM.trans hZ.symm
      unfold deltaOp at heq
      simp only [show 1 ≤ p + 1 by omega, show 1 ≤ q + 1 by omega, true_and, and_true,
        Nat.add_sub_cancel, ↓reduceIte] at heq
      have hq1 : MVal (p + 1) q = ZVal (p + 1) q := ih q (by omega) (p + 1)
      have hp2 : (if 2 ≤ p + 1 then MVal (p + 1 - 2) q else 0) =
          (if 2 ≤ p + 1 then ZVal (p + 1 - 2) q else 0) := by
        split_ifs with h
        · exact ih q (by omega) (p + 1 - 2)
        · rfl
      have hq2 : (if 2 ≤ q + 1 then MVal p (q + 1 - 2) else 0) =
          (if 2 ≤ q + 1 then ZVal p (q + 1 - 2) else 0) := by
        split_ifs with h
        · exact ih (q + 1 - 2) (by omega) p
        · rfl
      linarith

/-! ### Part 3: Triangular reductions `S * Z = W` and `U * W` lower-triangular -/

private def sCoeff (d : ℕ) : ℚ :=
  if d % 3 = 0 then 1 else if d % 3 = 1 then -1 else 0

private lemma sCoeff_sum_three (d : ℕ) :
    sCoeff (d + 2) + sCoeff (d + 1) + sCoeff d = 0 := by
  unfold sCoeff
  have h : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.add_mod, h]

private def WVal (i j : ℕ) : ℚ :=
  if j = 0 then
    (if i = 0 then 1 else if i % 3 = 1 then 2 else if i % 3 = 2 then -2 else 0)
  else if i = j then 1
  else if i + 1 = j then 3
  else if i + 2 = j then 1
  else 0

private lemma sum_sCoeff_mul_ZVal (n i j : ℕ) (hi : i ≤ n) (_hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (if k ≤ i then sCoeff (i - k) else 0) * ZVal k j = WVal i j := by
  have htrunc :
      ∑ k ∈ Finset.range (i + 1), sCoeff (i - k) * ZVal k j =
      ∑ k ∈ Finset.range (n + 1), (if k ≤ i then sCoeff (i - k) else 0) * ZVal k j := by
    have h1 :
        ∑ k ∈ Finset.range (i + 1), sCoeff (i - k) * ZVal k j =
        ∑ k ∈ Finset.range (i + 1), (if k ≤ i then sCoeff (i - k) else 0) * ZVal k j := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos (by omega)]
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), zero_mul]
  rw [← htrunc]
  rcases j with _ | _ | j
  · have hZ0 : ∀ k, ZVal k 0 = if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 1 else 0 := by
      intro k; unfold ZVal; rcases k with _ | _ | _ | k <;> simp
    simp only [hZ0]
    rcases i with _ | _ | i
    · simp [WVal, sCoeff]
    · simp [WVal, sCoeff, Finset.sum_range_succ]; norm_num
    · simp only [Finset.sum_range_succ']
      have hrest :
          ∑ k ∈ Finset.range i, sCoeff (i + 2 - (k + 1 + 1 + 1)) *
            (if k + 1 + 1 + 1 = 0 then (1 : ℚ) else if k + 1 + 1 + 1 = 1 then 3
              else if k + 1 + 1 + 1 = 2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [hrest, zero_add]
      simp only [Nat.sub_zero, show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega,
        ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega]
      have h3 := sCoeff_sum_three i
      have hval : sCoeff i * 1 + sCoeff (i + 1) * 3 + sCoeff (i + 2) * 1 = 2 * sCoeff (i + 1) := by
        linarith
      rw [hval]
      unfold WVal sCoeff
      have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [Nat.add_mod, h]
  · have hZ1 : ∀ k, ZVal k 1 =
        if k = 0 then 3 else if k = 1 then 4 else if k = 2 then 4 else if k = 3 then 1 else 0 := by
      intro k; unfold ZVal; rcases k with _ | _ | _ | _ | k <;> simp
    simp only [hZ1]
    rcases i with _ | _ | _ | i
    · simp [WVal, sCoeff]
    · simp [WVal, sCoeff, Finset.sum_range_succ]; norm_num
    · simp [WVal, sCoeff, Finset.sum_range_succ]
    · simp only [Finset.sum_range_succ']
      have hrest :
          ∑ k ∈ Finset.range i, sCoeff (i + 3 - (k + 1 + 1 + 1 + 1)) *
            (if k + 1 + 1 + 1 + 1 = 0 then (3 : ℚ) else if k + 1 + 1 + 1 + 1 = 1 then 4
              else if k + 1 + 1 + 1 + 1 = 2 then 4 else if k + 1 + 1 + 1 + 1 = 3 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [hrest, zero_add]
      simp only [Nat.sub_zero, show i + 3 - 1 = i + 2 by omega,
        show i + 3 - 2 = i + 1 by omega, show i + 3 - 3 = i by omega,
        ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega]
      have ha := sCoeff_sum_three (i + 1)
      have hb := sCoeff_sum_three i
      have hW : WVal (i + 3) 1 = 0 := by
        unfold WVal; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; split_ifs <;> first | rfl | omega
      rw [hW]
      linarith
  · have hZ2 : ∀ k, ZVal k (j + 2) =
        if k = j then 1 else if k = j + 1 then 4 else if k = j + 2 then 5
        else if k = j + 3 then 4 else if k = j + 4 then 1 else 0 := by
      intro k
      unfold ZVal
      simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, and_false,
        or_self, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    simp only [hZ2]
    by_cases hlt : i < j
    · have hsum0 :
          ∑ k ∈ Finset.range (i + 1), sCoeff (i - k) *
            (if k = j then (1 : ℚ) else if k = j + 1 then 4 else if k = j + 2 then 5
              else if k = j + 3 then 4 else if k = j + 4 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp [show k ≠ j by omega, show k ≠ j + 1 by omega, show k ≠ j + 2 by omega,
          show k ≠ j + 3 by omega, show k ≠ j + 4 by omega]
      rw [hsum0]
      unfold WVal
      simp only [show j + 2 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
      have hshift :
          ∑ k ∈ Finset.range (j + d + 1), sCoeff (j + d - k) *
            (if k = j then (1 : ℚ) else if k = j + 1 then 4 else if k = j + 2 then 5
              else if k = j + 3 then 4 else if k = j + 4 then 1 else 0) =
          ∑ r ∈ Finset.range (d + 1), sCoeff (d - r) *
            (if r = 0 then (1 : ℚ) else if r = 1 then 4 else if r = 2 then 5
              else if r = 3 then 4 else if r = 4 then 1 else 0) := by
        have hsub :
            ∑ k ∈ Finset.range (j + d + 1), sCoeff (j + d - k) *
              (if k = j then (1 : ℚ) else if k = j + 1 then 4 else if k = j + 2 then 5
                else if k = j + 3 then 4 else if k = j + 4 then 1 else 0) =
            ∑ k ∈ Finset.Icc j (j + d), sCoeff (j + d - k) *
              (if k = j then (1 : ℚ) else if k = j + 1 then 4 else if k = j + 2 then 5
                else if k = j + 3 then 4 else if k = j + 4 then 1 else 0) := by
          symm
          refine Finset.sum_subset (fun k hk => by
            rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)) fun k hk hnot => ?_
          rw [Finset.mem_range] at hk
          have hltj : k < j := by
            by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp [show k ≠ j by omega, show k ≠ j + 1 by omega, show k ≠ j + 2 by omega,
            show k ≠ j + 3 by omega, show k ≠ j + 4 by omega]
        rw [hsub]
        refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k1 hk1 k2 hk2 h
          dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2; omega
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨j + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [show j + d - k = d - (k - j) by omega]
          congr 1
          split_ifs <;> first | rfl | omega
      rw [hshift]
      rcases d with _ | _ | _ | _ | d
      · simp [WVal, sCoeff]
      · simp [WVal, sCoeff, Finset.sum_range_succ]; norm_num
      · simp [WVal, sCoeff, Finset.sum_range_succ]; norm_num
      · have hW : WVal (j + 3) (j + 2) = 0 := by
          unfold WVal; simp only [show j + 2 ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [hW]; simp [sCoeff, Finset.sum_range_succ]; norm_num
      · simp only [Finset.sum_range_succ']
        have hrest :
            ∑ r ∈ Finset.range d, sCoeff (d + 4 - (r + 1 + 1 + 1 + 1 + 1)) *
              (if r + 1 + 1 + 1 + 1 + 1 = 0 then (1 : ℚ)
                else if r + 1 + 1 + 1 + 1 + 1 = 1 then 4
                else if r + 1 + 1 + 1 + 1 + 1 = 2 then 5
                else if r + 1 + 1 + 1 + 1 + 1 = 3 then 4
                else if r + 1 + 1 + 1 + 1 + 1 = 4 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp
        rw [hrest, zero_add]
        simp only [Nat.sub_zero, show d + 4 - 1 = d + 3 by omega,
          show d + 4 - 2 = d + 2 by omega, show d + 4 - 3 = d + 1 by omega,
          show d + 4 - 4 = d by omega, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          show (4 : ℕ) ≠ 3 by omega]
        have ha := sCoeff_sum_three (d + 2)
        have hb := sCoeff_sum_three (d + 1)
        have hc := sCoeff_sum_three d
        have hW : WVal (j + (d + 4)) (j + 2) = 0 := by
          unfold WVal; simp only [show j + 2 ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        rw [hW]
        linarith

private def uSeq : ℕ → ℚ
  | 0 => 1
  | 1 => -3
  | m + 2 => -3 * uSeq (m + 1) - uSeq m

private lemma uSeq_rec (m : ℕ) : uSeq (m + 2) + 3 * uSeq (m + 1) + uSeq m = 0 := by
  simp only [uSeq]; ring

private lemma sum_uSeq_mul_WVal_pos (n i j : ℕ) (_hi : i ≤ n) (hj : j ≤ n) (hj1 : 1 ≤ j) :
    ∑ k ∈ Finset.range (n + 1), (if i ≤ k then uSeq (k - i) else 0) * WVal k j =
      if i = j then 1 else 0 := by
  have hW : ∀ k, WVal k j =
      if k = j then 1 else if k + 1 = j then 3 else if k + 2 = j then 1 else 0 := by
    intro k; unfold WVal; rw [if_neg (by omega)]
  simp only [hW]
  rcases j with _ | _ | j
  · omega
  · simp only [zero_add]
    have hsub :
        ∑ k ∈ Finset.range (n + 1), (if i ≤ k then uSeq (k - i) else 0) *
          (if k = 1 then (1 : ℚ) else if k + 1 = 1 then 3 else if k + 2 = 1 then 1 else 0) =
        ∑ k ∈ Finset.range 2, (if i ≤ k then uSeq (k - i) else 0) *
          (if k = 1 then (1 : ℚ) else if k + 1 = 1 then 3 else if k + 2 = 1 then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k + 2 ≠ 1 by omega]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
    rcases i with _ | _ | i
    · simp [uSeq]
    · simp [uSeq]
    · simp [show ¬ (i + 2 ≤ 0) by omega, show ¬ (i + 2 ≤ 1) by omega]
  · have hsub :
        ∑ k ∈ Finset.range (n + 1), (if i ≤ k then uSeq (k - i) else 0) *
          (if k = j + 2 then (1 : ℚ) else if k + 1 = j + 2 then 3
            else if k + 2 = j + 2 then 1 else 0) =
        ∑ k ∈ ({j, j + 1, j + 2} : Finset ℕ), (if i ≤ k then uSeq (k - i) else 0) *
          (if k = j + 2 then (1 : ℚ) else if k + 1 = j + 2 then 3
            else if k + 2 = j + 2 then 1 else 0) := by
      symm
      refine Finset.sum_subset ?_ fun k _ hk => ?_
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2.1, hk.2.2]
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    simp only [show j ≠ j + 2 by omega, show j + 1 ≠ j + 2 by omega,
      show j + 1 + 1 = j + 2 by omega, ↓reduceIte]
    by_cases hgt : j + 2 < i
    · simp [show ¬ i ≤ j by omega, show ¬ i ≤ j + 1 by omega, show ¬ i ≤ j + 2 by omega,
        show i ≠ j + 2 by omega]
    · by_cases heq : i = j + 2
      · subst heq
        simp [show ¬ j + 2 ≤ j by omega, show ¬ j + 2 ≤ j + 1 by omega, uSeq]
      · by_cases heq1 : i = j + 1
        · subst heq1
          simp [show ¬ j + 1 ≤ j by omega, show j + 1 ≤ j + 2 by omega,
            show j + 2 - (j + 1) = 1 by omega, uSeq]
        · have hle : i ≤ j := by omega
          simp only [hle, show i ≤ j + 1 by omega, show i ≤ j + 2 by omega,
            show i ≠ j + 2 by omega, ↓reduceIte]
          have h1 : j + 1 - i = (j - i) + 1 := by omega
          have h2 : j + 2 - i = (j - i) + 2 := by omega
          rw [h1, h2]
          linarith [uSeq_rec (j - i)]

private lemma a_eq_sum_uSeq_WVal (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), uSeq k * WVal k 0 := by
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => b (i.1 + j.1)
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun p i => RCoeff p.1 i.1
  let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun p q => ZVal p.1 q.1
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i k => if k.1 ≤ i.1 then sCoeff (i.1 - k.1) else 0
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => WVal i.1 j.1
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i k => if i.1 ≤ k.1 then uSeq (k.1 - i.1) else 0
  have hR_det : R.det = 1 := by
    have htri : R.BlockTriangular OrderDual.toDual := by
      intro p i hlt
      change i.1 > p.1 at hlt
      exact coeff_phi_gSer_pow_eq_zero hlt
    rw [Matrix.det_of_isLowerTriangular R htri]
    refine Finset.prod_eq_one fun i _ => coeff_phi_gSer_pow_diag i.1
  have hS_det : S.det = 1 := by
    have htri : S.BlockTriangular OrderDual.toDual := by
      intro i k hlt
      change k.1 > i.1 at hlt
      dsimp only [S, Matrix.of_apply]
      rw [if_neg (by omega)]
    rw [Matrix.det_of_isLowerTriangular S htri]
    refine Finset.prod_eq_one fun i _ => by simp [S, sCoeff]
  have hU_det : U.det = 1 := by
    have htri : U.BlockTriangular id := by
      intro i k hlt
      change k.1 < i.1 at hlt
      dsimp only [U, Matrix.of_apply]
      rw [if_neg (by omega)]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => by simp [U, uSeq]
  have hRHR : R * H * Rᵀ = Z := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, H, Z, Matrix.of_apply]
    have h1 :
        ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), RCoeff p.1 i.1 * b (i.1 + j.1)) * RCoeff q.1 j.1 =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          RCoeff p.1 i * b (i + j) * RCoeff q.1 j := by
      trans ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), RCoeff p.1 i.1 * b (i.1 + j.1) * RCoeff q.1 j.1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      · have hinner : ∀ i : Fin (n + 1),
            ∑ j : Fin (n + 1), RCoeff p.1 i.1 * b (i.1 + j.1) * RCoeff q.1 j.1 =
            ∑ j ∈ Finset.range (n + 1), RCoeff p.1 i.1 * b (i.1 + j) * RCoeff q.1 j :=
          fun i => Fin.sum_univ_eq_sum_range (fun j => RCoeff p.1 i.1 * b (i.1 + j) * RCoeff q.1 j) (n + 1)
        simp_rw [hinner]
        exact Fin.sum_univ_eq_sum_range
          (fun i => ∑ j ∈ Finset.range (n + 1), RCoeff p.1 i * b (i + j) * RCoeff q.1 j) (n + 1)
    rw [h1]
    have htrunc2 :
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          RCoeff p.1 i * b (i + j) * RCoeff q.1 j =
        MVal p.1 q.1 := by
      have hp_lt := p.isLt
      have hq_lt := q.isLt
      unfold MVal
      symm
      calc ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (q.1 + 1),
              RCoeff p.1 i * b (i + j) * RCoeff q.1 j
          = ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (n + 1),
              RCoeff p.1 i * b (i + j) * RCoeff q.1 j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
            rw [Finset.mem_range] at hj
            have hz : RCoeff q.1 j = 0 := coeff_phi_gSer_pow_eq_zero (by omega)
            rw [hz, mul_zero]
        _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              RCoeff p.1 i * b (i + j) * RCoeff q.1 j := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
            rw [Finset.mem_range] at hi
            refine Finset.sum_eq_zero fun j _ => ?_
            have hz : RCoeff p.1 i = 0 := coeff_phi_gSer_pow_eq_zero (by omega)
            rw [hz, zero_mul, zero_mul]
    rw [htrunc2]
    exact MVal_eq_ZVal p.1 q.1
  have hSZ : S * Z = W := by
    ext i j
    simp only [Matrix.mul_apply, S, Z, W, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ i.1 then sCoeff (i.1 - k) else 0) * ZVal k j.1)]
    exact sum_sCoeff_mul_ZVal n i.1 j.1 (by omega) (by omega)
  have hUW_pos : ∀ i j : Fin (n + 1), 1 ≤ j.1 → (U * W) i j = if i = j then 1 else 0 := by
    intro i j hj1
    simp only [Matrix.mul_apply, U, W, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => (if i.1 ≤ k then uSeq (k - i.1) else 0) * WVal k j.1)]
    rw [sum_uSeq_mul_WVal_pos n i.1 j.1 (by omega) (by omega) hj1]
    by_cases h : i = j
    · simp [h]
    · have hne : i.1 ≠ j.1 := fun he => h (Fin.ext he)
      simp [h, hne]
  have hUW_tri : (U * W).BlockTriangular OrderDual.toDual := by
    intro i j hlt
    change j.1 > i.1 at hlt
    rw [hUW_pos i j (by omega), if_neg (by intro h; subst h; omega)]
  have hUW_det : (U * W).det = ∑ k ∈ Finset.range (n + 1), uSeq k * WVal k 0 := by
    rw [Matrix.det_of_isLowerTriangular (U * W) hUW_tri]
    have h0 : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (U * W) i i) h0]
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (U * W) i i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hi1 : 1 ≤ i.1 := by
        by_contra h0'; apply hne; exact Fin.ext (by rw [Fin.val_zero]; omega)
      rw [hUW_pos i i hi1, if_pos rfl]
    rw [hrest, mul_one]
    simp only [Matrix.mul_apply, U, W, Matrix.of_apply, Fin.val_zero, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero]
    exact Fin.sum_univ_eq_sum_range (fun k => uSeq k * WVal k 0) (n + 1)
  calc a n = H.det := rfl
    _ = (R * H * Rᵀ).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hR_det]; ring
    _ = Z.det := by rw [hRHR]
    _ = (U * (S * Z)).det := by
        rw [Matrix.det_mul, Matrix.det_mul, hU_det, hS_det]; ring
    _ = (U * W).det := by rw [hSZ]
    _ = ∑ k ∈ Finset.range (n + 1), uSeq k * WVal k 0 := hUW_det

/-! ### Part 4: Closed form in `uSeq`, order-4 recurrence, and rational g.f. -/

private lemma a_closed_mod3 (m : ℕ) :
    a (3 * m) = uSeq (3 * m) ∧
    a (3 * m + 1) = 2 * uSeq (3 * m + 1) + uSeq (3 * m) ∧
    a (3 * m + 2) = uSeq (3 * m + 3) := by
  have hstep : ∀ n, a (n + 1) = a n + uSeq (n + 1) * WVal (n + 1) 0 := by
    intro n
    rw [a_eq_sum_uSeq_WVal (n + 1), a_eq_sum_uSeq_WVal n, Finset.sum_range_succ]
  induction m with
  | zero =>
    have ha0 : a 0 = 1 := by rw [a_eq_sum_uSeq_WVal 0]; simp [uSeq, WVal]
    have ha1 : a 1 = -5 := by rw [hstep 0, ha0]; simp [uSeq, WVal]; norm_num
    have ha2 : a 2 = -21 := by rw [hstep 1, ha1]; simp [uSeq, WVal]; norm_num
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha0, ha1, ha2, uSeq] <;> norm_num
  | succ m ih =>
    have hW0 : WVal (3 * m + 3) 0 = 0 := by
      unfold WVal; simp [show (3 * m + 3) % 3 = 0 by omega]
    have hW1 : WVal (3 * m + 4) 0 = 2 := by
      unfold WVal; simp [show (3 * m + 4) % 3 = 1 by omega]
    have hW2 : WVal (3 * m + 5) 0 = -2 := by
      unfold WVal; simp [show (3 * m + 5) % 3 = 2 by omega]
    have h0 : a (3 * (m + 1)) = uSeq (3 * (m + 1)) := by
      have := hstep (3 * m + 2)
      rw [show 3 * (m + 1) = 3 * m + 3 by omega, this, ih.2.2, hW0]
      ring
    have h1 : a (3 * (m + 1) + 1) = 2 * uSeq (3 * (m + 1) + 1) + uSeq (3 * (m + 1)) := by
      have := hstep (3 * m + 3)
      have h0' : a (3 * m + 3) = uSeq (3 * m + 3) := by
        simpa [show 3 * (m + 1) = 3 * m + 3 by omega] using h0
      rw [show 3 * (m + 1) + 1 = 3 * m + 4 by omega,
        show 3 * (m + 1) = 3 * m + 3 by omega, this, h0', hW1]
      ring
    have h2 : a (3 * (m + 1) + 2) = uSeq (3 * (m + 1) + 3) := by
      have := hstep (3 * m + 4)
      have h1' : a (3 * m + 4) = 2 * uSeq (3 * m + 4) + uSeq (3 * m + 3) := by
        simpa [show 3 * (m + 1) + 1 = 3 * m + 4 by omega,
          show 3 * (m + 1) = 3 * m + 3 by omega] using h1
      rw [show 3 * (m + 1) + 2 = 3 * m + 5 by omega,
        show 3 * (m + 1) + 3 = 3 * m + 6 by omega, this, h1', hW2]
      have hr1 := uSeq_rec (3 * m + 3)
      have hr2 := uSeq_rec (3 * m + 4)
      linarith
    exact ⟨h0, h1, h2⟩

private lemma a_rec (n : ℕ) (hn : 3 < n) :
    a n = 3 * a (n - 1) - 8 * a (n - 2) + 3 * a (n - 3) - a (n - 4) := by
  set m := (n - 4) / 3
  have hr : (n - 4) % 3 = 0 ∨ (n - 4) % 3 = 1 ∨ (n - 4) % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hn_eq : n = 3 * m + 4 := by omega
    rw [hn_eq]
    have h0 := (a_closed_mod3 m).1
    have h1 := (a_closed_mod3 m).2.1
    have h2 := (a_closed_mod3 m).2.2
    have h3 := (a_closed_mod3 (m + 1)).1
    have h4 := (a_closed_mod3 (m + 1)).2.1
    simp only [show 3 * m + 4 - 1 = 3 * m + 3 by omega,
      show 3 * m + 4 - 2 = 3 * m + 2 by omega,
      show 3 * m + 4 - 3 = 3 * m + 1 by omega,
      show 3 * m + 4 - 4 = 3 * m by omega]
    rw [show 3 * (m + 1) = 3 * m + 3 by omega] at h3 h4
    rw [show 3 * m + 3 + 1 = 3 * m + 4 by omega] at h4
    rw [h0, h1, h2, h3, h4]
    linarith [uSeq_rec (3 * m), uSeq_rec (3 * m + 1), uSeq_rec (3 * m + 2)]
  · have hn_eq : n = 3 * m + 5 := by omega
    rw [hn_eq]
    have h1 := (a_closed_mod3 m).2.1
    have h2 := (a_closed_mod3 m).2.2
    have h3 := (a_closed_mod3 (m + 1)).1
    have h4 := (a_closed_mod3 (m + 1)).2.1
    have h5 := (a_closed_mod3 (m + 1)).2.2
    simp only [show 3 * m + 5 - 1 = 3 * m + 4 by omega,
      show 3 * m + 5 - 2 = 3 * m + 3 by omega,
      show 3 * m + 5 - 3 = 3 * m + 2 by omega,
      show 3 * m + 5 - 4 = 3 * m + 1 by omega]
    rw [show 3 * (m + 1) = 3 * m + 3 by omega] at h3 h4 h5
    rw [show 3 * m + 3 + 1 = 3 * m + 4 by omega] at h4
    rw [show 3 * m + 3 + 2 = 3 * m + 5 by omega,
      show 3 * m + 3 + 3 = 3 * m + 6 by omega] at h5
    rw [h1, h2, h3, h4, h5]
    linarith [uSeq_rec (3 * m), uSeq_rec (3 * m + 1), uSeq_rec (3 * m + 2),
      uSeq_rec (3 * m + 3), uSeq_rec (3 * m + 4)]
  · have hn_eq : n = 3 * m + 6 := by omega
    rw [hn_eq]
    have h2 := (a_closed_mod3 m).2.2
    have h3 := (a_closed_mod3 (m + 1)).1
    have h4 := (a_closed_mod3 (m + 1)).2.1
    have h5 := (a_closed_mod3 (m + 1)).2.2
    have h6 := (a_closed_mod3 (m + 2)).1
    simp only [show 3 * m + 6 - 1 = 3 * m + 5 by omega,
      show 3 * m + 6 - 2 = 3 * m + 4 by omega,
      show 3 * m + 6 - 3 = 3 * m + 3 by omega,
      show 3 * m + 6 - 4 = 3 * m + 2 by omega]
    rw [show 3 * (m + 1) = 3 * m + 3 by omega] at h3 h4 h5
    rw [show 3 * m + 3 + 1 = 3 * m + 4 by omega] at h4
    rw [show 3 * m + 3 + 2 = 3 * m + 5 by omega,
      show 3 * m + 3 + 3 = 3 * m + 6 by omega] at h5
    rw [show 3 * (m + 2) = 3 * m + 6 by omega] at h6
    rw [h2, h3, h4, h5, h6]
    linarith [uSeq_rec (3 * m + 2), uSeq_rec (3 * m + 3), uSeq_rec (3 * m + 4)]

end OMA.S_oeis_a165204

theorem OMA.solution : type_of% @OMA.S_oeis_a165204.main := by
  open OMA.S_oeis_a165204 PowerSeries in
  refine ⟨?_, fun n hn => a_rec n hn⟩
  have ha0 : a 0 = 1 := by rw [a_eq_sum_uSeq_WVal 0]; simp [uSeq, WVal]
  have ha1 : a 1 = -5 := by
    have := (a_closed_mod3 0).2.1; simp [uSeq] at this; linarith
  have ha2 : a 2 = -21 := by
    have := (a_closed_mod3 0).2.2; simp [uSeq] at this; linarith
  have ha3 : a 3 = -21 := by
    have := (a_closed_mod3 1).1; simp [uSeq] at this; linarith
  have hL : PowerSeries.mk a * (1 - 3 * X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
      PowerSeries.mk a - PowerSeries.C 3 * (X * PowerSeries.mk a) +
        PowerSeries.C 8 * (X ^ 2 * PowerSeries.mk a) -
        PowerSeries.C 3 * (X ^ 3 * PowerSeries.mk a) + X ^ 4 * PowerSeries.mk a := by
    simp only [map_ofNat]; ring
  have hR : (1 : ℚ⟦X⟧) - 8 * X + 2 * X ^ 2 - X ^ 3 =
      1 - PowerSeries.C 8 * X + PowerSeries.C 2 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]
  rw [hL, hR]
  ext n
  rcases n with _ | _ | _ | _ | n
  · simp [ha0]
  · simp [ha0, ha1, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    norm_num
  · simp [ha0, ha1, ha2, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    norm_num
  · simp [ha0, ha1, ha2, ha3, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    norm_num
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_one,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp only [show 2 ≤ n + 4 by omega, show 3 ≤ n + 4 by omega, show 4 ≤ n + 4 by omega,
      show n + 4 ≠ 0 by omega, show n + 4 ≠ 1 by omega, show n + 4 ≠ 2 by omega,
      show n + 4 ≠ 3 by omega, ↓reduceIte, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega]
    have hrec := a_rec (n + 4) (by omega)
    simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega] at hrec
    linarith
