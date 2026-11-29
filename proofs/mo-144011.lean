import OMAStatements.S_mo_144011

open Matrix

private lemma null_column {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.det = 0) (j : ι) : A *ᵥ (fun i => A.adjugate i j) = 0 := by
  funext i
  change (A * A.adjugate) i j = 0
  simp [Matrix.mul_adjugate, hA]

private lemma null_proportional {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {p q : ι} (hpq : A.adjugate p q ≠ 0)
    {u v : ι → ℝ} (hu : A *ᵥ u = 0) (hv : A *ᵥ v = 0) (hp : v p ≠ 0) :
    u = (u p / v p) • v := by
  have hinj := Matrix.mulVec_injective_of_det_ne_zero
    (show (A.updateRow q (Pi.single p 1)).det ≠ 0 by rwa [← Matrix.adjugate_apply])
  apply hinj
  rw [Matrix.updateRow_mulVec, Matrix.updateRow_mulVec, Matrix.mulVec_smul, hu, hv, smul_zero]
  congr 1
  simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hp]

private lemma column_magnitude {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det = 0) {p q : ι} (hpq : A.adjugate p q ≠ 0)
    {u : ι → ℝ} (hu : A *ᵥ u = 0) (habs : ∀ i, |u i| = 1) (i j k : ι) :
    |A.adjugate i j| = |A.adjugate k j| := by
  have hp : u p ≠ 0 := by
    intro he
    simpa [he] using habs p
  have he := null_proportional A hpq (null_column A hA j) hu hp
  have hi : A.adjugate i j = (A.adjugate p j / u p) * u i := congrFun he i
  have hk : A.adjugate k j = (A.adjugate p j / u p) * u k := congrFun he k
  rw [hi, hk]
  simp [abs_mul, habs]

theorem OMA.solution : type_of% @OMA.S_mo_144011.main := by
  intro n A
  have habs (i j) : |A.adjugate i j| = |(A.submatrix j.succAbove i.succAbove).det| := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_neg_one_pow, one_mul]
  constructor
  · intro h
    have h₀ (i j) : |A.adjugate i j| = |A.adjugate 0 0| := by
      rw [habs, habs]
      exact h j i 0 0
    by_cases hAz : A.adjugate = 0
    · exact Or.inl hAz
    let c : ℝ := |A.adjugate 0 0|
    have hc : c ≠ 0 := by
      intro hz
      apply hAz
      ext i j
      rw [Matrix.zero_apply, ← abs_eq_zero, h₀]
      exact hz
    have hcabs : |c| = c := abs_of_nonneg (abs_nonneg _)
    have hnorm (i j) : |c⁻¹ * A.adjugate i j| = 1 := by
      rw [abs_mul, abs_inv, hcabs, h₀]
      exact inv_mul_cancel₀ hc
    by_cases hd : A.det = 0
    · let u : Fin (n+1) → ℝ := fun i => A.adjugate i 0
      let v : Fin (n+1) → ℝ := fun i => Aᵀ.adjugate i 0
      refine Or.inr (Or.inr ⟨c⁻¹ • u, c⁻¹ • v, fun i => hnorm i 0, ?_, ?_, ?_⟩)
      · intro i
        change |c⁻¹ * Aᵀ.adjugate i 0| = 1
        rw [← Matrix.adjugate_transpose]
        exact hnorm 0 i
      · simp [Matrix.mulVec_smul, u, null_column A hd 0]
      · have hd' : Aᵀ.det = 0 := by simpa using hd
        simp [Matrix.mulVec_smul, v, null_column Aᵀ hd' 0]
    · refine Or.inr (Or.inl ⟨c⁻¹ • A.adjugate, c⁻¹ * A.det,
        mul_ne_zero (inv_ne_zero hc) hd, fun i j => hnorm i j, ?_⟩)
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  · intro h i j k l
    rw [← habs j i, ← habs l k]
    rcases h with hz | ⟨S, c, hc, hS, hmul⟩ | ⟨u, v, hu, hv, hU, hV⟩
    · simp [hz]
    · have he : c • A.adjugate = A.det • S := by
        calc
          c • A.adjugate = A.adjugate * (c • 1) := by rw [Matrix.mul_smul, mul_one]
          _ = A.adjugate * (A * S) := by rw [hmul]
          _ = A.det • S := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      have hentry (a b) : |c| * |A.adjugate a b| = |A.det| := by
        have ha := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M a b) he
        change c * A.adjugate a b = A.det * S a b at ha
        simpa only [abs_mul, hS, mul_one] using congrArg abs ha
      exact mul_left_cancel₀ (abs_ne_zero.mpr hc) ((hentry j i).trans (hentry l k).symm)
    · have hd : A.det = 0 := by
        by_contra hn
        have he := Matrix.mulVec_injective_of_det_ne_zero hn (hU.trans (Matrix.mulVec_zero A).symm)
        simpa [he] using hu 0
      by_cases hAz : A.adjugate = 0
      · simp [hAz]
      obtain ⟨p, q, hpq⟩ : ∃ p q, A.adjugate p q ≠ 0 := by
        by_contra! hzero
        exact hAz (by ext a b; simpa using hzero a b)
      have hpq' : Aᵀ.adjugate q p ≠ 0 := by
        rwa [← Matrix.adjugate_transpose]
      have hd' : Aᵀ.det = 0 := by simpa using hd
      have hh := column_magnitude Aᵀ hd' hpq' hV hv i j k
      rw [← Matrix.adjugate_transpose] at hh
      exact (show |A.adjugate j i| = |A.adjugate j k| from hh).trans
        (column_magnitude A hd hpq hU hu j k l)
