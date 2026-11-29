import OMAStatements.S_arxiv_2110_03812

open OMA.S_arxiv_2110_03812

private theorem diagonal_zero {n : ℕ} {D : Digraph n}
    (hIncreasing : ∀ i j, D i j = true → i < j) (i : Fin n) : D i i = false := by
  cases h : D i i
  · rfl
  · exact (lt_irrefl i (hIncreasing i i h)).elim

/-- For a digraph ordered so every arc strictly increases, examine the
maximum vertex in the support of a complementarity eigenvector. -/
private theorem spectrum_eq_zero {n : ℕ} (D : Digraph n) (r₀ : Fin n)
    (hIncreasing : ∀ i j, D i j = true → i < j) :
    spectrum D = {0} := by
  classical
  ext lam
  constructor
  · rintro ⟨x, hx, hNonneg, hResidual, hOrtho⟩
    let support := Finset.univ.filter fun i => 0 < x i
    have hSupport : support.Nonempty := by
      by_contra h
      apply hx
      funext i
      have hi : ¬ 0 < x i := by
        intro hp
        exact h ⟨i, by simp [support, hp]⟩
      exact le_antisymm (le_of_not_gt hi) (hNonneg i)
    let r := support.max' hSupport
    have hr : r ∈ support := Finset.max'_mem support hSupport
    have hrPos : 0 < x r := (Finset.mem_filter.mp hr).2
    have hRow : (∑ j : Fin n, if D r j then x j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : D r j = true
      · have hzero : x j = 0 := by
          apply le_antisymm _ (hNonneg j)
          by_contra! hp
          have hjMem : j ∈ support := by simp [support, hp]
          exact (not_lt_of_ge (Finset.le_max' support j hjMem)) (hIncreasing r j hj)
        simp [hj, hzero]
      · simp [hj]
    have hProduct : x r * rowSlack D lam x r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hNonneg i) (hResidual i)).mp
        hOrtho r (Finset.mem_univ r)
    have hrZero := (mul_eq_zero.mp hProduct).resolve_left hrPos.ne'
    rw [rowSlack, hRow, zero_sub, neg_eq_zero] at hrZero
    exact Set.mem_singleton_iff.mpr ((mul_eq_zero.mp hrZero).resolve_right hrPos.ne')
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    let x (i : Fin n) : ℝ := if i = r₀ then 1 else 0
    have hx : x ≠ 0 := by
      intro h
      have eq := congrFun h r₀
      norm_num [x] at eq
    have hNonneg : ∀ i, 0 ≤ x i := fun i => by
      by_cases hi : i = r₀ <;> simp [x, hi]
    have hResidual : ∀ i, 0 ≤ rowSlack D 0 x i := by
      intro i
      simpa [rowSlack] using
        (Finset.sum_nonneg fun j _ => by
          by_cases h : D i j = true <;> simp [h, hNonneg j] :
          0 ≤ ∑ j : Fin n, if D i j then x j else 0)
    have hRow : rowSlack D 0 x r₀ = 0 := by
      simp only [rowSlack, zero_mul, sub_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = r₀
      · subst j
        simp [diagonal_zero hIncreasing]
      · simp [x, hj]
    refine ⟨x, hx, hNonneg, hResidual, Finset.sum_eq_zero ?_⟩
    intro j _
    by_cases hj : j = r₀
    · subst j
      simp [hRow]
    · simp [x, hj]

private def outStar : Digraph 3 := fun i j => decide (i = 0 ∧ (j = 1 ∨ j = 2))

private def path : Digraph 3 := fun i j => decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_03812.main := by
  refine ⟨3, outStar, path, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · have hs : ∀ i j, outStar i j = true → i < j := by decide
    have hp : ∀ i j, path i j = true → i < j := by decide
    rw [spectrum_eq_zero outStar 0 hs, spectrum_eq_zero path 0 hp]
