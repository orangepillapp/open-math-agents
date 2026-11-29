import OMAStatements.S_mo_407449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407449.main := by
  intro n A binary _ overlap x
  have row (i : Fin n) : (∑ j, A i j * x j)^2 ≤
      (∑ k, A i k) * (∑ j, A i j * (x j)^2) := by
    have e₁ (j : Fin n) : A i j * (A i j * x j) = A i j * x j := by
      rcases binary i j with h|h <;> simp [h]
    have e₂ (j : Fin n) : (A i j)^2 = A i j := by
      rcases binary i j with h|h <;> simp [h]
    have e₃ (j : Fin n) : (A i j * x j)^2 = A i j * (x j)^2 := by
      rcases binary i j with h|h <;> simp [h]
    simpa only [e₁, e₂, e₃] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => A i j * x j)
  have coeff (j : Fin n) : (∑ i, (∑ k, A i k) * A i j) ≤ 2*(n:ℝ)-1 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ i, A i k * A i j ≤ ∑ k : Fin n, ((if k=j then (n:ℝ)-1 else 0) + 1) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : k=j
        · subst k
          simp only [if_true, sub_add_cancel]
          calc
            ∑ i, A i j * A i j ≤ ∑ _ : Fin n, (1:ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              rcases binary i j with h|h <;> simp [h]
            _ = _ := by simp
        · simpa [h] using overlap k j h
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  calc
    ∑ i, (∑ j, A i j * x j)^2 ≤ ∑ i, (∑ k, A i k) * ∑ j, A i j * (x j)^2 :=
      Finset.sum_le_sum fun i _ => row i
    _ = ∑ j, (∑ i, (∑ k, A i k) * A i j) * (x j)^2 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, (2*(n:ℝ)-1) * (x j)^2 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coeff j) (sq_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm
