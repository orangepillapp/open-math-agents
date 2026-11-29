import OMAStatements.S_mo_186214
import Mathlib

namespace OMA.Mo186214Proof

open OMA.S_mo_186214 Polynomial

theorem pow_entry_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ a b, 0 ≤ Q a b) :
    ∀ (k : ℕ) (i j : Fin n), Walk Q k i j → 0 < (Q ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j h
    simp only [Walk] at h
    subst h
    simp
  | succ k ih =>
    intro i j h
    obtain ⟨l, hl, hlj⟩ := h
    rw [pow_succ, Matrix.mul_apply]
    have hnn : ∀ x ∈ Finset.univ, 0 ≤ (Q ^ k) i x * Q x j := by
      intro x _
      exact mul_nonneg (pow_entry_nonneg Q hQ k i x) (hQ x j)
    calc (0 : ℝ) < (Q ^ k) i l * Q l j := mul_pos (ih i l hl) hlj
      _ ≤ ∑ x, (Q ^ k) i x * Q x j :=
        Finset.single_le_sum hnn (Finset.mem_univ l)
where
  pow_entry_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ a b, 0 ≤ Q a b) :
      ∀ (k : ℕ) (i j : Fin n), 0 ≤ (Q ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih i x) (hQ x j)

theorem pow_entry_eq_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ a b, 0 ≤ Q a b) :
    ∀ (k : ℕ) (i j : Fin n), ¬ Walk Q k i j → (Q ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    simp only [Walk] at h
    simp [h]
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : Walk Q k i x
    · have hQx : Q x j = 0 := by
        by_contra hne
        exact h ⟨x, hx, lt_of_le_of_ne (hQ x j) (Ne.symm hne)⟩
      rw [hQx, mul_zero]
    · rw [ih i x hx, zero_mul]

theorem lower {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ a b, 0 ≤ Q a b)
    (i j : Fin n) (D : ℕ) (hw : Walk Q D i j) (hmin : ∀ m < D, ¬ Walk Q m i j) :
    D + 1 ≤ (minpoly ℝ Q).natDegree := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have hint : IsIntegral ℝ Q := Algebra.IsIntegral.isIntegral Q
  have hmon : (minpoly ℝ Q).Monic := minpoly.monic hint
  set d := (minpoly ℝ Q).natDegree with hd
  set p : ℝ[X] := X ^ (D - d) * minpoly ℝ Q with hp
  have hpmon : p.Monic := (monic_X_pow _).mul hmon
  have hpdeg : p.natDegree = D := by
    rw [hp, (monic_X_pow _).natDegree_mul hmon, natDegree_X_pow]
    omega
  have hpQ : aeval Q p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  have hsum : (aeval Q p) i j = 0 := by rw [hpQ]; rfl
  rw [aeval_eq_sum_range, hpdeg, Finset.sum_range_succ] at hsum
  have hlead : p.coeff D = 1 := by
    have := hpmon.coeff_natDegree
    rwa [hpdeg] at this
  rw [Matrix.add_apply, Matrix.sum_apply, hlead, one_smul] at hsum
  have hrest : ∑ c ∈ Finset.range D, (p.coeff c • Q ^ c) i j = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [Matrix.smul_apply, pow_entry_eq_zero Q hQ c i j (hmin c (Finset.mem_range.mp hc)),
      smul_zero]
  rw [hrest, zero_add] at hsum
  have := pow_entry_pos Q hQ D i j hw
  linarith

theorem upper {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : (minpoly ℝ Q).natDegree ≤ n := by
  have h := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly Q)
    (Matrix.charpoly_monic Q).ne_zero
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  exact h

end OMA.Mo186214Proof

theorem OMA.solution : type_of% @OMA.S_mo_186214.main := by
  intro n Q hQ i j D hw hmin
  exact ⟨OMA.Mo186214Proof.lower Q hQ i j D hw hmin, OMA.Mo186214Proof.upper Q⟩
