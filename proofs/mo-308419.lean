import OMAStatements.S_mo_308419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308419.main := by
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 1)
  have hkB : B < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk1 : 1 < k := by
    exact_mod_cast (le_max_right B 1).trans_lt hk
  let a := 2 * k + 1
  let b := 2 * k + 3
  let α : ℤ := -((a : ℤ) ^ 2 + a + 1)
  have ha : 0 < a := by dsimp [a]; omega
  have hc : a.Coprime b := by
    rw [show b = 2 + a by dsimp [a, b]; omega, Nat.coprime_add_self_right,
      Nat.coprime_two_right]
    exact ⟨k, rfl⟩
  refine ⟨a, b, α, ha, by dsimp [a, b]; omega, by dsimp [a, b]; omega, hc, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a, b, α]
    push_cast
    nlinarith [show (0 : ℤ) ≤ k by positivity]
  · dsimp [a, b, α]
    push_cast
    nlinarith [sq_nonneg (k : ℤ), show (0 : ℤ) ≤ k by positivity]
  · rw [Int.modEq_iff_dvd]
    refine ⟨(k : ℤ) + 1, ?_⟩
    dsimp [a, b, α]
    push_cast
    ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * (k : ℤ) ^ 2 + 2 * k + 1), ?_⟩
    dsimp [a, b, α]
    push_cast
    ring
  · have hα : α ≤ 0 := neg_nonpos.mpr (by positivity)
    rw [abs_of_nonpos hα, Int.cast_neg]
    have hq : (0 : ℝ) < ((a ^ 2 + b ^ 2 : ℕ) : ℝ) := by positivity
    have hs : Real.sqrt ((a ^ 2 + b ^ 2 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      dsimp [a, b]
      push_cast
      nlinarith [sq_nonneg (k : ℝ), show (0 : ℝ) ≤ k by positivity]
    apply hkB.trans_le
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hq)).mpr
    calc
      (k : ℝ) * Real.sqrt ((a ^ 2 + b ^ 2 : ℕ) : ℝ) ≤ k * (4 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ -(α : ℝ) := by
        dsimp [a, α]
        push_cast
        nlinarith [show (0 : ℝ) ≤ k by positivity]
