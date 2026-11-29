import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2

namespace Erdos366NormSixth

theorem key (A B U V : ℕ)
    (h : (B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3) ^ 3
      + A * B ^ 2 * (3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)) ^ 3
      + A ^ 2 * B * (3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)) ^ 3
      = 3 * A * B * (B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3)
        * (3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3))
        * (3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)) + 1) :
    A * U ^ 3 + 1 = B * V ^ 3 ∨ B * V ^ 3 + 1 = A * U ^ 3 := by
  have hz := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hz
  have h6 : ((A : ℤ) * U ^ 3 - B * V ^ 3) ^ 6 = 1 := by linear_combination hz
  have ha : |(A : ℤ) * U ^ 3 - B * V ^ 3| ^ 6 = 1 := by rw [← abs_pow, h6, abs_one]
  have h1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).mp ha
  have eP : ((A * U ^ 3 : ℕ) : ℤ) = (A : ℤ) * U ^ 3 := by push_cast; ring
  have eQ : ((B * V ^ 3 : ℕ) : ℤ) = (B : ℤ) * V ^ 3 := by push_cast; ring
  rw [← eP, ← eQ] at h1
  generalize A * U ^ 3 = P at *
  generalize B * V ^ 3 = Q at *
  rcases (abs_eq zero_le_one).mp h1 with e | e
  · right; omega
  · left; omega

end Erdos366NormSixth

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H1 := by
  intro A B U V
  exact Erdos366NormSixth.key A B U V
