import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2

-- Step Erdos1052.erdos_1052.R4.H2.R2.H1: 1 + sum is at most the product of (1 + f x) by induction; then solve the abundancy inequality for the sum

namespace OMA.P_Erdos1052_sumprod

theorem part1 (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ 1 + f a)]

theorem step : (∀ (S : Finset ℕ) (f : ℕ → ℚ), (∀ x ∈ S, 0 ≤ f x) →
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x)) ∧
  (∀ (a : ℕ) (S : Finset ℕ) (f : ℕ → ℚ), 1 ≤ a → (∀ x ∈ S, 0 ≤ f x) →
    (1 + (1 : ℚ) / ((2 : ℚ) ^ a)) * ∏ x ∈ S, (1 + f x) ≤ 2 →
    ∑ x ∈ S, f x ≤ ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1)) := by
  refine ⟨part1, ?_⟩
  intro a S f ha hf h
  have h1 := part1 S f hf
  have ht : (0 : ℚ) < 2 ^ a := by positivity
  rw [le_div_iff₀ (by positivity)]
  have e : (1 + (1 : ℚ) / 2 ^ a) * ∏ x ∈ S, (1 + f x) =
      (2 ^ a + 1) * (∏ x ∈ S, (1 + f x)) / 2 ^ a := by
    field_simp
  rw [e, div_le_iff₀ ht] at h
  nlinarith [mul_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ a + 1) (sub_nonneg.mpr h1)]

end OMA.P_Erdos1052_sumprod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H1 :=
  OMA.P_Erdos1052_sumprod.step
