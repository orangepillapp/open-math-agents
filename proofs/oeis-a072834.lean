import OMAStatements.S_oeis_a072834
import Mathlib

namespace OMA.S_oeis_a072834

open Filter Topology

theorem a_formula (n : ℕ) : a n = 4*n + pa (n%4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
      rw [a, ih k (by omega)]
      have hm : (k+4)%4 = k%4 := by omega
      rw [hm]
      omega

theorem pa_le (n : ℕ) : pa n ≤ 4 := by
  unfold pa
  split_ifs <;> omega

theorem a_limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds 4) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have hp : Filter.Tendsto (fun n : ℕ => (pa (n%4) : ℝ) / n) atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpn : (pa (n%4) : ℝ) ≤ 4 := by exact_mod_cast pa_le (n%4)
    exact div_le_div_of_nonneg_right hpn (by positivity)
  have hs := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (nhds 4)).add hp
  have he : (fun n : ℕ => (4 : ℝ) + (pa (n%4) : ℝ) / n) =ᶠ[atTop] (fun n : ℕ => (a n : ℝ) / n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [a_formula]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  simpa using (hs.congr' he)

theorem a_lower (n : ℕ) (hn : 0 < n) : (4 : ℝ) ≤ (a n : ℝ) / n := by
  rw [a_formula]
  push_cast
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hn').2
  nlinarith [show (0 : ℝ) ≤ (pa (n%4) : ℝ) by positivity]

end OMA.S_oeis_a072834


theorem OMA.solution : type_of% @OMA.S_oeis_a072834.main := by
  refine ⟨OMA.S_oeis_a072834.a_formula, OMA.S_oeis_a072834.a_limit, OMA.S_oeis_a072834.a_lower, ?_⟩
  intro n
  rfl