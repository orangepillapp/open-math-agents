import OMAStatements.S_oeis_a094043
import Mathlib

namespace DecimalNonmembers
open OMA.S_oeis_a094043

/-- A proper divisor shared with the base prevents a term from occurring. -/
theorem excluded (l : List ℕ) {d m : ℕ} (hd : d ∣ 10) (hd₁ : 1 < d)
    (hdm : d < m) (hm : d ∣ m) : step l ≠ m := by
  intro heq
  by_cases hs : {k | ok l k}.Nonempty
  · have hadm : ok l m := by
      rw [← heq]
      exact Nat.sInf_mem hs
    obtain hempty | hp := hadm.2.2.2.2
    · have hl : l = [] := List.length_eq_zero_iff.mp hempty
      subst l
      have hfirst : step [] ≤ 1 := Nat.sInf_le (show ok [] 1 by norm_num [ok])
      omega
    · have hcat : cat (l ++ [m]) = cat l * 10 ^ (Nat.digits 10 m).length + m := by
        simp [cat, List.foldl_append]
      rw [hcat] at hp
      have hlen := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr
        (show m ≠ 0 by omega) : Nat.digits 10 m ≠ [])
      have hpow := hd.trans (dvd_pow_self 10 hlen.ne')
      have hdiv := dvd_add (dvd_mul_of_dvd_right hpow (cat l)) hm
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  · have hzero : step l = 0 := by simp [step, Set.not_nonempty_iff_eq_empty.mp hs]
    omega
end DecimalNonmembers

open OMA.S_oeis_a094043 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094043.main) := by
  intro h
  have hfour : (4 : ℕ) ∈ {m : ℕ | 1 ≤ m ∧ ∀ n ≥ 1, a n ≠ m} := by
    exact ⟨by decide, fun n _ => DecimalNonmembers.excluded (lst (n-1)) (d := 2)
      (by decide) (by decide) (by decide) (by decide)⟩
  rw [h] at hfour
  norm_num at hfour
