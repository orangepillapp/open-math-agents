import OMAStatements.S_mo_321766
import Mathlib

namespace OMA.P_mo_321766

open OMA.S_mo_321766

private theorem uniqueRep {m p a b c d : ℕ} (hm : 1 < m) (hp : p.Prime)
    (h₁ : a ^ 2 + m * b ^ 2 = p) (h₂ : c ^ 2 + m * d ^ 2 = p) : a = c ∧ b = d := by
  have ha : (a : ℤ) ^ 2 + m * (b : ℤ) ^ 2 = p := by exact_mod_cast h₁
  have hc : (c : ℤ) ^ 2 + m * (d : ℤ) ^ 2 = p := by exact_mod_cast h₂
  have hm' : (1 : ℤ) < m := by exact_mod_cast hm
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  let s : ℤ := (a : ℤ) * d + (b : ℤ) * c
  let t : ℤ := (a : ℤ) * d - (b : ℤ) * c
  let v : ℤ := (a : ℤ) * c + m * (b : ℤ) * d
  have hmc : (0 : ℤ) < m := by omega
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hprod : (p : ℤ) ∣ s * t := by
    refine ⟨(d : ℤ) ^ 2 - (b : ℤ) ^ 2, ?_⟩
    dsimp [s, t]
    linear_combination (d : ℤ) ^ 2 * ha - (b : ℤ) ^ 2 * hc
  have hpp : (p : ℤ) ^ 2 = ((a : ℤ) ^ 2 + m * (b : ℤ) ^ 2) *
      ((c : ℤ) ^ 2 + m * (d : ℤ) ^ 2) := by rw [ha, hc]; ring
  have hs_lt : s < p := by
    have hnorm : (p : ℤ) ^ 2 = (m : ℤ) * s ^ 2 + ((a : ℤ) * c - m * (b : ℤ) * d) ^ 2 := by
      rw [hpp]
      dsimp [s]
      ring
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + (p : ℤ) by positivity)
    have hpos : 0 < ((m : ℤ) - 1) * s ^ 2 :=
      mul_pos (sub_pos.mpr hm') (pow_pos (lt_of_lt_of_le hp' h) _)
    nlinarith only [hnorm, hsq, hpos, sq_nonneg ((a : ℤ) * c - m * (b : ℤ) * d)]
  have hst : -s ≤ t ∧ t ≤ s := by
    dsimp [s, t]
    have h₀ : 0 ≤ (a : ℤ) * d := by positivity
    have h₁ : 0 ≤ (b : ℤ) * c := by positivity
    omega
  have ht0 : t = 0 := by
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp hprod with hs | ht
    · have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt hs0 hs_lt hs
      omega
    · by_cases h : 0 ≤ t
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h (by omega) ht
      · have : -t = 0 :=
          Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr ht)
        omega
  have hv_sq : v ^ 2 = (p : ℤ) ^ 2 := by
    rw [hpp]
    have hid : v ^ 2 + (m : ℤ) * t ^ 2 = ((a : ℤ) ^ 2 + m * (b : ℤ) ^ 2) *
        ((c : ℤ) ^ 2 + m * (d : ℤ) ^ 2) := by dsimp [v, t]; ring
    simpa [ht0] using hid
  have hv : v = p := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with h | h
    · exact h
    · omega
  have hzero : ((a : ℤ) - c) ^ 2 + (m : ℤ) * ((b : ℤ) - d) ^ 2 = 0 := by
    dsimp [v] at hv
    linear_combination ha + hc - 2 * hv
  have hsum : (a : ℤ) - c = 0 ∧ (b : ℤ) - d = 0 := by
    have ha' : ((a : ℤ) - c) ^ 2 = 0 := by
      nlinarith only [hzero, sq_nonneg ((a : ℤ) - c), mul_nonneg hmc.le (sq_nonneg ((b : ℤ) - d))]
    have hb' : (m : ℤ) * ((b : ℤ) - d) ^ 2 = 0 := by omega
    exact ⟨eq_zero_of_pow_eq_zero ha', eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hb').resolve_left hmc.ne')⟩
  omega

private theorem squares18 {a b : ℕ} (h : a ^ 2 + b ^ 2 = 18) : a = 3 ∧ b = 3 := by
  have ha : a ≤ 4 := by
    by_contra! ha
    nlinarith only [h, Nat.mul_le_mul ha ha]
  have hb : b ≤ 4 := by
    by_contra! hb
    nlinarith only [h, Nat.mul_le_mul hb hb]
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem main : (∀ N : ℕ, RepeatedWeightedSquares N → 1 < N ∧ ¬ N.Prime) ∧
    (RepeatedWeightedSquares 18 ∧ ¬ RepeatedTwoSquares 18) := by
  constructor
  · rintro N ⟨m, a, b, c, d, hm, h₁, h₂, hd⟩
    refine ⟨?_, fun hp => ?_⟩
    · by_contra! hN
      have hb : b = 0 := by
        by_contra hb
        have hh : 1 ≤ b := by omega
        nlinarith only [h₁, hN, Nat.mul_le_mul (show 2 ≤ m by omega) (Nat.mul_le_mul hh hh)]
      have hd' : d = 0 := by
        by_contra hd'
        have hh : 1 ≤ d := by omega
        nlinarith only [h₂, hN, Nat.mul_le_mul (show 2 ≤ m by omega) (Nat.mul_le_mul hh hh)]
      simp [hb, hd'] at h₁ h₂ hd
      exact hd (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (h₁.trans h₂.symm))
    · obtain ⟨rfl, rfl⟩ := uniqueRep hm hp h₁ h₂
      simp at hd
  · refine ⟨⟨2, 0, 3, 4, 1, by decide⟩, ?_⟩
    rintro ⟨a, b, c, d, h₁, h₂, hd⟩
    obtain ⟨rfl, rfl⟩ := squares18 h₁
    obtain ⟨rfl, rfl⟩ := squares18 h₂
    exact hd (Or.inl ⟨rfl, rfl⟩)

end OMA.P_mo_321766

theorem OMA.solution : type_of% @OMA.S_mo_321766.main := OMA.P_mo_321766.main
