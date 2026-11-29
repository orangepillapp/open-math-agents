import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3.H1 := by
  intro k n p m hp hkn hkp hm
  by_cases hex : ∃ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≠ 0
  · obtain ⟨i₀, hi₀, hnz⟩ := hex
    have hi₀le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
    have hdiv₀ : p ∣ n - i₀ := by
      by_contra hnd
      exact hnz (padicValNat.eq_zero_of_not_dvd hnd)
    have hother : ∀ j ∈ Finset.range (k + 1), j ≠ i₀ → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_contra hjnz
      have hdivj : p ∣ n - j := by
        by_contra hnd
        exact hjnz (padicValNat.eq_zero_of_not_dvd hnd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p ∣ i₀ - j := by
          have heq : (n - j) - (n - i₀) = i₀ - j := by omega
          rw [← heq]
          exact Nat.dvd_sub hdivj hdiv₀
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have hd : p ∣ j - i₀ := by
          have heq : (n - i₀) - (n - j) = j - i₀ := by omega
          rw [← heq]
          exact Nat.dvd_sub hdiv₀ hdivj
        have hle := Nat.le_of_dvd (by omega) hd
        omega
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ hother]
    exact hm i₀ hi₀le
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact Nat.zero_le m
