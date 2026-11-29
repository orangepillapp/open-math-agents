import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Put K = (k+1)! and G = gcd(n - i, K). Since K | n + 1, G divides (n + 1) - (n - i) = i + 1, and
i! (k-i)! (i+1) = (i+1)! (k-i)! divides K, so K = i! (k-i)! G c. Then lcm(n - i, K) = (n - i) K / G
= (n - i) i! (k-i)! c divides m. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro k n m hkn hK hnm hall i hi
  obtain ⟨K, hKd⟩ : ∃ K, K = (k + 1).factorial := ⟨_, rfl⟩
  rw [← hKd] at hK
  have hKpos : 0 < K := hKd ▸ Nat.factorial_pos _
  obtain ⟨G, hGd⟩ : ∃ G, G = Nat.gcd (n - i) K := ⟨_, rfl⟩
  have hG1 : G ∣ n - i := hGd ▸ Nat.gcd_dvd_left _ _
  have hG2 : G ∣ K := hGd ▸ Nat.gcd_dvd_right _ _
  have hGi : G ∣ i + 1 := by
    have h2 : G ∣ (n - i) + (i + 1) := by
      rw [show n - i + (i + 1) = n + 1 by omega]
      exact dvd_trans hG2 hK
    exact (Nat.dvd_add_right hG1).mp h2
  have hF : i.factorial * (k - i).factorial * (i + 1) ∣ K := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (show i + 1 ≤ k + 1 by omega)
    rw [show k + 1 - (i + 1) = k - i by omega, Nat.factorial_succ i, ← hKd] at h
    calc i.factorial * (k - i).factorial * (i + 1)
        = (i + 1) * i.factorial * (k - i).factorial := by ring
      _ ∣ K := h
  obtain ⟨c, hc⟩ := dvd_trans (mul_dvd_mul_left (i.factorial * (k - i).factorial) hGi) hF
  have hlcm : Nat.lcm (n - i) K ∣ m := Nat.lcm_dvd (hall i hi) (dvd_trans hK hnm)
  have hgl : G * Nat.lcm (n - i) K = (n - i) * K := by
    rw [hGd]
    exact Nat.gcd_mul_lcm _ _
  have hGpos : 0 < G := Nat.pos_of_dvd_of_pos hG2 hKpos
  have hL : Nat.lcm (n - i) K = (n - i) * (i.factorial * (k - i).factorial) * c := by
    apply Nat.eq_of_mul_eq_mul_left hGpos
    rw [hgl, hc]
    ring
  rw [mul_assoc]
  exact dvd_trans (Dvd.intro c hL.symm) hlcm
