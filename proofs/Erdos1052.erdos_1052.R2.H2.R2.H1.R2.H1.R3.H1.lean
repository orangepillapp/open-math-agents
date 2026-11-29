import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hfree hcop hdiv
  let g := Nat.gcd F Q
  have hsq : g * g ∣ c * P :=
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left F Q) (Nat.gcd_dvd_right F Q)).trans hdiv
  have hgc : g ∣ c := hfree.dvd_of_squarefree_of_mul_dvd_mul_left hsq
  have hgP : g.Coprime P := hcop.coprime_dvd_left hgc
  have hsqC : g * g ∣ c := (hgP.mul_left hgP).dvd_of_dvd_mul_right hsq
  refine ⟨by simpa only [pow_two, g] using hsqC, ?_⟩
  intro d hd
  have hdd : d * d ∣ c * P :=
    (dvd_mul_of_dvd_left (by simpa only [pow_two] using hd) Q).trans hdiv
  exact hfree.dvd_of_squarefree_of_mul_dvd_mul_left hdd
