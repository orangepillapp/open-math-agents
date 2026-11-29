import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
import Mathlib

-- Step Erdos366.erdos_366.variants.weaker.R3.H1.R1.H1: cubefree normalization of D z ^ 3.
-- Strong induction on D: if D is cubefree keep (D, z); otherwise D = p ^ 3 * D' for a prime p, and
-- (D', p z) has the same value D' (p z) ^ 3 = D z ^ 3, a smaller first entry, and still every odd
-- prime factor of D' divides p z. The induction returns a cubefree D with the same value.

namespace OMAStepE366Cubefree

theorem cubefree_normal (D₀ : ℕ) : ∀ z₀ : ℕ, 0 < D₀ → 0 < z₀ →
    (∀ p ∈ D₀.primeFactors, p ≠ 2 → p ∣ z₀) →
    ∃ D z : ℕ, 0 < D ∧ 0 < z ∧ D * z ^ 3 = D₀ * z₀ ^ 3 ∧
      (∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D) ∧
      (∀ p ∈ D.primeFactors, p ≠ 2 → p ∣ z) := by
  induction D₀ using Nat.strong_induction_on with
  | _ D₀ ih =>
    intro z₀ hD₀ hz₀ hdiv
    by_cases hcf : ∀ p ∈ D₀.primeFactors, ¬ p ^ 3 ∣ D₀
    · exact ⟨D₀, z₀, hD₀, hz₀, rfl, hcf, hdiv⟩
    · push_neg at hcf
      obtain ⟨p, hp, hp3⟩ := hcf
      obtain ⟨D₁, hD₁⟩ := hp3
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : 2 ≤ p := hpp.two_le
      have hp3pos : 1 < p ^ 3 := by
        calc 1 < 2 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
      have hD₁pos : 0 < D₁ := Nat.pos_of_ne_zero (fun h => by
        rw [h, mul_zero] at hD₁
        omega)
      have hlt : D₁ < D₀ := by
        rw [hD₁]
        nlinarith
      obtain ⟨D, z, hD, hz, heq, hcfD, hdivD⟩ := ih D₁ hlt (p * z₀) hD₁pos
        (Nat.mul_pos hpp.pos hz₀) (fun q hq hq2 => by
          have hqD₀ : q ∈ D₀.primeFactors := by
            rw [Nat.mem_primeFactors] at hq ⊢
            refine ⟨hq.1, ?_, hD₀.ne'⟩
            rw [hD₁]
            exact Dvd.dvd.mul_left hq.2.1 _
          exact Dvd.dvd.mul_left (hdiv q hqD₀ hq2) p)
      refine ⟨D, z, hD, hz, ?_, hcfD, hdivD⟩
      rw [heq, hD₁]
      ring

end OMAStepE366Cubefree

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H1 :=
  fun D₀ z₀ hD₀ hz₀ hdiv => OMAStepE366Cubefree.cubefree_normal D₀ z₀ hD₀ hz₀ hdiv
