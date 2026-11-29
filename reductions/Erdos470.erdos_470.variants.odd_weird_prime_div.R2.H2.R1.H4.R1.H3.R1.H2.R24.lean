import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 31, 47, t} once the fifth prime is at least 101. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R24

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    31 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 31 ≤ s) →
    47 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → 47 ≤ s) →
    ∀ t : ℕ, t.Prime → 101 ≤ t → 47 < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → s ≠ 47 → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → p ≤ s) →
    (¬ (p = 31 ∧ 47 ∣ n ∧ (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → 47 ≤ s) ∧
      ∃ t, t.Prime ∧ 101 ≤ t ∧ 47 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → s ≠ 47 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd least
  by_cases h : p = 31 ∧ 47 ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → 47 ≤ s) ∧
      ∃ t, t.Prime ∧ 101 ≤ t ∧ 47 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 31 → s ≠ 47 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, h47, hleast47, ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 hd least h47 hleast47 t htprime htlo hqt hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 p hp hd least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R24
