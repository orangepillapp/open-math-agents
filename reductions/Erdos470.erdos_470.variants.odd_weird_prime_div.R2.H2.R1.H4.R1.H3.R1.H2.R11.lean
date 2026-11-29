import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 29, 67, t}. Every prime above 67 is already large enough. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R11

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    29 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 29 ≤ s) →
    67 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → 67 ≤ s) →
    ∀ t : ℕ, t.Prime → 71 ≤ t → 67 < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ 67 → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → p ≤ s) →
    (¬ (p = 29 ∧ 67 ∣ n ∧ (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → 67 ≤ s) ∧
      ∃ t, t.Prime ∧ 71 ≤ t ∧ 67 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ 67 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd least
  by_cases h : p = 29 ∧ 67 ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → 67 ≤ s) ∧
      ∃ t, t.Prime ∧ 71 ≤ t ∧ 67 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ 67 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, h67, hleast67, ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 hd least h67 hleast67 t htprime htlo hqt hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 p hp hd least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R11
