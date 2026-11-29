import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 23, 71, t} once the fifth prime is at least 173. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R10

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 23 ≤ s) →
    71 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → 71 ≤ s) →
    ∀ t : ℕ, t.Prime → 173 ≤ t → 71 < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ 71 → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 23 ≤ s) →
    (¬ (71 ∣ n ∧ (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → 71 ≤ s) ∧
      ∃ t, t.Prime ∧ 173 ≤ t ∧ 71 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ 71 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 n odd ab card dvd45 dvd23 least
  by_cases h : 71 ∣ n ∧ (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → 71 ≤ s) ∧
      ∃ t, t.Prime ∧ 173 ≤ t ∧ 71 < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ 71 → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨h71, hleast71, ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 dvd23 least h71 hleast71 t htprime htlo hqt hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd23 least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R10
