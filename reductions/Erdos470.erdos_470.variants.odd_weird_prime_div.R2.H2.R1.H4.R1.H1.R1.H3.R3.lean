import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1
import Mathlib
/-! Separate the pure support {3, 5, 17, 509, t}. Every prime above 509 is already large enough. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R3

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    509 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → 509 ≤ s) →
    ∀ t : ℕ, t.Prime → 521 ≤ t → 509 < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ 509 → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 283 ≤ q → q < 512 →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → q ≤ s) →
    (¬ (q = 509 ∧ ∃ t, t.Prime ∧ 521 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast
  by_cases h : q = 509 ∧ ∃ t, t.Prime ∧ 521 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 dvd17 least17 hd hleast t htprime htlo hqt hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R3
