import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1
import Mathlib
/-! Separate the pure support {3, 5, 17, q, t} for 257 ≤ q < 283 once a prime at least 65537 bounds the factors. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 257 ≤ q →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → q ≤ s) →
    ∀ t : ℕ, t.Prime → 65537 ≤ t → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 240 ≤ q → q < 283 →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → q ≤ s) →
    (¬ (257 ≤ q ∧ ∃ t, t.Prime ∧ 65537 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast
  by_cases h : 257 ≤ q ∧ ∃ t, t.Prime ∧ 65537 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨h257, ⟨t, htprime, htlo, hgt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 dvd17 least17 q hqprime hd h257 hleast t htprime htlo hgt hdt
      hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H2_R2
