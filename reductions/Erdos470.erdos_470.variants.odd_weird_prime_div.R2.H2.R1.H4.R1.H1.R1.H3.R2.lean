import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1
import Mathlib
/-! Separate the pure support {3, 5, 17, q, t} once a prime at least 2674 bounds the factors. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R2

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 283 ≤ q →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → q ≤ s) →
    ∀ t : ℕ, t.Prime → 2674 ≤ t → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    17 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 17 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 283 ≤ q → q < 512 →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → q ≤ s) →
    (¬ ∃ t, t.Prime ∧ 2674 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast
  by_cases h : ∃ t, t.Prime ∧ 2674 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 17 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨t, htprime, htlo, hgt, hdt, hleastt, hsmall⟩
    exact h1 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hleast t htprime htlo hgt hdt
      hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R2
