import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 23, q, t} once a prime at least 964 bounds the factors. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R3

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 23 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 53 ≤ q →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → q ≤ s) →
    ∀ t : ℕ, t.Prime → 964 ≤ t → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 23 ≤ s) →
    (¬ ∃ q, q.Prime ∧ 53 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → q ≤ s) ∧
      ∃ t, t.Prime ∧ 964 ≤ t ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 n odd ab card dvd45 dvd23 least
  by_cases h : ∃ q, q.Prime ∧ 53 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → q ≤ s) ∧
      ∃ t, t.Prime ∧ 964 ≤ t ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 23 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨q, hqprime, hlo, hdq, hleastq, ht⟩
    rcases ht with ⟨t, htprime, htlo, hgt, hdt, hleastt, hsmall⟩
    exact h1 n odd ab card dvd45 dvd23 least q hqprime hdq hlo hleastq t htprime htlo hgt hdt
      hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd23 least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R3
