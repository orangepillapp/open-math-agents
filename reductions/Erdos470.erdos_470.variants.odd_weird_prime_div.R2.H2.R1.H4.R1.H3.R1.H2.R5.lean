import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 29, q, t} once a prime at least 489 bounds the factors. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R5

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    29 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 29 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 37 ≤ q →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → q ≤ s) →
    ∀ t : ℕ, t.Prime → 489 ≤ t → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → p ≤ s) →
    (¬ (p = 29 ∧ ∃ q, q.Prime ∧ 37 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → q ≤ s) ∧
      ∃ t, t.Prime ∧ 489 ≤ t ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd least
  by_cases h : p = 29 ∧ ∃ q, q.Prime ∧ 37 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → q ≤ s) ∧
      ∃ t, t.Prime ∧ 489 ≤ t ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 29 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, ⟨q, hqprime, hlo, hdq, hleastq, ht⟩⟩
    rcases ht with ⟨t, htprime, htlo, hgt, hdt, hleastt, hsmall⟩
    exact h1 n odd ab card dvd45 hd least q hqprime hdq hlo hleastq t htprime htlo hgt hdt
      hleastt hsmall
  · exact h2 n odd ab card dvd45 p hp hd least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R5
