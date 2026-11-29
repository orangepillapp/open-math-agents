import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate pure supports {3, 5, 43, q, t} once the fourth prime is at least 53. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R10

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    43 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 43 ≤ s) →
    ∀ q : ℕ, q.Prime → q ∣ n → 53 ≤ q →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → q ≤ s) →
    ∀ t : ℕ, t.Prime → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → p ≤ s) →
    (¬ (p = 43 ∧ ∃ q, q.Prime ∧ 53 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → q ≤ s) ∧
      ∃ t, t.Prime ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd least
  by_cases h : p = 43 ∧ ∃ q, q.Prime ∧ 53 ≤ q ∧ q ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → q ≤ s) ∧
      ∃ t, t.Prime ∧ q < t ∧ t ∣ n ∧
        (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 43 → s ≠ q → t ≤ s) ∧
        (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, ⟨q, hqprime, hlo, hdq, hleastq, ht⟩⟩
    rcases ht with ⟨t, htprime, hqt, hdt, hleastt, hsmall⟩
    exact h1 n odd ab card dvd45 hd least q hqprime hdq hlo hleastq t htprime hqt hdt
      hleastt hsmall
  · exact h2 n odd ab card dvd45 p hp hd least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R10
