import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate pure supports {3, 5, p, q} for a least extra prime p in {31, 37, 41, 43}. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → p ≤ r) →
    ∀ q : ℕ, q.Prime → p < q → q ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ p → q ≤ r) →
    (∀ r ∈ n.primeFactors, r ≤ q) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → p ≤ r) →
    (¬ (p ∈ ([31, 37, 41, 43] : List ℕ) ∧ ∃ q, q.Prime ∧ p < q ∧ q ∣ n ∧
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ p → q ≤ r) ∧
      (∀ r ∈ n.primeFactors, r ≤ q))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd least
  by_cases h : p ∈ ([31, 37, 41, 43] : List ℕ) ∧ ∃ q, q.Prime ∧ p < q ∧ q ∣ n ∧
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ p → q ≤ r) ∧
      (∀ r ∈ n.primeFactors, r ≤ q)
  · rcases h with ⟨hbig, ⟨q, hqprime, hgt, hdq, hleast, hsmall⟩⟩
    exact h1 n odd ab card dvd45 p hbig hd least q hqprime hgt hdq hleast hsmall
  · exact h2 n odd ab card dvd45 p hp hd least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R2
