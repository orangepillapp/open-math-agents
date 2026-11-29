import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 23, q} once the next prime reaches 53. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R2

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 23 ≤ r) →
    ∀ q : ℕ, q.Prime → q ∣ n → 53 ≤ q →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 23 → q ≤ r) →
    (∀ r ∈ n.primeFactors, r ≤ q) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    23 ∣ n → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 23 ≤ r) →
    (¬ ∃ q, q.Prime ∧ q ∣ n ∧ 53 ≤ q ∧
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 23 → q ≤ r) ∧
      (∀ r ∈ n.primeFactors, r ≤ q)) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 n odd ab card dvd45 dvd23 least
  by_cases h : ∃ q, q.Prime ∧ q ∣ n ∧ 53 ≤ q ∧
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 23 → q ≤ r) ∧
      (∀ r ∈ n.primeFactors, r ≤ q)
  · rcases h with ⟨q, hqprime, hd, hlo, hleast, hsmall⟩
    exact h1 n odd ab card dvd45 dvd23 least q hqprime hd hlo hleast hsmall
  · exact h2 n odd ab card dvd45 dvd23 least h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R2
