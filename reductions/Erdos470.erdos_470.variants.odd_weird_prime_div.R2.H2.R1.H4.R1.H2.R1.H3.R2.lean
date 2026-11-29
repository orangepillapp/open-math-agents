import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1
import Mathlib
/-! Separate pure supports {3, 5, 19, q, t} for q in the 103–131 band once a prime at least 1399 bounds the factors. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H3_R2

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    19 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 19 ≤ s) →
    ∀ q ∈ ([103, 107, 109, 113, 127, 131] : List ℕ), q.Prime →
    q ∣ n → 19 < q → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → q ≤ s) →
    ∀ t : ℕ, t.Prime → 1399 ≤ t → q < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ q → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    19 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 19 ≤ s) →
    ∀ q ∈ ([103, 107, 109, 113, 127, 131] : List ℕ), q.Prime →
    q ∣ n → 19 < q → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → q ≤ s) →
    (¬ ∃ t, t.Prime ∧ 1399 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 n odd ab card dvd45 dvd19 least19 q hqmem hqprime hd hgt hleast
  by_cases h : ∃ t, t.Prime ∧ 1399 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩
    exact h1 n odd ab card dvd45 dvd19 least19 q hqmem hqprime hd hgt hleast t htprime htlo hqt
      hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd19 least19 q hqmem hqprime hd hgt hleast h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H3_R2
