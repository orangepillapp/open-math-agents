import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate pure supports {3, 5, p} for p in {29, 31, 37, 41, 43}. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → p ≤ r) →
      (∀ r ∈ n.primeFactors, r ≤ p) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    ∀ p ∈ ([29, 31, 37, 41, 43] : List ℕ), p ∣ n →
      (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → p ≤ r) →
      (∃ r ∈ n.primeFactors, p < r) → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 n odd ab card dvd45 p hp hd hleast
  by_cases hle : ∀ r ∈ n.primeFactors, r ≤ p
  · exact h1 n odd ab card dvd45 p hp hd hleast hle
  · push_neg at hle
    obtain ⟨r, hr, hgt⟩ := hle
    exact h2 n odd ab card dvd45 p hp hd hleast ⟨r, hr, by omega⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R1
