import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1
import Mathlib
/-! Separate the pure support {3, 5, 23} from multiples of 45 whose least extra prime is 23. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 23 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 23 ≤ r) →
    (∀ r ∈ n.primeFactors, r ≤ 23) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 23 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 23 ≤ r) →
    (∃ r ∈ n.primeFactors, 23 < r) → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 n odd ab card dvd45 dvd23 least
  by_cases hle : ∀ r ∈ n.primeFactors, r ≤ 23
  · exact h1 n odd ab card dvd45 dvd23 least hle
  · push_neg at hle
    obtain ⟨r, hr, hgt⟩ := hle
    exact h2 n odd ab card dvd45 dvd23 least ⟨r, hr, by omega⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R1
