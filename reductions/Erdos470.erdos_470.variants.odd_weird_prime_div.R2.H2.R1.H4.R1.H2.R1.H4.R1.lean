import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1
import Mathlib
/-! Separate pure supports {3, 5, 19, q} for q from 137 through 191. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) →
    ∀ q ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] : List ℕ), q.Prime → q ∣ n →
      19 < q → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → q ≤ r) →
      (∀ r ∈ n.primeFactors, r ≤ q) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) →
    ∀ q ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] : List ℕ), q.Prime → q ∣ n →
      19 < q → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → q ≤ r) →
      (∃ r ∈ n.primeFactors, q < r) → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 n odd ab card dvd45 dvd19 least19 q hq hqprime hd hgt hleast
  by_cases hle : ∀ r ∈ n.primeFactors, r ≤ q
  · exact h1 n odd ab card dvd45 dvd19 least19 q hq hqprime hd hgt hleast hle
  · push_neg at hle
    obtain ⟨r, hr, hbig⟩ := hle
    exact h2 n odd ab card dvd45 dvd19 least19 q hq hqprime hd hgt hleast ⟨r, hr, by omega⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H4_R1
