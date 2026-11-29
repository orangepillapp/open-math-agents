import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1
import Mathlib
/-! Separate the pure support {3, 5, 17, q} when the next prime is at least 283. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 17 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 17 ≤ r) → ∀ q : ℕ, q.Prime → q ∣ n → 283 ≤ q →
    q < 512 → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 17 → q ≤ r) →
    (∀ r ∈ n.primeFactors, r ≤ q) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 17 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 17 ≤ r) → ∀ q : ℕ, q.Prime → q ∣ n → 283 ≤ q →
    q < 512 → (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 17 → q ≤ r) →
    (∃ r ∈ n.primeFactors, q < r) → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast
  by_cases hle : ∀ r ∈ n.primeFactors, r ≤ q
  · exact h1 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast hle
  · push_neg at hle
    obtain ⟨r, hr, hbig⟩ := hle
    exact h2 n odd ab card dvd45 dvd17 least17 q hqprime hd hlo hhi hleast ⟨r, hr, by omega⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H1_R1_H3_R1
