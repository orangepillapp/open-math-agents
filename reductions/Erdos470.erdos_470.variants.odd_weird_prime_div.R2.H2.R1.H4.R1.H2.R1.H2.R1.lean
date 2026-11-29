import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1
import Mathlib
/-! Split the fourth-prime band {89, 97, 101} into the pure 89-power and the rest. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) → 89 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → 89 ≤ r) →
    (∀ r ∈ n.primeFactors, r ≤ 89) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) → 89 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → 89 ≤ r) →
    (∃ r ∈ n.primeFactors, 89 < r) → n.Pseudoperfect

def H3 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) → 97 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → 97 ≤ r) → n.Pseudoperfect

def H4 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) → 101 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → 101 ≤ r) → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n odd ab card dvd45 dvd19 least q qmem _qprime qdvd _qgt leastq
  rcases List.mem_cons.mp qmem with rfl | qmem
  · by_cases hle : ∀ r ∈ n.primeFactors, r ≤ 89
    · exact h1 n odd ab card dvd45 dvd19 least qdvd leastq hle
    · push_neg at hle
      obtain ⟨r, hr, hgt⟩ := hle
      exact h2 n odd ab card dvd45 dvd19 least qdvd leastq ⟨r, hr, by omega⟩
  rcases List.mem_cons.mp qmem with rfl | qmem
  · exact h3 n odd ab card dvd45 dvd19 least qdvd leastq
  · rw [List.mem_singleton] at qmem
    subst q
    exact h4 n odd ab card dvd45 dvd19 least qdvd leastq

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R1
