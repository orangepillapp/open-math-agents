import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1
import Mathlib
/-! Separate the pure support {3, 5, 19, 191, t}. Every prime above 191 is already large enough. -/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H4_R3

def H1 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    19 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 19 ≤ s) →
    191 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → 191 ≤ s) →
    ∀ t : ℕ, t.Prime → 193 ≤ t → 191 < t → t ∣ n →
    (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ 191 → t ≤ s) →
    (∀ s ∈ n.primeFactors, s ≤ t) → n.Pseudoperfect

def H2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n →
    19 ∣ n → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → 19 ≤ s) →
    ∀ q ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] : List ℕ), q.Prime →
    q ∣ n → 19 < q → (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → q ≤ s) →
    (¬ (q = 191 ∧ ∃ t, t.Prime ∧ 193 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t))) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 n odd ab card dvd45 dvd19 least19 q hqmem hqprime hd hgt hleast
  by_cases h : q = 191 ∧ ∃ t, t.Prime ∧ 193 ≤ t ∧ q < t ∧ t ∣ n ∧
      (∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ 19 → s ≠ q → t ≤ s) ∧
      (∀ s ∈ n.primeFactors, s ≤ t)
  · rcases h with ⟨rfl, ⟨t, htprime, htlo, hqt, hdt, hleastt, hsmall⟩⟩
    exact h1 n odd ab card dvd45 dvd19 least19 hd hleast t htprime htlo hqt hdt hleastt hsmall
  · exact h2 n odd ab card dvd45 dvd19 least19 q hqmem hqprime hd hgt hleast h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H4_R3
