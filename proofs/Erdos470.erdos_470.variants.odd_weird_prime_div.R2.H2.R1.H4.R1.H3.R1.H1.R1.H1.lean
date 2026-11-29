import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Tactic.NormNum

/-! No odd abundant number has prime support contained in {3, 5, 23}: the product of the
limiting abundancy indices is 345/176, which is strictly less than 2. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

def threePrimes : Finset ℕ := insert 3 (insert 5 {23})

theorem three_card : threePrimes.card = 3 := by
  unfold threePrimes
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro n hodd hab _hcard h45 h23 hleast hsmall
  have hn0 : 0 < n := hodd.pos
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have m23 : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23, hn0.ne'⟩
  have hsub : n.primeFactors ⊆ threePrimes := by
    intro r hr
    by_cases h3 : r = 3
    · simp [h3, threePrimes]
    by_cases h5 : r = 5
    · simp [h5, threePrimes]
    have : r = 23 := by
      have hge := hleast r hr h3 h5
      have hle := hsmall r hr
      omega
    simp [this, threePrimes]
  have hcard : n.primeFactors.card ≤ 3 :=
    (Finset.card_le_card hsub).trans_eq three_card
  have sub : ∀ x ∈ [3, 5, 23], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m23
  have c3 := local_ratio_le 3 (n.factorization 3) Nat.prime_three (3 / 2) (by norm_num)
  have c5 := local_ratio_le 5 (n.factorization 5) (by norm_num) (5 / 4) (by norm_num)
  have c23 := local_ratio_le 23 (n.factorization 23) (by norm_num) (23 / 22) (by norm_num)
  have bounds : List.Forall₂ (fun p c => (p ^ n.factorization p).abundancyIndex ≤ c)
      [3, 5, 23] [(3 : ℚ) / 2, 5 / 4, 23 / 22] :=
    .cons c3 (.cons c5 (.cons c23 .nil))
  have limit : ([(3 : ℚ) / 2, 5 / 4, 23 / 22] : List ℚ).prod ≤ 2 := by
    simp [List.prod_cons]
    norm_num
  exact (exclude_full n hn0 hab [3, 5, 23] (by simp) hcard sub _ bounds limit).elim
