import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R2
import Mathlib.Tactic.NormNum

/-! No odd abundant number has prime support contained in {3, 5, 19, 97}: the product of the
limiting abundancy indices is 9215/4608, which is strictly less than 2. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

def fourPrimes : Finset ℕ := insert 3 (insert 5 (insert 19 {97}))

theorem four_card : fourPrimes.card = 4 := by
  unfold fourPrimes
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H2_R1_H2_R2.H1 := by
  intro n hodd hab _hcard h45 h19 _hleast h97 hleast hsmall
  have hn0 : 0 < n := hodd.pos
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have m19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0.ne'⟩
  have m97 : 97 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h97, hn0.ne'⟩
  have hsub : n.primeFactors ⊆ fourPrimes := by
    intro r hr
    by_cases h3 : r = 3
    · simp [h3, fourPrimes]
    by_cases h5 : r = 5
    · simp [h5, fourPrimes]
    by_cases h19r : r = 19
    · simp [h19r, fourPrimes]
    have : r = 97 := by
      have hge := hleast r hr h3 h5 h19r
      have hle := hsmall r hr
      omega
    simp [this, fourPrimes]
  have hcard : n.primeFactors.card ≤ 4 := by
    exact (Finset.card_le_card hsub).trans_eq four_card
  have sub : ∀ x ∈ [3, 5, 19, 97], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m19
    · exact m97
  have c3 := local_ratio_le 3 (n.factorization 3) Nat.prime_three (3 / 2) (by norm_num)
  have c5 := local_ratio_le 5 (n.factorization 5) (by norm_num) (5 / 4) (by norm_num)
  have c19 := local_ratio_le 19 (n.factorization 19) (by norm_num) (19 / 18) (by norm_num)
  have c97 := local_ratio_le 97 (n.factorization 97) (by norm_num) (97 / 96) (by norm_num)
  have bounds : List.Forall₂ (fun p c => (p ^ n.factorization p).abundancyIndex ≤ c)
      [3, 5, 19, 97] [(3 : ℚ) / 2, 5 / 4, 19 / 18, 97 / 96] :=
    .cons c3 (.cons c5 (.cons c19 (.cons c97 .nil)))
  have limit : ([(3 : ℚ) / 2, 5 / 4, 19 / 18, 97 / 96] : List ℚ).prod ≤ 2 := by
    simp [List.prod_cons]
    norm_num
  exact (exclude_full n hn0 hab [3, 5, 19, 97] (by simp) hcard sub _ bounds limit).elim
