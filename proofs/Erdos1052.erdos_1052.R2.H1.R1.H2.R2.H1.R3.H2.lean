import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3
-- Credit: @gitcommit90
-- H2 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

-- Helper lemmas.
namespace StepLemmas

lemma three_dvd {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h2 : p ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hp]
  have h3 : p ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, hp]
    simp
  omega

lemma v2_one {x : ℕ} (h4 : x % 4 = 1) : (1 + x).factorization 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 1 + x = 2 * m := ⟨(1 + x) / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hmodd]

lemma odd_sq_factor {n : ℕ} (hn : 0 < n) (h : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push_neg at h
  obtain ⟨r, hr, hrr⟩ := h
  have hmn : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
  have hr2 : r ^ 2 ∣ n := by rw [pow_two]; exact hrr.trans hmn
  have hne : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ n / 2 ^ padicValNat 2 n := (dvd_mul_right 2 2).trans hrr
    have h3 := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    rw [Nat.factorization_def n Nat.prime_two] at h3
    exact h3 h2
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by norm_num)).trans hr2, hn.ne'⟩, hne,
    (hr.pow_dvd_iff_le_factorization hn.ne').mp hr2⟩

end StepLemmas

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3.H2 := by
  intro n hn h
  have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.factorization 2 + 1 := by
    rw [h, Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  rw [← h1, Nat.factorization_prod_apply (fun p _ => by positivity)]
  calc (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_erase] at hp
        have hpp := Nat.prime_of_mem_primeFactors hp.2
        have hodd : p % 2 = 1 := by
          rcases hpp.eq_two_or_odd with h2 | h2
          · exact absurd h2 hp.1
          · exact h2
        have h0 : (1 + p ^ n.factorization p) % 2 = 0 := by
          rw [Nat.add_mod, Nat.pow_mod, hodd]
          simp
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity)
          (Nat.dvd_of_mod_eq_zero h0)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
