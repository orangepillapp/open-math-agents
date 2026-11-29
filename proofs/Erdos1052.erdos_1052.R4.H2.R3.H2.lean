import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

-- Step Erdos1052.erdos_1052.R4.H2.R3.H2: a repeated odd prime power is at least 9; even exponent gives an odd square (valuation 1, not -1 mod 3), odd exponent is at least 3

namespace OMA.P_Erdos1052_rfourdich

-- One more than a square is never divisible by 3.
theorem sq3 (m : ℕ) : ¬ 3 ∣ 1 + m * m := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ m = 3 * t + r :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 3).symm⟩
  have e : (3 * t + r) * (3 * t + r) = 3 * (3 * (t * t) + 2 * (t * r)) + r * r := by ring
  rw [e]
  interval_cases r <;> omega

-- One more than an odd square is exactly divisible by 2.
theorem sq4 (m : ℕ) (hm : Odd m) : (1 + m * m).factorization 2 = 1 := by
  obtain ⟨j, rfl⟩ := hm
  have e : (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 := by ring
  rw [e]
  generalize j * j + j = s
  have hne : 1 + (4 * s + 1) ≠ 0 := by omega
  have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp (by omega)
  have h2 : ¬ 2 ≤ (1 + (4 * s + 1)).factorization 2 := by
    intro h
    have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h
    have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [e4] at h4
    omega
  omega

-- A repeated odd prime power is at least 9; an even exponent gives a square, an odd one is at least 3.
theorem dich : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      9 ≤ p ^ n.factorization p ∧
      ((Even (n.factorization p) ∧ (1 + p ^ n.factorization p).factorization 2 = 1 ∧
          ¬ 3 ∣ 1 + p ^ n.factorization p) ∨
       (Odd (n.factorization p) ∧ 3 ≤ n.factorization p ∧ 27 ≤ p ^ n.factorization p)) := by
  intro n _ p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpm, hp2, he⟩ := hp
  have hpr := Nat.prime_of_mem_primeFactors hpm
  have hodd := hpr.odd_of_ne_two hp2
  have h3 : 3 ≤ p := by
    have := hpr.two_le
    omega
  generalize n.factorization p = e at he ⊢
  have h9 : 9 ≤ p ^ e := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  refine ⟨h9, ?_⟩
  rcases Nat.even_or_odd e with hev | hod
  · left
    obtain ⟨k, hk⟩ := hev
    have hsq : p ^ e = p ^ k * p ^ k := by rw [hk, pow_add]
    rw [hsq]
    exact ⟨⟨k, hk⟩, sq4 _ hodd.pow, sq3 _⟩
  · right
    obtain ⟨k, hk⟩ := hod
    have he3 : 3 ≤ e := by omega
    refine ⟨⟨k, hk⟩, he3, ?_⟩
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left h3 3
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he3

end OMA.P_Erdos1052_rfourdich

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H2 :=
  OMA.P_Erdos1052_rfourdich.dich
