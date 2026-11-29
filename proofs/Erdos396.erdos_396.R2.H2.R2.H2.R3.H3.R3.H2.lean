import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3

-- Credit: @ptc-prover-bot
/-!
Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R3, step H2: m.descFactorial 9 divides m!, and p > m does not divide m!.

Proof idea. Kummer (Nat.factorization_choose'): the p-adic valuation of C(2n, n) = C(n + n, n) counts the j in [1, log_p(2n)] with p^j <= 2 (n mod p^j). Nat.mod_pow_succ splits n mod p^(r+1) as n mod p^r + p^r d_r, so a digit d_r >= p/2 gives such a carry at r + 1.
-/

namespace E13K

/-- Kummer: a carry at position j (p^j ≤ 2 (n mod p^j)) gives p ∣ C(2n, n). -/
theorem carry {p n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hle : p ^ j ≤ 2 * n := hcarry.trans (by have := Nat.mod_le n (p ^ j); omega)
  have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩⟩
    · rw [← two_mul]; omega
    · rw [← two_mul]; exact hcarry
  exact (hp.dvd_iff_one_le_factorization (ne_of_gt (Nat.centralBinom_pos n))).mpr hpos

/-- A base-p digit d_r of n with p ≤ 2 d_r gives a carry at position r + 1. -/
theorem digit {p n r : ℕ} (h : p ≤ 2 * ((n / p ^ r) % p)) : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left (p ^ r) h
    _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

/-- 2 (n / p^j) < (2n) / p^j means a carry at position j. -/
theorem carry_of_div {p n j : ℕ} (hp : p.Prime) (h : 2 * (n / p ^ j) < (2 * n) / p ^ j) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  by_contra hlt
  push_neg at hlt
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hm := Nat.mod_add_div n (p ^ j)
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    calc 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) := by rw [hm]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  have h3 : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
    rw [e, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hlt, zero_add]
  omega

theorem s1 : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom :=
  fun _ _ _ hp hj h => carry hp hj h

theorem s2 : ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → p ∣ n.centralBinom :=
  fun _ _ _ hp h => carry hp (by omega) (digit h)

theorem s3 : ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom :=
  fun _ _ _ hp hj h => carry hp hj (carry_of_div hp h)

theorem s4 : ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0 := by
  intro m p hm hp hlt
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h1 : m.descFactorial 9 ∣ m.factorial := Dvd.intro_left _ (Nat.factorial_mul_descFactorial hm)
  have := (hp.dvd_factorial).mp (hd.trans h1)
  omega

theorem s5 : ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  intro n p _ _
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have := digit hj.2
  rwa [Nat.sub_add_cancel hj.1.1] at this

theorem s6 : ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card := by
  intro n p hp _
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have h := digit hj.2
  rw [Nat.sub_add_cancel hj.1.1] at h
  have hle : p ^ j ≤ 2 * n := h.trans (by have := Nat.mod_le n (p ^ j); omega)
  exact Nat.le_log_of_pow_le hp.one_lt hle

end E13K

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3.H2 := E13K.s4

