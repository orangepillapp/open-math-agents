import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3

/-!
# Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H1

For a prime `p > k + 1`, at most one of the `k + 1` consecutive numbers `n - i` (`i ≤ k`) is divisible by `p` (two of them differ by less than `p`). So the sum of `p`-adic valuations is a single term, which is at most `m`.
-/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3
-- Credit: @SulkBash

namespace Erdos396Carry

open Finset

/-- The Kummer term `⌊2n/q⌋ - 2⌊n/q⌋` is the carry indicator `[q ≤ 2 (n % q)]`. -/
lemma carry_term (n q : ℕ) (hq : 0 < q) :
    2 * n / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have hdm := Nat.div_add_mod n q
  have hr := Nat.mod_lt n hq
  have h1 : 2 * n / q = 2 * (n % q) / q + 2 * (n / q) := by
    have h2 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
      calc 2 * n = 2 * (q * (n / q) + n % q) := by rw [hdm]
        _ = 2 * (n % q) + q * (2 * (n / q)) := by ring
    rw [h2, Nat.add_mul_div_left _ _ hq]
  rw [h1, Nat.add_sub_cancel]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- Sums of Kummer terms count carries. -/
lemma carry_sum (n p : ℕ) (hp : 0 < p) (s : Finset ℕ) :
    ∑ j ∈ s, (2 * n / p ^ j - 2 * (n / p ^ j)) =
      (s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [card_filter]
  exact sum_congr rfl (fun j _ => carry_term n (p ^ j) (pow_pos hp j))

/-- A base-`p` digit `d` at position `j - 1` with `p ≤ 2 d` forces a carry at position `j`. -/
lemma digit_carry {m p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (h : p ≤ 2 * ((m / p ^ (j - 1)) % p)) :
    p ^ j ≤ 2 * (m % p ^ j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ i) h
  nlinarith [Nat.zero_le (m % p ^ i)]

/-- `p ^ L ∣ n + 1` makes every position `1 ≤ j ≤ L` carry: `n % p ^ j = p ^ j - 1`. -/
lemma carries_of_dvd {p n L j : ℕ} (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  have hq2 : 2 ≤ p ^ j := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hj1)
  have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hL
  have h0 : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hr := Nat.mod_lt n (by omega : 0 < p ^ j)
  by_contra hlt
  push_neg at hlt
  have hr1 : n % p ^ j + 1 < p ^ j := by omega
  have hdm := Nat.div_add_mod n (p ^ j)
  have hm : (n + 1) % p ^ j = n % p ^ j + 1 := by
    rw [show n + 1 = (n % p ^ j + 1) + p ^ j * (n / p ^ j) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr1]
  omega

/-- Positions `j ≤ L` with `p ^ L ∣ n + 1` lie below `log_p (2 n)`. -/
lemma log_bound {p n L j : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (hL : p ^ L ∣ n + 1) (hjL : j ≤ L) :
    j ≤ Nat.log p (2 * n) := by
  apply Nat.le_log_of_pow_le (by omega)
  calc p ^ j ≤ p ^ L := Nat.pow_le_pow_right (by omega) hjL
    _ ≤ n + 1 := Nat.le_of_dvd (by omega) hL
    _ ≤ 2 * n := by omega

end Erdos396Carry

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3.H1 := by
  intro k n p m hp hkn hkp hm
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    have hi0' := mem_range.mp hi0
    rw [sum_eq_single i0]
    · exact hm i0 (by omega)
    · intro j hj hji
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      have hj' := mem_range.mp hj
      rcases lt_or_gt_of_ne hji with h | h
      · have hd := Nat.dvd_sub hdj hd0
        have he : n - j - (n - i0) = i0 - j := by omega
        rw [he] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · have hd := Nat.dvd_sub hd0 hdj
        have he : n - i0 - (n - j) = j - i0 := by omega
        rw [he] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    · intro h
      exact absurd hi0 h
  · push_neg at hex
    rw [sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi))]
    exact Nat.zero_le _
