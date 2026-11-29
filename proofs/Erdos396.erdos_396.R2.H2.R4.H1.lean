import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4
import Mathlib

namespace OMA.Fable

theorem prime_dvd_desc (p n : ℕ) (hp : p.Prime) :
    ∀ m, p ∣ n.descFactorial m → ∃ i < m, p ∣ n - i := by
  intro m
  induction m with
  | zero =>
    intro h
    rw [Nat.descFactorial_zero] at h
    exact absurd h hp.not_dvd_one
  | succ m ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨m, Nat.lt_succ_self m, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h2
      exact ⟨i, Nat.lt_succ_of_lt hi, hd⟩

theorem kummer_Ico (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  simp only [← two_mul]

theorem kummer_Icc (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff, two_mul]

theorem dvd_central_of_window (n p j m : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (h1 : (2 * m + 1) * p ^ j ≤ 2 * n) (h2 : 2 * n < (2 * m + 2) * p ^ j) :
    p ∣ n.centralBinom := by
  have e1 : (2 * m + 1) * p ^ j = 2 * (m * p ^ j) + p ^ j := by ring
  have e2 : (2 * m + 2) * p ^ j = 2 * (m * p ^ j) + 2 * p ^ j := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hpos : 0 < p ^ j := Nat.pow_pos hp.pos
  have hq : n / p ^ j = m :=
    Nat.div_eq_of_lt_le (by omega) (by rw [add_mul, one_mul]; omega)
  have hmod := Nat.div_add_mod n (p ^ j)
  rw [hq, Nat.mul_comm] at hmod
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  have hlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩

theorem not_dvd_central (k n p : ℕ) (hp : p.Prime) (hkp : 2 * k < p) (hkn : k ≤ n)
    (hd : p ∣ n.descFactorial (k + 1)) (hn : 2 * n < p ^ 2) : ¬ p ∣ n.centralBinom := by
  intro hdvd
  obtain ⟨i, hi, c, hc⟩ := prime_dvd_desc p n hp (k + 1) hd
  have hmod : n % p = i := by
    have hn' : n = p * c + i := by omega
    rw [hn', Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
  rw [kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)] at h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  obtain ⟨⟨hj1, _⟩, hle⟩ := hj
  by_cases hj2 : j = 1
  · subst hj2
    rw [pow_one, hmod] at hle
    omega
  · have h2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : n % p ^ j ≤ n := Nat.mod_le n _
    omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4.H1 := by
  exact ⟨fun n p j m hp hj h1 h2 => OMA.Fable.dvd_central_of_window n p j m hp hj h1 h2,
    fun k n p hp hkp hkn hd hn => OMA.Fable.not_dvd_central k n p hp hkp hkn hd hn⟩
