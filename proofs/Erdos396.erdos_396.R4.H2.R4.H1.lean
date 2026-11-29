import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4
import Mathlib

namespace OMA.Fable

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

theorem central_small (p n : ℕ) (hp : p.Prime) (hn : 2 * n < p ^ 2) :
    (Nat.centralBinom n).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  rw [kummer_Ico p n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)]
  have key : ∀ j, j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) ↔ (j = 1 ∧ p ≤ 2 * (n % p)) := by
    intro j
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, hle⟩
      by_cases hj : j = 1
      · subst hj
        rw [pow_one] at hle
        exact ⟨rfl, hle⟩
      · exfalso
        have h2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
        have h3 : n % p ^ j ≤ n := Nat.mod_le n _
        omega
    · rintro ⟨rfl, hle⟩
      have h3 : n % p ≤ n := Nat.mod_le n _
      have hlog : 1 ≤ Nat.log p (n + n) :=
        Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)
      refine ⟨⟨le_refl 1, by omega⟩, ?_⟩
      rw [pow_one]
      exact hle
  split_ifs with h
  · have e : (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j)) = {1} := by
      ext j
      rw [key, Finset.mem_singleton]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩
    rw [e, Finset.card_singleton]
  · have e : (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j)) = ∅ := by
      ext j
      rw [key]
      constructor
      · intro hh
        exact absurd hh.2 h
      · intro hh
        exact absurd hh (Finset.notMem_empty j)
    rw [e, Finset.card_empty]

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4.H1 := by
  exact ⟨fun p n hp _ hn => OMA.Fable.central_small p n hp hn,
    fun k n p i _ _ _ _ _ hnd => by
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      exact Nat.zero_le _⟩
