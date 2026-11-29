import OMAStatements.S_arxiv_1901_07882
import Mathlib

/-!
Every term is odd, so an even-length sum cannot represent 3.
The same witness also fails in the distinct odd-length formulation of Conjecture
1.8 as printed: its equation for 3 forces 2n + 1 = 3 and hence q = 1, even if
the common difference is allowed to be negative. The even-input Conjecture 1.6
is a separate question.
-/

namespace OMA.PrimeProgression1901

theorem evenLength (n p q : ℕ) (hp : Odd p) (hq : Odd q) :
    (∑ i ∈ Finset.range (2 * n), (p + i * (q - p))) % 2 = 0 := by
  have hd : (q - p) % 2 = 0 := by obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hq; omega
  have ht (i : ℕ) : (p + i * (q - p)) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
    obtain ⟨u, hu⟩ := hp
    omega
  rw [Finset.sum_nat_mod]
  simp [ht]

theorem oddLengthAtThree (n p q : ℤ) (hn : 0 < n) (hq : 1 < q) :
    3 ≠ (2 * n + 1) * (n * q - (n - 1) * p) := by
  intro h
  have ht : 0 < n * q - (n - 1) * p := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * n + 1 by omega) hc
    omega
  have hl := le_mul_of_one_le_right (show 0 ≤ 2 * n + 1 by omega) ht
  have hn1 : n = 1 := by omega
  subst n
  simp at h
  omega

end OMA.PrimeProgression1901

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_07882.main) := by
  intro h
  obtain ⟨n, p, q, _, _, hp, _, hq, _, he⟩ := h 3 (by decide)
  have hm := OMA.PrimeProgression1901.evenLength n p q hp hq
  rw [← he] at hm
  contradiction
