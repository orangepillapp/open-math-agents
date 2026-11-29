import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R5
-- Credit: @futurum-dev

/-! Kummer: the p-adic valuation of C(2n, n) is the number of carry positions j in [1, log_p(2n)],
and position j carries exactly when p^j <= 2 (n mod p^j). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H1 := by
  intro p n hp hn
  have key := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * n = n + n from two_mul n, key]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, by omega⟩
