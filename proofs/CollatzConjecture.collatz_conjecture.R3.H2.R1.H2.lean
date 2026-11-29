import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H2
-- Credit: @Twalways

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H2 := by
  classical
  intro a b s hs ⟨d, k0, hd, hdy⟩
  refine ⟨2 * d, 2 ^ k0, by omega, ?_⟩
  intro X hX
  have hXpos : 0 < X := lt_of_lt_of_le (pow_pos (by omega) k0) hX
  set k := Nat.log 2 X
  have hk0 : k0 ≤ k := Nat.le_log_of_pow_le (by omega) hX
  have hpow_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (Nat.ne_of_gt hXpos)
  have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) X
  have hdy_k := hdy k hk0
  have hsub :
      (Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) ⊆
      (Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a) := by
    intro n hn
    obtain ⟨hnk, t, ht⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hnk) hpow_le), ?_⟩
    exact ⟨s + t, by rw [Function.iterate_add_apply, ht, hs]⟩
  have hcard :
      ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card ≤
      ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card :=
    Finset.card_le_card hsub
  have h2k : X ≤ 2 * 2 ^ k := by
    rw [pow_succ'] at hX_lt
    omega
  calc X ≤ 2 * 2 ^ k := h2k
    _ ≤ 2 * (d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card) :=
        Nat.mul_le_mul_left 2 hdy_k
    _ = 2 * d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card := by
        rw [mul_assoc]
    _ ≤ 2 * d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card :=
        Nat.mul_le_mul_left (2 * d) hcard
