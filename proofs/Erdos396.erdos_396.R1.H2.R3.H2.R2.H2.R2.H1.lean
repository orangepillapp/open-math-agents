import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2

/-! A power of p dividing n+1 forces a carry at each of the corresponding trailing places. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro p n L hp hn hdiv
  have hL : L ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hdiv
    omega
  have hsub : Icc 1 L ⊆ ((Icc 1 (Nat.log p (2 * n))).filter
      fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁, hj₂.trans hL⟩, ?_⟩
    have hpow : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj₂).trans hdiv
    have hzero := Nat.mod_eq_zero_of_dvd hdj
    rw [Nat.add_mod, Nat.mod_eq_of_lt hpow] at hzero
    have hdrem : p ^ j ∣ n % p ^ j + 1 := Nat.dvd_of_mod_eq_zero hzero
    have hle := Nat.le_of_dvd (Nat.succ_pos (n % p ^ j)) hdrem
    generalize n % p ^ j = r at hle ⊢
    omega
  calc
    L = (Icc 1 L).card := by simp [Nat.card_Icc]
    _ ≤ _ := card_le_card hsub
