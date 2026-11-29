import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hpos
  have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
      have hdm := Nat.div_add_mod n (p ^ j)
      linarith
    rw [h2n, Nat.mul_add_div hpos]
  rw [hdiv, Nat.add_sub_cancel_left]
  split_ifs with h
  · have hlt : (2 * (n % p ^ j)) / p ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
