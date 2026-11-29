import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1
import Mathlib

namespace Erdos396erdos396R1H2R2H2R1H2R1H1

private lemma carry_of_high_digit {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hd : p ≤ 2 * ((n / p ^ (j - 1)) % p)) : p ^ j ≤ 2 * (n % p ^ j) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have hpow : p ^ j = p ^ (j - 1) * p := by
    conv_lhs => rw [hj_eq, pow_succ]
  have hmod : n % p ^ j = n % p ^ (j - 1) + ((n / p ^ (j - 1)) % p) * p ^ (j - 1) := by
    have hp1 : 0 < p ^ (j - 1) := pow_pos hp.pos _
    have h1 := Nat.div_add_mod n (p ^ (j - 1))
    have h2 := Nat.div_add_mod (n / p ^ (j - 1)) p
    have hrem_lt : n % p ^ (j - 1) + ((n / p ^ (j - 1)) % p) * p ^ (j - 1) < p ^ j := by
      have ha : n % p ^ (j - 1) < p ^ (j - 1) := Nat.mod_lt n hp1
      have hb : (n / p ^ (j - 1)) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
      have hmul : ((n / p ^ (j - 1)) % p + 1) * p ^ (j - 1) ≤ p * p ^ (j - 1) :=
        Nat.mul_le_mul_right _ hb
      rw [hpow]
      nlinarith
    have heq : n = p ^ j * ((n / p ^ (j - 1)) / p) +
        (n % p ^ (j - 1) + ((n / p ^ (j - 1)) % p) * p ^ (j - 1)) := by
      rw [hpow]
      have h1' : p ^ (j - 1) * (p * ((n / p ^ (j - 1)) / p) + (n / p ^ (j - 1)) % p) +
          n % p ^ (j - 1) = n := by rw [h2]; exact h1
      linarith
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod, hpow]
  have hmul : p * p ^ (j - 1) ≤ 2 * ((n / p ^ (j - 1)) % p) * p ^ (j - 1) :=
    Nat.mul_le_mul_right _ hd
  calc p ^ (j - 1) * p = p * p ^ (j - 1) := by ring
    _ ≤ 2 * ((n / p ^ (j - 1)) % p) * p ^ (j - 1) := hmul
    _ = 2 * (((n / p ^ (j - 1)) % p) * p ^ (j - 1)) := by ring
    _ ≤ 2 * (n % p ^ (j - 1) + ((n / p ^ (j - 1)) % p) * p ^ (j - 1)) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

end Erdos396erdos396R1H2R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p hp _
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hjI, hdig⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hjI, Erdos396erdos396R1H2R2H2R1H2R1H1.carry_of_high_digit hp (Finset.mem_Icc.mp hjI).1 hdig⟩
