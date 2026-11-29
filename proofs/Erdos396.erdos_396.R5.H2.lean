import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib

-- Step Erdos396.erdos_396.R5.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone

open Finset

namespace OMA.E396R5H2

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The digit box has at most `((p + 1) / 2) ^ R` elements: peel off the top digit. -/
theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

end OMA.E396R5H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H2 := by
  intro p R i hp
  exact OMA.E396R5H2.box_card p i hp.pos R

