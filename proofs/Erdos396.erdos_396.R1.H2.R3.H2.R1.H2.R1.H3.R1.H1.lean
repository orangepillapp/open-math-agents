import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib

namespace E396P55198H1

open Finset

theorem h1_sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro p v m i hp hv hi hm
  dsimp only
  have hp1 : 1 < p := hp.one_lt
  have hp0 : 0 < p := hp.pos
  have hpv : 0 < p ^ v := pow_pos hp0 v
  have hipv : i < p ^ v := lt_of_lt_of_le hi (by simpa using Nat.pow_le_pow_right hp0 hv)
  let n := p ^ v * m + i
  have hn_pos : 0 < n := by
    have hpm : 0 < p ^ v * m := Nat.mul_pos hpv hm
    omega
  have hn_div : n / p ^ v = m := by
    have heq : n = i + p ^ v * m := by dsimp [n]; ring
    rw [heq, Nat.add_mul_div_left i m hpv, Nat.div_eq_of_lt hipv, zero_add]
  let L := Nat.log p m
  have hlog : Nat.log p n = v + L := by
    have hm_lo : p ^ L ≤ m := Nat.pow_log_le_self p hm.ne'
    have hm_hi : m < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp1 m
    have hn_lo : p ^ (v + L) ≤ n := by
      rw [pow_add]
      exact le_trans (Nat.mul_le_mul_left (p ^ v) hm_lo) (Nat.le_add_right _ i)
    have hn_hi : n < p ^ (v + L + 1) := by
      have hm1 : m + 1 ≤ p ^ (L + 1) := hm_hi
      calc
        n = p ^ v * m + i := rfl
        _ < p ^ v * m + p ^ v := Nat.add_lt_add_left hipv _
        _ = p ^ v * (m + 1) := by ring
        _ ≤ p ^ v * p ^ (L + 1) := Nat.mul_le_mul_left (p ^ v) hm1
        _ = p ^ (v + (L + 1)) := (pow_add p v (L + 1)).symm
        _ = p ^ (v + L + 1) := by ring_nf
    have hle1 : v + L ≤ Nat.log p n := Nat.le_log_of_pow_le hp1 hn_lo
    have hlt2 : Nat.log p n < v + L + 1 := Nat.log_lt_of_lt_pow hn_pos.ne' hn_hi
    omega
  change ((Ico 1 (L + 2)).filter fun j => p ≤ 2 * (m / p ^ (j - 1) % p)).card +
      (if p ≤ 2 * i then 1 else 0) =
    ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p ^ (j - 1) % p)).card
  rw [hlog]
  let P : ℕ → Prop := fun j => p ≤ 2 * (n / p ^ (j - 1) % p)
  let Q : ℕ → Prop := fun j => p ≤ 2 * (m / p ^ (j - 1) % p)
  have hsplit : Ico 1 (v + L + 2) = Ico 1 (v + 1) ∪ Ico (v + 1) (v + L + 2) := by
    ext j
    simp only [mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (Ico 1 (v + 1)) (Ico (v + 1) (v + L + 2)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_Ico] at hj1 hj2
    omega
  have hcard_split :
      ((Ico 1 (v + L + 2)).filter P).card =
        ((Ico 1 (v + 1)).filter P).card + ((Ico (v + 1) (v + L + 2)).filter P).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hlow_set : (Ico 1 (v + 1)).filter P = if p ≤ 2 * i then {1} else ∅ := by
    ext j
    simp only [mem_filter, mem_Ico]
    by_cases hj1 : j = 1
    · subst hj1
      have hmod1 : n / 1 % p = i := by
        have hv1 : v = (v - 1) + 1 := by omega
        have hn_mod : n = i + p * (p ^ (v - 1) * m) := by
          dsimp [n]
          conv_lhs => rw [hv1, pow_add, pow_one]
          ring
        rw [Nat.div_one, hn_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have hP1 : P 1 ↔ p ≤ 2 * i := by dsimp [P]; rw [hmod1]
      by_cases hpi : p ≤ 2 * i <;> simp [hP1, hpi, hv]
    · have hnotP (hjlo : 1 ≤ j) (hjhi : j ≤ v) : ¬ P j := by
        intro hPj
        let k := j - 1
        have hk1 : 1 ≤ k := by omega
        have hkv : k < v := by omega
        have hipk : i < p ^ k := lt_of_lt_of_le hi (by simpa using Nat.pow_le_pow_right hp0 hk1)
        have hvk : v = k + (v - k) := by omega
        have hn_k : n = i + p ^ k * (p ^ (v - k) * m) := by
          dsimp [n]
          conv_lhs => rw [hvk, pow_add]
          ring
        have hdivk : n / p ^ k = p ^ (v - k) * m := by
          rw [hn_k, Nat.add_mul_div_left i _ (pow_pos hp0 k), Nat.div_eq_of_lt hipk, zero_add]
        have hvk1 : v - k = (v - k - 1) + 1 := by omega
        have hmodk : n / p ^ k % p = 0 := by
          rw [hdivk, hvk1, pow_add, pow_one]
          have hr : p ^ (v - k - 1) * p * m = p * (p ^ (v - k - 1) * m) := by ring
          rw [hr, Nat.mul_mod_right]
        dsimp [P] at hPj
        change p ≤ 2 * (n / p ^ k % p) at hPj
        rw [hmodk] at hPj
        omega
      by_cases hpi : p ≤ 2 * i <;> simp [hpi, hj1] <;> exact hnotP
  have hlow_card : ((Ico 1 (v + 1)).filter P).card = if p ≤ 2 * i then 1 else 0 := by
    rw [hlow_set]
    split_ifs <;> simp
  let sh : ℕ ↪ ℕ := ⟨fun k => v + k, fun _ _ h => Nat.add_left_cancel h⟩
  have hhigh_set : (Ico (v + 1) (v + L + 2)).filter P = ((Ico 1 (L + 2)).filter Q).map sh := by
    ext j
    simp only [mem_filter, mem_Ico, mem_map, sh]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hPj⟩
      refine ⟨j - v, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · dsimp [P, Q] at hPj ⊢
        have hexp : j - 1 = v + (j - v - 1) := by omega
        rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hn_div] at hPj
        exact hPj
      · change v + (j - v) = j
        omega
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hQk⟩, hkj⟩
      change v + k = j at hkj
      subst hkj
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp [P, Q] at hQk ⊢
      have hexp : v + k - 1 = v + (k - 1) := by omega
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hn_div]
      exact hQk
  have hhigh_card : ((Ico (v + 1) (v + L + 2)).filter P).card = ((Ico 1 (L + 2)).filter Q).card := by
    rw [hhigh_set, Finset.card_map]
  change ((Ico 1 (L + 2)).filter Q).card + (if p ≤ 2 * i then 1 else 0) =
    ((Ico 1 (v + L + 2)).filter P).card
  rw [hcard_split, hlow_card, hhigh_card, Nat.add_comm]

end E396P55198H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 :=
  E396P55198H1.h1_sol
