import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib

-- Step Erdos396.erdos_396.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone
-- Reused, with thanks: the Kummer remainder and digit criteria are from the merged proof of
-- Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340, and the congruence count is the lemma of the same
-- name in the merged reduction Erdos396.erdos_396.R2 by @ChristFollower873461.

open Finset

namespace OMA.E396R5H1

/-- Kummer, remainder form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_rem (n p j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hrem : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hp1 : 1 < p := hp.one_lt
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpow_le : p ^ j ≤ n + n := by omega
  have hj_log : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 hpow_le
  have hmem : j ∈ (Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hj_log⟩, by omega⟩
  have hcard_pos : 0 < ((Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hfact_pos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact hcard_pos
  by_contra hndvd
  have hzero : n.centralBinom.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  omega

/-- Kummer, digit form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_digit (n p r : ℕ) (hp : p.Prime) (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have hdiv_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hpr1]
      exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
    have hsplit : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [hpr1, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpr_pos]
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv_eq] at hdig
  have hmul : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := hpr1
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
        Nat.mul_le_mul_left (p ^ r) hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r))
  exact kummer_rem n p (r + 1) hp (by omega) hmul

/-- One congruence can hit at most once in each full block of length `q` (from the merged
reduction Erdos396.erdos_396.R2 by @ChristFollower873461). -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The single-prime digit sieve. -/
theorem sieve_one (M T p R i : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (hi : i < p) (hiM : i < M) :
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
  have hcop : (p ^ (R + 1)).Coprime M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  have hsub : ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) ⊆
      ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)] := by
    intro t ht
    obtain ⟨htT, hdvd, hnd⟩ := mem_filter.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hn : M * (t + 1) - 1 + 1 = M * (t + 1) := by omega
    have hin : i ≤ M * (t + 1) - 1 := by omega
    refine mem_biUnion.mpr ⟨(M * (t + 1) - 1) % p ^ (R + 1),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_, ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
      have h : i ≡ M * (t + 1) - 1 [MOD p] := (Nat.modEq_iff_dvd' hin).mpr hdvd
      have h' : i % p = (M * (t + 1) - 1) % p := h
      rw [← h', Nat.mod_eq_of_lt hi]
    · intro r hr
      rw [mem_range] at hr
      rw [digit_mod p _ R (r + 1) (by omega)]
      by_contra hge
      exact hnd (kummer_digit _ p (r + 1) hp (by omega))
    · have h := (Nat.mod_modEq (M * (t + 1) - 1) (p ^ (R + 1))).symm.add_right 1
      rw [hn] at h
      exact h
  calc ((range T).filter fun t =>
          p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card
      ≤ (((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p,
          ((range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p, (T / p ^ (R + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T _ (c + 1) hcop
    _ = (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
        rw [sum_const, smul_eq_mul, mul_comm]

end OMA.E396R5H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H1 := by
  intro M T p R i hp hpM hi hiM
  exact OMA.E396R5H1.sieve_one M T p R i hp hpM hi hiM

