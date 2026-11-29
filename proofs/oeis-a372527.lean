import OMAStatements.S_oeis_a372527
import Mathlib.Tactic

namespace OMA.P_oeis_a372527

open OMA.S_oeis_a372527

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) * f) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with h1
  · rw [Finset.sum_eq_single (1, n - 1)]
    · rw [PowerSeries.coeff_X, if_pos rfl, one_mul]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have ha1 : p.1 ≠ 1 := fun h => hne (Prod.ext h (by omega))
      rw [PowerSeries.coeff_X, if_neg ha1, zero_mul]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_antidiagonal]; omega
  · apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have ha1 : p.1 ≠ 1 := by omega
    rw [PowerSeries.coeff_X, if_neg ha1, zero_mul]

private lemma compPS_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : PowerSeries R) :
    PowerSeries.map φ (compPS f g) = compPS (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  ext n
  simp only [compPS, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [← map_pow, PowerSeries.coeff_map]

private lemma coeff_pow_eq_zero_of_lt2 {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (hg1 : PowerSeries.coeff 1 g = 0) :
    ∀ k n : ℕ, n < 2 * k → PowerSeries.coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases hb0 : b = 0
    · subst hb0; rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · by_cases hb1 : b = 1
      · subst hb1; rw [hg1, mul_zero]
      · rw [ih a (by omega), zero_mul]

private lemma coeff_compPS_X2 {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (compPS f (PowerSeries.X ^ 2)) =
      if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  simp only [compPS, PowerSeries.coeff_mk]
  have hpow : ∀ k : ℕ, ((PowerSeries.X : PowerSeries R) ^ 2) ^ k = PowerSeries.X ^ (2 * k) := by
    intro k; rw [← pow_mul]
  simp_rw [hpow, PowerSeries.coeff_X_pow]
  split_ifs with hev
  · rw [Finset.sum_eq_single (n / 2)]
    · rw [if_pos (by omega), mul_one]
    · intro k _ hne; rw [if_neg (by omega), mul_zero]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega), mul_zero]

private lemma four_eq_zero_ps : (4 : PowerSeries (ZMod 4)) = 0 := by
  ext n
  rw [show (4 : PowerSeries (ZMod 4)) = PowerSeries.C (4 : ZMod 4) from rfl,
    map_zero, PowerSeries.coeff_C]
  split_ifs <;> decide

open Classical in
private noncomputable def Cseries : PowerSeries (ZMod 4) :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 ^ k + 1 then 1 else 0

open Classical in
private noncomputable def Bseries : PowerSeries (ZMod 4) :=
  PowerSeries.X + 2 * Cseries

open Classical in
private lemma Bseries_props :
    PowerSeries.constantCoeff Bseries = 0 ∧
    PowerSeries.coeff 1 Bseries = 1 ∧
    compPS Bseries (Bseries ^ 2) * (1 - 2 * Bseries) = PowerSeries.X * Bseries := by
  have hC0 : PowerSeries.constantCoeff Cseries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [Cseries, PowerSeries.coeff_mk]
    rw [if_neg]
    rintro ⟨k, hk⟩
    exact Nat.succ_ne_zero (2 ^ k) hk.symm
  have hC1 : PowerSeries.coeff 1 Cseries = 0 := by
    simp only [Cseries, PowerSeries.coeff_mk]
    rw [if_neg]
    rintro ⟨k, hk⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hB0 : PowerSeries.constantCoeff Bseries = 0 := by
    simp [Bseries, hC0]
  have hB1 : PowerSeries.coeff 1 Bseries = 1 := by
    simp only [Bseries, map_add, PowerSeries.coeff_X, ite_true,
      show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
      PowerSeries.coeff_C_mul, hC1, mul_zero, add_zero]
  refine ⟨hB0, hB1, ?_⟩
  have hB2 : Bseries ^ 2 = PowerSeries.X ^ 2 := by
    calc Bseries ^ 2
        = (PowerSeries.X + 2 * Cseries) ^ 2 := rfl
      _ = PowerSeries.X ^ 2 + 4 * (PowerSeries.X * Cseries + Cseries ^ 2) := by ring
      _ = PowerSeries.X ^ 2 + 0 * (PowerSeries.X * Cseries + Cseries ^ 2) := by
            rw [four_eq_zero_ps]
      _ = PowerSeries.X ^ 2 := by ring
  have h1m2B : 1 - 2 * Bseries = 1 - 2 * PowerSeries.X := by
    calc 1 - 2 * Bseries
        = 1 - 2 * (PowerSeries.X + 2 * Cseries) := rfl
      _ = 1 - 2 * PowerSeries.X - 4 * Cseries := by ring
      _ = 1 - 2 * PowerSeries.X - 0 * Cseries := by rw [four_eq_zero_ps]
      _ = 1 - 2 * PowerSeries.X := by ring
  rw [hB2, h1m2B]
  have hcompB : compPS Bseries (PowerSeries.X ^ 2) =
      PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2) := by
    ext n
    rw [coeff_compPS_X2, map_add, PowerSeries.coeff_X_pow,
      show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
      PowerSeries.coeff_C_mul, coeff_compPS_X2]
    split_ifs with hev h2
    · subst h2; simp [hB1, hC1]
    · simp only [Bseries, map_add, PowerSeries.coeff_X,
        show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
        PowerSeries.coeff_C_mul, show n / 2 ≠ 1 by omega, ite_false, zero_add]
    · omega
    · simp
  rw [hcompB]
  have hlhs : (PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2)) *
      (1 - 2 * PowerSeries.X) =
      PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2) - 2 * PowerSeries.X ^ 3 := by
    calc (PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2)) *
            (1 - 2 * PowerSeries.X)
        = PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2) - 2 * PowerSeries.X ^ 3 -
            4 * (PowerSeries.X * compPS Cseries (PowerSeries.X ^ 2)) := by ring
      _ = PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2) - 2 * PowerSeries.X ^ 3 -
            0 * (PowerSeries.X * compPS Cseries (PowerSeries.X ^ 2)) := by rw [four_eq_zero_ps]
      _ = PowerSeries.X ^ 2 + 2 * compPS Cseries (PowerSeries.X ^ 2) - 2 * PowerSeries.X ^ 3 := by
            ring
  have hrhs : PowerSeries.X * Bseries = PowerSeries.X ^ 2 + 2 * (PowerSeries.X * Cseries) := by
    simp only [Bseries]; ring
  rw [hlhs, hrhs]
  ext n
  rw [map_sub, map_add, map_add,
    show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_compPS_X2, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, coeff_X_mul_eq]
  simp only [Cseries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 =>
    simp only [show (2 : ℕ) % 2 = 0 by omega, show (2 : ℕ) / 2 = 1 by omega,
      show (2 : ℕ) ≠ 3 by omega, show 1 ≤ (2 : ℕ) by omega, show (2 : ℕ) - 1 = 1 by omega,
      ↓reduceIte, mul_zero, sub_zero]
  | 3 =>
    simp only [show (3 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte, show 1 ≤ (3 : ℕ) by omega,
      show (3 : ℕ) - 1 = 2 by omega]
    have h2 : ∃ k : ℕ, (2 : ℕ) = 2 ^ k + 1 := ⟨0, rfl⟩
    rw [if_pos h2]
    decide
  | m + 4 =>
    simp only [show m + 4 ≠ 2 by omega, show m + 4 ≠ 3 by omega, ↓reduceIte, mul_zero, sub_zero,
      zero_add, show 1 ≤ m + 4 by omega, show m + 4 - 1 = m + 3 by omega]
    congr 1
    by_cases hev : (m + 4) % 2 = 0
    · rw [if_pos hev]
      have hiff : (∃ k : ℕ, (m + 4) / 2 = 2 ^ k + 1) ↔ (∃ k : ℕ, m + 3 = 2 ^ k + 1) := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [pow_succ']; omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ r =>
            refine ⟨r, ?_⟩
            rw [pow_succ'] at hk; omega
      by_cases h : ∃ k : ℕ, m + 3 = 2 ^ k + 1
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · rw [if_neg hev]
      have hnot : ¬ ∃ k : ℕ, m + 3 = 2 ^ k + 1 := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ r => rw [pow_succ'] at hk; omega
      rw [if_neg hnot]

private lemma unique_solution_zmod4 {A B : PowerSeries (ZMod 4)}
    (hA0 : PowerSeries.constantCoeff A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hAeq : compPS A (A ^ 2) * (1 - 2 * A) = PowerSeries.X * A)
    (hB0 : PowerSeries.constantCoeff B = 0) (hB1 : PowerSeries.coeff 1 B = 1)
    (hBeq : compPS B (B ^ 2) * (1 - 2 * B) = PowerSeries.X * B) :
    A = B := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0]
    | 1 => rw [hA1, hB1]
    | m + 2 =>
      -- Compare coeff (m + 3) of LHS and RHS
      have hsq0 : ∀ f : PowerSeries (ZMod 4),
          PowerSeries.constantCoeff f = 0 →
          PowerSeries.constantCoeff (f ^ 2) = 0 ∧ PowerSeries.coeff 1 (f ^ 2) = 0 := by
        intro f hf0
        refine ⟨by simp [hf0], ?_⟩
        rw [sq, PowerSeries.coeff_mul]
        have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
        rw [h1, Finset.sum_pair (by decide), PowerSeries.coeff_zero_eq_constantCoeff, hf0,
          zero_mul, mul_zero, add_zero]
      have hA2_01 := hsq0 A hA0
      have hB2_01 := hsq0 B hB0
      have hA2_agree : ∀ j ≤ m + 2, PowerSeries.coeff j (A ^ 2) = PowerSeries.coeff j (B ^ 2) := by
        intro j hj
        rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp0 : p.1 = 0 ∨ p.2 = 0
        · rcases hp0 with h | h
          · rw [h, PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
          · rw [h, PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, mul_zero, mul_zero]
        · rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hpow_agree : ∀ k j, 2 ≤ k → j ≤ m + 3 →
          PowerSeries.coeff j ((A ^ 2) ^ k) = PowerSeries.coeff j ((B ^ 2) ^ k) := by
        intro k
        induction k with
        | zero => intro _ hk; omega
        | succ r ihr =>
          intro j hk hj
          by_cases hr : r = 1
          · subst hr
            rw [show (A ^ 2) ^ (1 + 1) = A ^ 2 * A ^ 2 by ring,
                show (B ^ 2) ^ (1 + 1) = B ^ 2 * B ^ 2 by ring,
                PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            by_cases hp1 : p.1 < 2 ∨ p.2 < 2
            · rcases hp1 with h | h
              · have h0 : PowerSeries.coeff p.1 (A ^ 2) = 0 ∧ PowerSeries.coeff p.1 (B ^ 2) = 0 := by
                  interval_cases p.1
                  · exact ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hA2_01.1,
                           by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hB2_01.1⟩
                  · exact ⟨hA2_01.2, hB2_01.2⟩
                rw [h0.1, h0.2, zero_mul, zero_mul]
              · have h0 : PowerSeries.coeff p.2 (A ^ 2) = 0 ∧ PowerSeries.coeff p.2 (B ^ 2) = 0 := by
                  interval_cases p.2
                  · exact ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hA2_01.1,
                           by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hB2_01.1⟩
                  · exact ⟨hA2_01.2, hB2_01.2⟩
                rw [h0.1, h0.2, mul_zero, mul_zero]
            · rw [hA2_agree p.1 (by omega), hA2_agree p.2 (by omega)]
          · rw [show (A ^ 2) ^ (r + 1) = (A ^ 2) ^ r * A ^ 2 by rw [pow_succ],
                show (B ^ 2) ^ (r + 1) = (B ^ 2) ^ r * B ^ 2 by rw [pow_succ],
                PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            by_cases hp2 : p.2 < 2
            · have h0 : PowerSeries.coeff p.2 (A ^ 2) = 0 ∧ PowerSeries.coeff p.2 (B ^ 2) = 0 := by
                interval_cases p.2
                · exact ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hA2_01.1,
                         by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hB2_01.1⟩
                · exact ⟨hA2_01.2, hB2_01.2⟩
              rw [h0.1, h0.2, mul_zero, mul_zero]
            · by_cases hp1 : p.1 < 2 * r
              · rw [coeff_pow_eq_zero_of_lt2 hA2_01.1 hA2_01.2 r p.1 hp1,
                    coeff_pow_eq_zero_of_lt2 hB2_01.1 hB2_01.2 r p.1 hp1, zero_mul, zero_mul]
              · rw [ihr p.1 (by omega) (by omega), hA2_agree p.2 (by omega)]
      have hcomp_agree_lt : ∀ j ≤ m + 2,
          PowerSeries.coeff j (compPS A (A ^ 2)) = PowerSeries.coeff j (compPS B (B ^ 2)) := by
        intro j hj
        simp only [compPS, PowerSeries.coeff_mk]
        refine Finset.sum_congr rfl fun k _ => ?_
        match k with
        | 0 => rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
        | 1 => rw [hA1, hB1, pow_one, pow_one, hA2_agree j hj]
        | r + 2 =>
          by_cases hlt : r + 2 < m + 2
          · rw [ih (r + 2) hlt, hpow_agree (r + 2) j (by omega) (by omega)]
          · rw [coeff_pow_eq_zero_of_lt2 hA2_01.1 hA2_01.2 (r + 2) j (by omega),
                coeff_pow_eq_zero_of_lt2 hB2_01.1 hB2_01.2 (r + 2) j (by omega), mul_zero, mul_zero]
      have hcomp_split : ∀ f : PowerSeries (ZMod 4),
          PowerSeries.constantCoeff f = 0 → PowerSeries.coeff 1 f = 1 →
          PowerSeries.coeff (m + 3) (compPS f (f ^ 2)) =
            PowerSeries.coeff (m + 3) (f ^ 2) +
              ∑ k ∈ (Finset.range (m + 4)).filter (fun k => 2 ≤ k),
                PowerSeries.coeff k f * PowerSeries.coeff (m + 3) ((f ^ 2) ^ k) := by
        intro f hf0 hf1
        simp only [compPS, PowerSeries.coeff_mk]
        have hsplit : Finset.range (m + 4) = ({0, 1} : Finset ℕ) ∪
            (Finset.range (m + 4)).filter (fun k => 2 ≤ k) := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_range]; omega
        have hd : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (m + 4)).filter (fun k => 2 ≤ k)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2; omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union hd, Finset.sum_pair (by decide),
          PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul, zero_add, hf1, pow_one, one_mul]
      have hsq_split : ∀ f : PowerSeries (ZMod 4),
          PowerSeries.constantCoeff f = 0 → PowerSeries.coeff 1 f = 1 →
          PowerSeries.coeff (m + 3) (f ^ 2) =
            2 * PowerSeries.coeff (m + 2) f +
              ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
                PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
        intro f hf0 hf1
        rw [sq, PowerSeries.coeff_mul]
        let S := Finset.antidiagonal (m + 3)
        let S0 := S.filter (fun p => p.1 = 0 ∨ p.2 = 0)
        let S1 := S.filter (fun p => (p.1 = 1 ∧ p.2 = m + 2) ∨ (p.1 = m + 2 ∧ p.2 = 1))
        let S2 := S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)
        have hd01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro p h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
        have hd012 : Disjoint (S0 ∪ S1) S2 := by
          rw [Finset.disjoint_left]; intro p h01 h2
          simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter] at h01 h2
          rcases h01 with h | h <;> omega
        have hun : S = (S0 ∪ S1) ∪ S2 := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, S, S0, S1, S2, Finset.mem_filter, Finset.mem_antidiagonal]
          omega
        have hS0 : ∑ p ∈ S0, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
          apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hp
          simp only [S0, Finset.mem_filter] at hp
          rcases hp.2 with rfl | rfl
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
        have hS1 : ∑ p ∈ S1, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
            2 * PowerSeries.coeff (m + 2) f := by
          have hS1eq : S1 = {(1, m + 2), (m + 2, 1)} := by
            ext ⟨a, b⟩
            simp only [S1, S, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]; omega
          rw [hS1eq, Finset.sum_pair (by intro h; simp only [Prod.mk.injEq] at h; omega),
            hf1, one_mul, mul_one]; ring
        change ∑ p ∈ S, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
        rw [hun, Finset.sum_union hd012, Finset.sum_union hd01, hS0, zero_add, hS1]
      have hmul_split : ∀ f : PowerSeries (ZMod 4),
          PowerSeries.constantCoeff f = 0 →
          PowerSeries.coeff (m + 3) (compPS f (f ^ 2) * (1 - 2 * f)) =
            PowerSeries.coeff (m + 3) (compPS f (f ^ 2)) +
              ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => p.2 ≠ 0),
                PowerSeries.coeff p.1 (compPS f (f ^ 2)) * PowerSeries.coeff p.2 (1 - 2 * f) := by
        intro f hf0
        rw [PowerSeries.coeff_mul]
        have hsplit : Finset.antidiagonal (m + 3) = {(m + 3, 0)} ∪
            (Finset.antidiagonal (m + 3)).filter (fun p => p.2 ≠ 0) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq, Finset.mem_filter,
            Finset.mem_antidiagonal]; omega
        have hd : Disjoint ({(m + 3, 0)} : Finset (ℕ × ℕ))
            ((Finset.antidiagonal (m + 3)).filter (fun p => p.2 ≠ 0)) := by
          rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_singleton, Prod.mk.injEq, Finset.mem_filter] at h1 h2; omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union hd, Finset.sum_singleton,
          PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul, hf0, mul_zero,
          sub_zero, mul_one]
      have hA_m3 := congrArg (PowerSeries.coeff (m + 3)) hAeq
      have hB_m3 := congrArg (PowerSeries.coeff (m + 3)) hBeq
      rw [coeff_X_mul_eq, if_pos (by omega), show m + 3 - 1 = m + 2 by omega] at hA_m3 hB_m3
      rw [hmul_split A hA0, hcomp_split A hA0 hA1, hsq_split A hA0 hA1] at hA_m3
      rw [hmul_split B hB0, hcomp_split B hB0 hB1, hsq_split B hB0 hB1] at hB_m3
      have htail1 : ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
            PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
          ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
            PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 B := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      have htail2 : ∑ k ∈ (Finset.range (m + 4)).filter (fun k => 2 ≤ k),
            PowerSeries.coeff k A * PowerSeries.coeff (m + 3) ((A ^ 2) ^ k) =
          ∑ k ∈ (Finset.range (m + 4)).filter (fun k => 2 ≤ k),
            PowerSeries.coeff k B * PowerSeries.coeff (m + 3) ((B ^ 2) ^ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        by_cases hlt : k < m + 2
        · rw [ih k hlt, hpow_agree k (m + 3) hk.2 (le_refl _)]
        · rw [coeff_pow_eq_zero_of_lt2 hA2_01.1 hA2_01.2 k (m + 3) (by omega),
              coeff_pow_eq_zero_of_lt2 hB2_01.1 hB2_01.2 k (m + 3) (by omega), mul_zero, mul_zero]
      have htail3 : ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => p.2 ≠ 0),
            PowerSeries.coeff p.1 (compPS A (A ^ 2)) * PowerSeries.coeff p.2 (1 - 2 * A) =
          ∑ p ∈ (Finset.antidiagonal (m + 3)).filter (fun p => p.2 ≠ 0),
            PowerSeries.coeff p.1 (compPS B (B ^ 2)) * PowerSeries.coeff p.2 (1 - 2 * B) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 < 2
        · have hcomp0 : PowerSeries.coeff p.1 (compPS A (A ^ 2)) = 0 ∧
              PowerSeries.coeff p.1 (compPS B (B ^ 2)) = 0 := by
            have hcf : ∀ f : PowerSeries (ZMod 4),
                PowerSeries.constantCoeff f = 0 → PowerSeries.constantCoeff (f ^ 2) = 0 →
                PowerSeries.coeff 1 (f ^ 2) = 0 → PowerSeries.coeff p.1 (compPS f (f ^ 2)) = 0 := by
              intro f hf0 h20 h21
              simp only [compPS, PowerSeries.coeff_mk]
              apply Finset.sum_eq_zero; intro k _
              cases k with
              | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
              | succ r => rw [coeff_pow_eq_zero_of_lt2 h20 h21 (r + 1) p.1 (by omega), mul_zero]
            exact ⟨hcf A hA0 hA2_01.1 hA2_01.2, hcf B hB0 hB2_01.1 hB2_01.2⟩
          rw [hcomp0.1, hcomp0.2, zero_mul, zero_mul]
        · rw [hcomp_agree_lt p.1 (by omega)]
          congr 1
          rw [map_sub, map_sub,
            show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih p.2 (by omega)]
      rw [htail1, htail2, htail3] at hA_m3
      linear_combination hA_m3 - hB_m3

open Classical in
private theorem prove_main :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 0 →
      PowerSeries.coeff 1 A = 1 →
      compPS A (A ^ 2) * (1 - 2 * A) = PowerSeries.X * A →
      ∀ n : ℕ, 2 ≤ n →
        ((PowerSeries.coeff n A : ℤ) : ZMod 4) =
          if ∃ k : ℕ, n = 2 ^ k + 1 then 2 else 0 := by
  intro A hA0 hA1 hAeq n hn
  set Am : PowerSeries (ZMod 4) := PowerSeries.map (Int.castRingHom (ZMod 4)) A
  have hAm0 : PowerSeries.constantCoeff Am = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_zero]
  have hAm1 : PowerSeries.coeff 1 Am = 1 := by
    rw [PowerSeries.coeff_map, hA1, map_one]
  have hAmeq : compPS Am (Am ^ 2) * (1 - 2 * Am) = PowerSeries.X * Am := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) hAeq
    rw [map_mul, compPS_map, map_pow, map_sub, map_one, map_mul, map_ofNat,
      map_mul, PowerSeries.map_X] at hm
    exact hm
  obtain ⟨hB0, hB1, hBeq⟩ := Bseries_props
  have hEq : Am = Bseries := unique_solution_zmod4 hAm0 hAm1 hAmeq hB0 hB1 hBeq
  have hc := congrArg (PowerSeries.coeff n) hEq
  rw [PowerSeries.coeff_map] at hc
  rw [show ((PowerSeries.coeff n A : ℤ) : ZMod 4) =
      (Int.castRingHom (ZMod 4)) (PowerSeries.coeff n A) from rfl, hc]
  simp only [Bseries, map_add, PowerSeries.coeff_X, show n ≠ 1 by omega, ↓reduceIte, zero_add,
    show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
    PowerSeries.coeff_C_mul, Cseries, PowerSeries.coeff_mk]
  split_ifs <;> decide

end OMA.P_oeis_a372527

theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main :=
  OMA.P_oeis_a372527.prove_main
