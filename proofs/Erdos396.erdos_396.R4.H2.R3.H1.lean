import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3
import Mathlib

/-! Proof of `OMA.R_Erdos396_erdos_396_R4_H2_R3.H1`. -/

namespace OMA.E396_R4_H2_R3_H1

open Finset

private lemma factorial_mul_prod_Ioc {m n : ℕ} (hmn : m ≤ n) :
    m.factorial * (∏ t ∈ Finset.Ioc m n, t) = n.factorial := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hIoc : Finset.Ioc m (n + 1) = insert (n + 1) (Finset.Ioc m n) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Ioc m n := by simp
      rw [hIoc, Finset.prod_insert hnot, ← mul_assoc, mul_comm m.factorial (n + 1),
          mul_assoc, ih hmn', Nat.factorial_succ]

theorem check_H1 :
    ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ a : ℕ,
      (∀ j : ℕ, j < k + D → a + j + 1 ∣ (a + j + 1).centralBinom) →
      ∃ n : ℕ, a + k < n ∧ n ≤ a + k + D ∧
        (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
        (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
          (n - i).factorization p ≤ n.centralBinom.factorization p) := by
  intro k
  refine ⟨(k + 1).factorial ^ (k + 1), pow_pos (Nat.factorial_pos (k + 1)) (k + 1), fun a hrun => ?_⟩
  set D := (k + 1).factorial ^ (k + 1)
  have hD : 0 < D := pow_pos (Nat.factorial_pos (k + 1)) (k + 1)
  set b := a + k + 1
  set n := b + (D - (b + 1) % D) % D
  have hm := Nat.mod_lt (b + 1) hD
  have ht := Nat.mod_lt (D - (b + 1) % D) hD
  have hD_dvd : D ∣ n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have heq : n + 1 = (b + 1) + (D - (b + 1) % D) % D := by omega
    rw [heq, Nat.add_mod, Nat.mod_mod]
    by_cases h0 : (b + 1) % D = 0
    · simp [h0]
    · have hlt : D - (b + 1) % D < D := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (le_of_lt hm), Nat.mod_self]
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · intro p hp hpk
    have hp_dvd : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
    exact dvd_trans (pow_dvd_pow_of_dvd hp_dvd (k + 1)) hD_dvd
  · intro p hp hkp i hik
    by_cases hpdvd : p ∣ n - i
    · set m := n - i
      have hm_pos : 0 < m := by omega
      have hmn : m ≤ n := Nat.sub_le n i
      have hrun_m : m ∣ m.centralBinom := by
        have hj : m - a - 1 < k + D := by omega
        have hmj : a + (m - a - 1) + 1 = m := by omega
        simpa [hmj] using hrun (m - a - 1) hj
      have hm_le_cb : m.factorization p ≤ m.centralBinom.factorization p :=
        (Nat.factorization_le_iff_dvd hm_pos.ne' (Nat.centralBinom_pos m).ne').mpr hrun_m p
      set A := ∏ t ∈ Finset.Ioc m n, t
      set B := ∏ t ∈ Finset.Ioc (2 * m) (2 * n), t
      have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => by
        have := (Finset.mem_Ioc.mp ht).1; omega
      have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht => by
        have := (Finset.mem_Ioc.mp ht).1; omega
      have hfacA : m.factorial * A = n.factorial := factorial_mul_prod_Ioc hmn
      have hfacB : (2 * m).factorial * B = (2 * n).factorial := factorial_mul_prod_Ioc (by omega)
      have hcb_m : m.centralBinom * (m.factorial * m.factorial) = (2 * m).factorial := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        have h := Nat.add_choose_mul_factorial_mul_factorial m m
        rw [show m + m = 2 * m by omega] at h
        simpa [mul_assoc] using h
      have hcb_n : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        have h := Nat.add_choose_mul_factorial_mul_factorial n n
        rw [show n + n = 2 * n by omega] at h
        simpa [mul_assoc] using h
      have hrel : n.centralBinom * (A * A) = m.centralBinom * B := by
        have hmul_eq : (n.centralBinom * (A * A)) * (m.factorial * m.factorial) =
            (m.centralBinom * B) * (m.factorial * m.factorial) := by
          calc (n.centralBinom * (A * A)) * (m.factorial * m.factorial)
              = n.centralBinom * ((m.factorial * A) * (m.factorial * A)) := by ring
            _ = n.centralBinom * (n.factorial * n.factorial) := by rw [hfacA]
            _ = (2 * n).factorial := hcb_n
            _ = (2 * m).factorial * B := hfacB.symm
            _ = (m.centralBinom * (m.factorial * m.factorial)) * B := by rw [hcb_m]
            _ = (m.centralBinom * B) * (m.factorial * m.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right
          (mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) hmul_eq
      have hnot_dvd_A : ¬ p ∣ A := by
        intro hdvdA
        rw [hp.prime.dvd_finsetProd_iff] at hdvdA
        obtain ⟨t, ht, hpt⟩ := hdvdA
        have ht1 : m < t := (Finset.mem_Ioc.mp ht).1
        have ht2 : t ≤ n := (Finset.mem_Ioc.mp ht).2
        have hsub : p ∣ t - m := Nat.dvd_sub hpt hpdvd
        have hle : p ≤ t - m := Nat.le_of_dvd (by omega) hsub
        omega
      have hA_val : A.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnot_dvd_A
      have hcb_le : m.centralBinom.factorization p ≤ n.centralBinom.factorization p := by
        have h1 : (m.centralBinom * B).factorization p =
            m.centralBinom.factorization p + B.factorization p := by
          rw [Nat.factorization_mul (Nat.centralBinom_pos m).ne' hB_ne]; rfl
        have h2 : (n.centralBinom * (A * A)).factorization p =
            n.centralBinom.factorization p + A.factorization p + A.factorization p := by
          rw [Nat.factorization_mul (Nat.centralBinom_pos n).ne' (mul_ne_zero hA_ne hA_ne),
              Nat.factorization_mul hA_ne hA_ne]
          simp [add_assoc]
        have heq : (n.centralBinom * (A * A)).factorization p =
            (m.centralBinom * B).factorization p := by rw [hrel]
        omega
      exact le_trans hm_le_cb hcb_le
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _

end OMA.E396_R4_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3.H1 :=
  OMA.E396_R4_H2_R3_H1.check_H1
