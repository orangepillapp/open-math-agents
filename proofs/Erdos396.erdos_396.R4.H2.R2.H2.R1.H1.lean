import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R2.H2.R1
-- Credit: @futurum-dev

/-! Union bound over the primes p in (B, Y] and the shifts i <= k. For fixed p and i the admissible t < T are
pairwise congruent modulo p^2 (p > B does not divide M = B!^(k+1), and M (t + 1) > 1 + i so the subtraction is
genuine), so t -> t / p^2 is injective on them and there are at most T / p^2 + 1. -/

namespace OMA396Ub

lemma class_card (A : Finset ℕ) (T q : ℕ) (hq : 0 < q) (hA : ∀ t ∈ A, t < T)
    (hcong : ∀ t ∈ A, ∀ t' ∈ A, t' ≤ t → q ∣ t - t') : A.card ≤ T / q + 1 := by
  have aux : ∀ t ∈ A, ∀ t' ∈ A, t / q = t' / q → t' ≤ t → t = t' := by
    intro t ht t' ht' heq hle
    have hd := hcong t ht t' ht' hle
    have e1 := Nat.div_add_mod t q
    have e2 := Nat.div_add_mod t' q
    have m1 := Nat.mod_lt t hq
    rw [heq] at e1
    have h3 : t - t' < q := by omega
    have h4 := Nat.eq_zero_of_dvd_of_lt hd h3
    omega
  have hinj : Set.InjOn (fun t : ℕ => t / q) (A : Set ℕ) := by
    intro t ht t' ht' heq
    have heq' : t / q = t' / q := heq
    rcases Nat.le_total t' t with h | h
    · exact aux t (Finset.mem_coe.mp ht) t' (Finset.mem_coe.mp ht') heq' h
    · exact (aux t' (Finset.mem_coe.mp ht') t (Finset.mem_coe.mp ht) heq'.symm h).symm
  calc A.card = (A.image (fun t : ℕ => t / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hA t ht).le)))
    _ = T / q + 1 := Finset.card_range _

end OMA396Ub

open OMA396Ub in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H1 := by
  intro k B Y T hB M
  classical
  have hMdef : M = B.factorial ^ (k + 1) := rfl
  clear_value M
  have hMge : k + 2 ≤ M := by
    rw [hMdef]
    calc k + 2 ≤ B := hB
      _ ≤ B.factorial := Nat.self_le_factorial B
      _ ≤ B.factorial ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hsub : ((Finset.range T).filter fun t =>
      ∃ p ∈ (Finset.Ioc B Y).filter Nat.Prime, ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion (fun p => (Finset.range (k + 1)).biUnion (fun i =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    obtain ⟨htT, p, hp, i, hi, hd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨htT, hd⟩⟩⟩
  have hinner : ∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      ((Finset.range (k + 1)).biUnion (fun i =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card
        ≤ (k + 1) * (T / p ^ 2 + 1) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hpB : B < p := (Finset.mem_Ioc.mp hpI).1
    have hnd : ¬ p ∣ B.factorial := fun h => by
      have := (Nat.Prime.dvd_factorial hpp).mp h
      omega
    have hndM : ¬ p ∣ M := by
      intro h
      rw [hMdef] at h
      exact hnd (hpp.dvd_of_dvd_pow h)
    have hcop : Nat.Coprime (p ^ 2) M :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hndM)
    calc ((Finset.range (k + 1)).biUnion (fun i =>
          (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range (k + 1), (T / p ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
          apply class_card _ T (p ^ 2) (pow_pos hpp.pos 2)
          · intro t ht
            exact Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          · intro t ht t' ht' hle
            have d1 : p ^ 2 ∣ (M * (t + 1) - 1) - i := (Finset.mem_filter.mp ht).2
            have d2 : p ^ 2 ∣ (M * (t' + 1) - 1) - i := (Finset.mem_filter.mp ht').2
            have hsubt := Nat.dvd_sub d1 d2
            have he : ((M * (t + 1) - 1) - i) - ((M * (t' + 1) - 1) - i) = M * (t - t') := by
              have e1 : M * (t + 1) = M * (t' + 1) + M * (t - t') := by
                rw [← Nat.mul_add]
                congr 1
                omega
              have e2 : M ≤ M * (t' + 1) := Nat.le_mul_of_pos_right M (by omega)
              omega
            rw [he] at hsubt
            exact hcop.dvd_of_dvd_mul_left hsubt
      _ = (k + 1) * (T / p ^ 2 + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc _ ≤ (((Finset.Ioc B Y).filter Nat.Prime).biUnion (fun p => (Finset.range (k + 1)).biUnion (fun i =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, ((Finset.range (k + 1)).biUnion (fun i =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (k + 1) * (T / p ^ 2 + 1) :=
        Finset.sum_le_sum hinner
    _ = (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) := by
        rw [Finset.mul_sum]
