import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12
import Mathlib
namespace OMA.S17a
open Erdos142
theorem free_explicit {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : S.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, h⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have : x * d = y * d := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hset : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} =
      ((Finset.range k).image (fun n : ℕ => a + n * d) : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Nat.cast_lt, exists_prop, smul_eq_mul]
  have h1 := hS {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} (by
    rintro x ⟨n, hn, rfl⟩
    exact h n (by exact_mod_cast hn)) ⟨a, d, by
      show Set.encard _ = _
      rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
        Finset.card_range], rfl⟩
  have : k ≤ 1 := by exact_mod_cast h1
  omega
theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS
theorem ext_set (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hne : {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n}.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht h
    have ht' : t = ∅ := by simpa using ht
    subst ht'
    have := h.card
    simp at this
    rw [← this]
    simp
  obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne (bdd k N)
  exact ⟨S, hS, hf, hc⟩
theorem le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩
end OMA.S17a
open OMA.S17a Erdos142 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H1 := by
  intro k hk
  choose S hS1 hS2 hS3 using fun j : ℕ => ext_set k (4 ^ j)
  have hpos : ∀ j : ℕ, 0 < 4 ^ j := fun j => by positivity
  have hrange : ∀ j x, (∃ s ∈ S j, x = 4 * 4 ^ j + s) → 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    rintro j x ⟨s, hs, rfl⟩
    have := Finset.mem_Icc.mp (hS1 j hs)
    omega
  have hmono : ∀ i j : ℕ, i < j → 4 * 4 ^ i ≤ 4 ^ j := by
    intro i j hij
    calc 4 * 4 ^ i = 4 ^ (i + 1) := by ring
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hij
  have hdisj : ∀ i j x, (∃ s ∈ S i, x = 4 * 4 ^ i + s) → (∃ s ∈ S j, x = 4 * 4 ^ j + s) → i = j := by
    intro i j x hi hj
    have h1 := hrange i x hi
    have h2 := hrange j x hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := hmono i j h; omega
    · exact h
    · have := hmono j i h; omega
  have htriple : ∀ j p d : ℕ, 0 < d → (∃ i, ∃ s ∈ S i, p = 4 * 4 ^ i + s) →
      (∃ i, ∃ s ∈ S i, p + d = 4 * 4 ^ i + s) → (∃ s ∈ S j, p + 2 * d = 4 * 4 ^ j + s) →
      (∃ s ∈ S j, p = 4 * 4 ^ j + s) ∧ (∃ s ∈ S j, p + d = 4 * 4 ^ j + s) := by
    rintro j p d hd ⟨i0, h0⟩ ⟨i1, h1⟩ h2
    have r0 := hrange i0 p h0
    have r1 := hrange i1 (p + d) h1
    have r2 := hrange j (p + 2 * d) h2
    have e1 : i1 = j := by
      rcases Nat.lt_trichotomy i1 j with h | h | h
      · have := hmono i1 j h; omega
      · exact h
      · have := hmono j i1 h; omega
    subst e1
    have e0 : i0 = i1 := by
      rcases Nat.lt_trichotomy i0 i1 with h | h | h
      · have := hmono i0 i1 h; omega
      · exact h
      · have := hmono i1 i0 h; omega
    subst e0
    exact ⟨h0, h1⟩
  refine ⟨{x | ∃ j, ∃ s ∈ S j, x = 4 * 4 ^ j + s}, ?_, ?_⟩
  · rintro ⟨a, d, hd, h⟩
    obtain ⟨j0, hj0⟩ := h 0 (by omega)
    simp only [zero_mul, add_zero] at hj0
    have key : ∀ i, i + 1 < k → (∃ s ∈ S j0, a + i * d = 4 * 4 ^ j0 + s) ∧
        (∃ s ∈ S j0, a + (i + 1) * d = 4 * 4 ^ j0 + s) := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨j, hj⟩ := h 2 (by omega)
        have t := htriple j a d hd ⟨j0, hj0⟩ (by simpa using h 1 (by omega)) hj
        have e := hdisj _ _ _ t.1 hj0
        subst e
        simpa using t
      | succ i ih =>
        intro hi
        have ih' := ih (by omega)
        obtain ⟨j, hj⟩ := h (i + 2) (by omega)
        have t := htriple j (a + i * d) d hd ⟨j0, ih'.1⟩
          ⟨j0, by have := ih'.2; rwa [show a + i * d + d = a + (i + 1) * d by ring]⟩
          (by rwa [show a + i * d + 2 * d = a + (i + 2) * d by ring])
        have e := hdisj _ _ _ t.1 ih'.1
        subst e
        refine ⟨ih'.2, ?_⟩
        rwa [show a + (i + 1 + 1) * d = a + (i + 2) * d by ring]
    obtain ⟨s0, hs0, ha⟩ := hj0
    refine free_explicit (by omega) (hS2 j0) ⟨s0, d, hd, fun i hi => ?_⟩
    have hmem : ∃ s ∈ S j0, a + i * d = 4 * 4 ^ j0 + s := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact ⟨s0, hs0, by simpa using ha⟩
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        exact (key m (by omega)).2
    obtain ⟨s, hs, e⟩ := hmem
    have : s0 + i * d = s := by omega
    rw [Finset.mem_coe, this]
    exact hs
  · intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain ⟨T, hT1, hT2, hT3⟩ := ext_set k 0
      have : T = ∅ := by simpa using hT1
      rw [← hT3, this]
      simp
    · set j := Nat.log 4 N + 1 with hj
      have h1 : N ≤ 4 ^ j := (Nat.lt_pow_succ_log_self (by norm_num) N).le
      have h2 : 4 ^ j ≤ 4 * N := by
        have := Nat.pow_log_le_self 4 hN.ne'
        rw [hj, pow_succ]
        omega
      obtain ⟨T, hT1, hT2, hT3⟩ := ext_set k N
      have h3 : r k N ≤ r k (4 ^ j) := by
        rw [← hT3]
        exact le_r (hT1.trans (Finset.Icc_subset_Icc_right h1)) hT2
      have hsub : (((S j).image (fun s => 4 * 4 ^ j + s) : Finset ℕ) : Set ℕ) ⊆
          {x | ∃ j, ∃ s ∈ S j, x = 4 * 4 ^ j + s} ∩ Set.Icc 1 (20 * N) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        have := Finset.mem_Icc.mp (hS1 j hs)
        exact ⟨⟨j, s, hs, rfl⟩, by constructor <;> omega⟩
      have hfin : ({x | ∃ j, ∃ s ∈ S j, x = 4 * 4 ^ j + s} ∩ Set.Icc 1 (20 * N)).Finite :=
        (Set.finite_Icc 1 (20 * N)).inter_of_right _
      have h4 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun x y h => by simpa using h),
        hS3 j] at h4
      exact h3.trans h4
