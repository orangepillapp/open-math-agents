import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H1:
-- hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.
-- Credit: @weed1231

lemma OMA.omits_four_consecutive (S : Finset ℕ)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (a : ℕ) :
    ¬ Finset.Icc a (a + 3) ⊆ S := by
  intro hsub
  have hcard : (Finset.Icc a (a + 3)).card = 4 := by
    rw [Nat.card_Icc]
    omega
  have hAP : ((Finset.Icc a (a + 3) : Finset ℕ) : Set ℕ).IsAPOfLength 4 := by
    refine ⟨a, 1, ?_, ?_⟩
    · simpa using congrArg (fun m : ℕ => (m : ℕ∞)) hcard
    · ext x
      constructor
      · intro hx
        have hx' : a ≤ x ∧ x ≤ a + 3 := by simpa using hx
        refine ⟨x - a, ?_, ?_⟩
        · have : x - a < 4 := by omega
          exact_mod_cast this
        · simp only [smul_eq_mul, mul_one]
          omega
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < 4 := by exact_mod_cast hj
        simp only [Finset.mem_coe, Finset.mem_Icc, smul_eq_mul, mul_one]
        omega
  have hbad := hfree _ (fun x hx => hsub hx) hAP
  norm_num at hbad

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3.H1 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hsub hfree
    by_cases hN : N < 4
    · have hcard : S.card ≤ N := by simpa using Finset.card_le_card hsub
      omega
    have hN4 : 4 ≤ N := by omega
    let L := S.filter (fun x => x ≤ N - 4)
    let U := S.filter (fun x => ¬ x ≤ N - 4)
    have hLsub : L ⊆ Finset.Icc 1 (N - 4) := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub h.1)).1, h.2⟩
    have hLfree : (L : Set ℕ).IsAPOfLengthFree 4 := by
      intro t ht hAP
      exact hfree t (fun x hx => (Finset.mem_filter.mp (ht hx)).1) hAP
    have hL := ih (N - 4) (by omega) L hLsub hLfree
    have hUsub : U ⊆ Finset.Icc (N - 3) N := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      have hb := Finset.mem_Icc.mp (hsub h.1)
      exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
    have hIcard : (Finset.Icc (N - 3) N).card = 4 := by
      rw [Nat.card_Icc]
      omega
    have hUcard : U.card ≤ 3 := by
      have hle : U.card ≤ 4 := (Finset.card_le_card hUsub).trans_eq hIcard
      by_contra h
      have hcard : U.card = 4 := by omega
      have heq : U = Finset.Icc (N - 3) N :=
        Finset.eq_of_subset_of_card_le hUsub (by omega)
      have hfull : Finset.Icc (N - 3) ((N - 3) + 3) ⊆ S := by
        rw [show N - 3 + 3 = N by omega, ← heq]
        exact Finset.filter_subset _ _
      exact OMA.omits_four_consecutive S hfree (N - 3) hfull
    have hpartition : L.card + U.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun x => x ≤ N - 4)
    omega
