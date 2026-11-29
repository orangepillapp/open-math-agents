import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R3.H3.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R3.H3.R1
-- Credit: @futurum-dev

/-! Reduce modulo p > 2N. A progression of nonzero step in the image of S pulls back to an integer progression
of S, because the sum of two elements of S stays below p (so x(i+2) + x(i) = 2 x(i+1) holds over the integers);
if it is decreasing, reverse it.

Source: the lemma below is adapted from cyclic_freiman_embed in the merged reduction file
reductions/Erdos142.erdos_142.variants.lower.R2.H1.R3.lean of this repository. -/

namespace OMA142Embed

lemma cyclic_freiman_embed {k N p : ℕ} (hk : 3 ≤ k) (hp2N : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  have _hp : NeZero p := ⟨by omega⟩
  rintro ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun i => if hi : i < k then (Finset.mem_image.mp (hmem i hi)).choose else 0
  have hx_spec (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (Finset.mem_image.mp (hmem i hi)).choose_spec
  have hx_le (i : ℕ) (hi : i < k) : x i ≤ N := (Finset.mem_Icc.mp (hS (hx_spec i hi).1)).2
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := (hx_spec 0 (by omega)).2
    have h1 := (hx_spec 1 (by omega)).2
    rw [heq] at h0
    have hd0 : d = 0 := by
      have hsub : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
      exact (by simpa using add_left_cancel hsub : 0 = d).symm
    exact hd hd0
  have hmid (i : ℕ) (hi2 : i + 1 + 1 < k) : x (i + 1 + 1) + x i = 2 * x (i + 1) := by
    have h0 := (hx_spec i (by omega)).2
    have h1 := (hx_spec (i + 1) (by omega)).2
    have h2 := (hx_spec (i + 1 + 1) hi2).2
    have hmod : ((x (i + 1 + 1) + x i : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [h2, h0, h1]
      push_cast
      ring
    have hltL : x (i + 1 + 1) + x i < p := by
      have := hx_le (i + 1 + 1) hi2; have := hx_le i (by omega); omega
    have hltR : 2 * x (i + 1) < p := by
      have := hx_le (i + 1) (by omega); omega
    have hv := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt hltL, ZMod.val_natCast_of_lt hltR] at hv
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · let δ := x 1 - x 0
    have hstep : ∀ i, (i < k → x i = x 0 + i * δ) ∧
        (i + 1 < k → x (i + 1) = x 0 + (i + 1) * δ) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => by simp, fun _ => ?_⟩
        simp [δ]
        omega
      | succ i ih =>
        refine ⟨ih.2, fun hi2 => ?_⟩
        have e0 := ih.1 (by omega)
        have e1 := ih.2 (by omega)
        have em := hmid i hi2
        have hmul1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
        have hmul2 : (i + 1 + 1) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
        omega
    exact hno ⟨x 0, δ, by omega, fun i hi => (hstep i).1 hi ▸ (hx_spec i hi).1⟩
  · let δ := x 0 - x 1
    have hstep : ∀ i, (i < k → x i + i * δ = x 0) ∧
        (i + 1 < k → x (i + 1) + (i + 1) * δ = x 0) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => by simp, fun _ => ?_⟩
        simp [δ]
        omega
      | succ i ih =>
        refine ⟨ih.2, fun hi2 => ?_⟩
        have e0 := ih.1 (by omega)
        have e1 := ih.2 (by omega)
        have em := hmid i hi2
        have hmul1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
        have hmul2 : (i + 1 + 1) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
        omega
    refine hno ⟨x (k - 1), δ, by omega, fun j hj => ?_⟩
    have elast := (hstep (k - 1)).1 (by omega)
    have erev := (hstep (k - 1 - j)).1 (by omega)
    have hsplit : j * δ + (k - 1 - j) * δ = (k - 1) * δ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : j ≤ k - 1)]
    have heq : x (k - 1) + j * δ = x (k - 1 - j) := by omega
    exact heq ▸ (hx_spec (k - 1 - j) (by omega)).1

end OMA142Embed

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1.H3 :=
  fun k N p hk _ hp S hS hno => OMA142Embed.cyclic_freiman_embed hk hp hS hno
