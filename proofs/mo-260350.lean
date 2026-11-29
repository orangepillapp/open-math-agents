import OMAStatements.S_mo_260350
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_260350.main := by
  intro p k r hp _ hk hr S h0 hsize
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  let nonzero := (Finset.univ : Finset (ZMod p)).erase 0
  have hnonzero : nonzero.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  by_cases hr0 : r = 0
  · subst r
    have hsub : S ⊆ nonzero := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ ha), Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [hnonzero] at hle
    simp at hsize
    omega
  have htwo : 2 < p := by
    have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    simp at hpow
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  by_contra hn
  let D (i : ℕ) := S.image (fun x => (2 : ZMod p) ^ i * x)
  have hcard (i : ℕ) : (D i).card = S.card :=
    Finset.card_image_iff.mpr fun a _ b _ h => mul_left_cancel₀ (pow_ne_zero i h2) h
  have hdisj {i j : ℕ} (hij : i < j) (hj : j ≤ r) : Disjoint (D i) (D j) := by
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hzi
    obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hzj
    let d := j - i
    have hd : i + d = j := by dsimp [d]; omega
    have hpowlo : (2 : ℕ) ≤ 2 ^ d := by
      have ht : (2 : ℕ) ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
      simpa using ht
    have hpowhi : (2 : ℕ) ^ d ≤ k :=
      (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)).trans hr
    have hab : a = ((2 ^ d : ℕ) : ZMod p) * b := by
      push_cast
      apply mul_left_cancel₀ (pow_ne_zero i h2)
      rw [← mul_assoc, ← pow_add, hd]
      exact haz.trans hbz.symm
    have hne : b ≠ a := by
      intro hba
      subst b
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
      have hpw : ((2 ^ d : ℕ) : ZMod p) = 1 := by
        apply mul_right_cancel₀ ha0
        simpa using hab.symm
      have he := congrArg ZMod.val hpw
      have h1 : (1 : ZMod p).val = 1 := by
        simpa using (ZMod.val_natCast_of_lt (show 1 < p by omega))
      rw [ZMod.val_natCast_of_lt (hpowhi.trans_lt hk), h1] at he
      omega
    exact hn ⟨b, hb, a, ha, hne, 2 ^ d, by omega, hpowhi, hab⟩
  have hd : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj h hj'
    · exact (hdisj h hi').symm
  have hsub : (Finset.range (r + 1)).biUnion D ⊆ nonzero := by
    intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr
      ⟨mul_ne_zero (pow_ne_zero i h2) (fun h => h0 (h ▸ ha)), Finset.mem_univ _⟩
  have hcount : ((Finset.range (r + 1)).biUnion D).card = (r + 1) * S.card := by
    rw [Finset.card_biUnion hd]
    simp [hcard]
  have hle := Finset.card_le_card hsub
  rw [hcount, hnonzero, Nat.mul_comm] at hle
  exact (not_lt_of_ge hle) ((Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mp hsize)
