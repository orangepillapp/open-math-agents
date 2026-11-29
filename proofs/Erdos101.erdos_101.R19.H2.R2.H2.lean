import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2
import Mathlib

namespace OMAProof63652H2
open EuclideanGeometry
open scoped Classical

lemma four_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (· ∈ L)).card = 4 := by
  have coe : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext; simp [and_comm]
  rw [← Set.ncard_coe_finset, coe]; exact h.2

theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R2.H2 := by
  intro η hη S V2 V3 hV2 hV3 p₀ hp₀ hp2 hp3 hd23 E hE hEcard hrich
  have hV3n : V3.card ≤ S.card := Finset.card_le_card hV3
  -- star lines through p₀
  have hA : E.card ≤ (3 * S.card) * (E.image (fun yz => line[ℝ, p₀, yz.1])).card := by
    refine Finset.card_le_mul_card_image E _ ?_
    intro L hL
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hL
    have h4 := four_card (hrich w hw).2.1
    have hsub : E.filter (fun x => line[ℝ, p₀, x.1] = line[ℝ, p₀, w.1]) ⊆
        ((S.filter (· ∈ line[ℝ, p₀, w.1])).erase p₀) ×ˢ V3 := by
      intro x hx
      obtain ⟨hxE, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hE hxE)
      refine Finset.mem_product.mpr ⟨?_, h2⟩
      refine Finset.mem_erase.mpr ⟨fun h => hp2 (h ▸ h1), Finset.mem_filter.mpr ⟨hV2 h1, ?_⟩⟩
      rw [← hxL]; exact right_mem_affineSpan_pair ℝ _ _
    have hp0 : p₀ ∈ S.filter (· ∈ line[ℝ, p₀, w.1]) :=
      Finset.mem_filter.mpr ⟨hp₀, left_mem_affineSpan_pair ℝ _ _⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 3 * V3.card := by rw [Finset.card_product, Finset.card_erase_of_mem hp0, h4]
      _ ≤ 3 * S.card := Nat.mul_le_mul_left 3 hV3n
  -- transversal lines
  have hB : E.card ≤ 12 * (E.image (fun yz => line[ℝ, yz.1, yz.2])).card := by
    refine Finset.card_le_mul_card_image E _ ?_
    intro L hL
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hL
    have h4 := four_card (hrich w hw).2.2.2
    have hsub : E.filter (fun x => line[ℝ, x.1, x.2] = line[ℝ, w.1, w.2]) ⊆
        (S.filter (· ∈ line[ℝ, w.1, w.2])).offDiag := by
      intro x hx
      obtain ⟨hxE, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hE hxE)
      refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hV2 h1, ?_⟩,
        Finset.mem_filter.mpr ⟨hV3 h2, ?_⟩, fun h => Finset.disjoint_left.mp hd23 h1 (h ▸ h2)⟩
      · rw [← hxL]; exact left_mem_affineSpan_pair ℝ _ _
      · rw [← hxL]; exact right_mem_affineSpan_pair ℝ _ _
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 12 := by rw [Finset.offDiag_card, h4]
  set I1 := (E.image (fun yz => line[ℝ, p₀, yz.1])).card
  set I2 := (E.image (fun yz => line[ℝ, yz.1, yz.2])).card
  have hAr : (E.card : ℝ) ≤ 3 * (S.card : ℝ) * I1 := by exact_mod_cast hA
  have hBr : (E.card : ℝ) ≤ 12 * (I2 : ℝ) := by exact_mod_cast hB
  have hn0 : (0 : ℝ) ≤ S.card := by positivity
  refine ⟨?_, by linarith⟩
  rcases eq_or_lt_of_le hn0 with h0 | hpos
  · rw [← h0]; simp
  · have : (S.card : ℝ) * (η * S.card) ≤ (S.card : ℝ) * (3 * I1) := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    linarith

end OMAProof63652H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H2 := OMAProof63652H2.main
