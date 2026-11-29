import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1
import Mathlib

namespace OMAProof64158H1
open scoped Classical

lemma pack_two {α : Type*} [DecidableEq α] {s t : Finset α} {x y : α} (hxy : x ≠ y)
    (hx : x ∈ s ∩ t) (hy : y ∈ s ∩ t) : 2 ≤ (s ∩ t).card := by
  have h : ({x, y} : Finset α) ⊆ s ∩ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card h
  rwa [Finset.card_pair hxy] at this

lemma pack {α ι : Type*} [DecidableEq α] [DecidableEq ι] (S : Finset α) (Q : Finset ι)
    (B : ι → Finset α) (hB : ∀ q ∈ Q, B q ⊆ S ∧ (B q).card = 4)
    (hinter : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → (B q ∩ B r).card ≤ 1) :
    12 * Q.card ≤ S.card * (S.card - 1) ∧
    (∀ p ∈ S, 3 * (Q.filter (fun q => p ∈ B q)).card ≤ S.card - 1) ∧
    (∑ p ∈ S, (Q.filter (fun q => p ∈ B q)).card = 4 * Q.card) ∧
    16 * Q.card ^ 2 ≤ S.card * ∑ p ∈ S, (Q.filter (fun q => p ∈ B q)).card ^ 2 := by
  have hsum : ∑ p ∈ S, (Q.filter (fun q => p ∈ B q)).card = 4 * Q.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ q ∈ Q, (∑ p ∈ S, if p ∈ B q then 1 else 0) = 4 := by
      intro q hq
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hB q hq).1, (hB q hq).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · have hdisj : (Q : Set ι).PairwiseDisjoint (fun q => (B q).offDiag) := by
      intro q hq r hr hne
      refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
      obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.mp hz1
      obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.mp hz2
      have := pack_two a3 (Finset.mem_inter.mpr ⟨a1, b1⟩) (Finset.mem_inter.mpr ⟨a2, b2⟩)
      have := hinter q hq r hr hne
      omega
    have hsub : Q.biUnion (fun q => (B q).offDiag) ⊆ S.offDiag :=
      Finset.biUnion_subset.mpr (fun q hq => Finset.offDiag_mono (hB q hq).1)
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at h
    have h12 : ∀ q ∈ Q, (B q).offDiag.card = 12 := by
      intro q hq; rw [Finset.offDiag_card, (hB q hq).2]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul] at h
    rw [Nat.mul_sub, mul_one, ← sq, sq]
    linarith
  · intro p hp
    set Qp := Q.filter (fun q => p ∈ B q)
    have hdisj : (Qp : Set ι).PairwiseDisjoint (fun q => (B q).erase p) := by
      intro q hq r hr hne
      have hq' := Finset.mem_filter.mp hq
      have hr' := Finset.mem_filter.mp hr
      refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
      obtain ⟨a1, a2⟩ := Finset.mem_erase.mp hz1
      obtain ⟨_, b2⟩ := Finset.mem_erase.mp hz2
      have := pack_two a1 (Finset.mem_inter.mpr ⟨a2, b2⟩) (Finset.mem_inter.mpr ⟨hq'.2, hr'.2⟩)
      have := hinter q hq'.1 r hr'.1 hne
      omega
    have hsub : Qp.biUnion (fun q => (B q).erase p) ⊆ S.erase p :=
      Finset.biUnion_subset.mpr (fun q hq =>
        Finset.erase_subset_erase p (hB q (Finset.mem_filter.mp hq).1).1)
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at h
    have h3 : ∀ q ∈ Qp, ((B q).erase p).card = 3 := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      rw [Finset.card_erase_of_mem hq'.2, (hB q hq'.1).2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h
    linarith
  · have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => (Q.filter (fun q => p ∈ B q)).card)
    rw [hsum] at this
    calc 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
      _ ≤ _ := this

lemma col_of_line {a b x y z : ℂ} (hab : a ≠ b)
    (hx : ((b - a) * starRingEnd ℂ (x - a)).im = 0)
    (hy : ((b - a) * starRingEnd ℂ (y - a)).im = 0)
    (hz : ((b - a) * starRingEnd ℂ (z - a)).im = 0) :
    ((y - x) * starRingEnd ℂ (z - x)).im = 0 := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im] at hx hy hz ⊢
  have h0 : (b.re - a.re) * ((y.re - x.re) * -(z.im - x.im) + (y.im - x.im) * (z.re - x.re)) = 0 := by
    linear_combination (y.re - x.re) * (hz - hx) - (z.re - x.re) * (hy - hx)
  have h1 : (b.im - a.im) * ((y.re - x.re) * -(z.im - x.im) + (y.im - x.im) * (z.re - x.re)) = 0 := by
    linear_combination (y.im - x.im) * (hz - hx) - (z.im - x.im) * (hy - hx)
  by_cases e0 : b.re - a.re = 0
  · by_cases e1 : b.im - a.im = 0
    · exfalso; apply hab; apply Complex.ext <;> linarith
    · exact (mul_eq_zero.mp h1).resolve_left e1
  · exact (mul_eq_zero.mp h0).resolve_left e0

theorem main : OMA.R_Erdos101_erdos_101_R11_H2_R1.H1 := by
  intro Z Q h5 hQ
  have hB : ∀ F ∈ Q, (fun F : Finset ℂ => F) F ⊆ Z ∧ ((fun F : Finset ℂ => F) F).card = 4 :=
    fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1⟩
  have hint : ∀ F ∈ Q, ∀ G ∈ Q, F ≠ G →
      ((fun F : Finset ℂ => F) F ∩ (fun F : Finset ℂ => F) G).card ≤ 1 := by
    intro F hF G hG hne
    simp only
    by_contra h
    push Not at h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    obtain ⟨haF, haG⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbF, hbG⟩ := Finset.mem_inter.mp hb
    obtain ⟨hFZ, hF4, hFc⟩ := hQ F hF
    obtain ⟨hGZ, hG4, hGc⟩ := hQ G hG
    have hline : ∀ x ∈ F ∪ G, ((b - a) * starRingEnd ℂ (x - a)).im = 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hFc a haF b hbF x hx
      · exact hGc a haG b hbG x hx
    have hlt : (F ∩ G).card < 4 := by
      by_contra h4
      push Not at h4
      have e1 : F ∩ G = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have e2 : F ∩ G = G := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (e1.symm.trans e2)
    have hU : 5 ≤ (F ∪ G).card := by
      have := Finset.card_union_add_card_inter F G
      omega
    obtain ⟨V, hVU, hV5⟩ := Finset.exists_subset_card_eq hU
    apply h5 V (hVU.trans (Finset.union_subset hFZ hGZ)) hV5
    intro x hx y hy z hz
    exact col_of_line hab (hline x (hVU hx)) (hline y (hVU hy)) (hline z (hVU hz))
  exact pack Z Q (fun F => F) hB hint

end OMAProof64158H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1.H1 := OMAProof64158H1.main
