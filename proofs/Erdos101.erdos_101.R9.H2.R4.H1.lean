import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4
import Mathlib

namespace OMAProof65607H1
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

lemma par9 (n0 n1 n2 p0 p1 p2 a0 a1 a2 : ℝ)
    (h1 : n0 * a0 + n1 * a1 + n2 * a2 = 0) (h2 : p0 * a0 + p1 * a1 + p2 * a2 = 0) :
    ((n1 * p2 - n2 * p1) ^ 2 + (n2 * p0 - n0 * p2) ^ 2 + (n0 * p1 - n1 * p0) ^ 2) * a0 =
      (a0 * (n1 * p2 - n2 * p1) + a1 * (n2 * p0 - n0 * p2) + a2 * (n0 * p1 - n1 * p0)) *
        (n1 * p2 - n2 * p1) ∧
    ((n1 * p2 - n2 * p1) ^ 2 + (n2 * p0 - n0 * p2) ^ 2 + (n0 * p1 - n1 * p0) ^ 2) * a1 =
      (a0 * (n1 * p2 - n2 * p1) + a1 * (n2 * p0 - n0 * p2) + a2 * (n0 * p1 - n1 * p0)) *
        (n2 * p0 - n0 * p2) ∧
    ((n1 * p2 - n2 * p1) ^ 2 + (n2 * p0 - n0 * p2) ^ 2 + (n0 * p1 - n1 * p0) ^ 2) * a2 =
      (a0 * (n1 * p2 - n2 * p1) + a1 * (n2 * p0 - n0 * p2) + a2 * (n0 * p1 - n1 * p0)) *
        (n0 * p1 - n1 * p0) := by
  have c0 : a1 * (n0 * p1 - n1 * p0) - a2 * (n2 * p0 - n0 * p2) = 0 := by
    linear_combination n0 * h2 - p0 * h1
  have c1 : a2 * (n1 * p2 - n2 * p1) - a0 * (n0 * p1 - n1 * p0) = 0 := by
    linear_combination n1 * h2 - p1 * h1
  have c2 : a0 * (n2 * p0 - n0 * p2) - a1 * (n1 * p2 - n2 * p1) = 0 := by
    linear_combination n2 * h2 - p2 * h1
  exact ⟨by linear_combination (n2 * p0 - n0 * p2) * c2 - (n0 * p1 - n1 * p0) * c1,
    by linear_combination (n0 * p1 - n1 * p0) * c0 - (n1 * p2 - n2 * p1) * c2,
    by linear_combination (n1 * p2 - n2 * p1) * c1 - (n2 * p0 - n0 * p2) * c0⟩

lemma sqpos9 (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  by_contra h
  replace h := not_lt.mp h
  have s0 := sq_nonneg (w 0)
  have s1 := sq_nonneg (w 1)
  have s2 := sq_nonneg (w 2)
  have e0 : w 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e1 : w 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e2 : w 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  apply hw
  funext i
  fin_cases i
  exacts [e0, e1, e2]

lemma mnz9 (a b : Fin 3 → ℝ) (hb : b ≠ 0) (hab : ∀ t : ℝ, a ≠ t • b) :
    0 < (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2 := by
  by_contra hM
  replace hM := not_lt.mp hM
  have s0 := sq_nonneg (a 1 * b 2 - a 2 * b 1)
  have s1 := sq_nonneg (a 2 * b 0 - a 0 * b 2)
  have s2 := sq_nonneg (a 0 * b 1 - a 1 * b 0)
  have e0 : a 1 * b 2 - a 2 * b 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e1 : a 2 * b 0 - a 0 * b 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e2 : a 0 * b 1 - a 1 * b 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have hB := sqpos9 b hb
  have g0 : a 0 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * b 0 := by
    linear_combination b 1 * e2 - b 2 * e1
  have g1 : a 1 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * b 1 := by
    linear_combination b 2 * e0 - b 0 * e2
  have g2 : a 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * b 2 := by
    linear_combination b 0 * e1 - b 1 * e0
  apply hab ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) / (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2))
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
  fin_cases i
  exacts [g0, g1, g2]

lemma inter9 (V : Finset (Fin 3 → ℝ)) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hV : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (n p : Fin 3 → ℝ) (hp : p ≠ 0) (hnp : ∀ t : ℝ, n ≠ t • p) (u v : Fin 3 → ℝ) (hu : u ∈ V) (hv : v ∈ V)
    (hun : n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0) (hup : p 0 * u 0 + p 1 * u 1 + p 2 * u 2 = 0)
    (hvn : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0) (hvp : p 0 * v 0 + p 1 * v 1 + p 2 * v 2 = 0) :
    u = v := by
  by_contra huv
  have hM := mnz9 n p hp hnp
  obtain ⟨u0, u1, u2⟩ := par9 _ _ _ _ _ _ _ _ _ hun hup
  obtain ⟨v0, v1, v2⟩ := par9 _ _ _ _ _ _ _ _ _ hvn hvp
  set M := (n 1 * p 2 - n 2 * p 1) ^ 2 + (n 2 * p 0 - n 0 * p 2) ^ 2 + (n 0 * p 1 - n 1 * p 0) ^ 2
  set m0 := n 1 * p 2 - n 2 * p 1
  set m1 := n 2 * p 0 - n 0 * p 2
  set m2 := n 0 * p 1 - n 1 * p 0
  set ku := u 0 * m0 + u 1 * m1 + u 2 * m2
  set kv := v 0 * m0 + v 1 * m1 + v 2 * m2
  have hkv : kv ≠ 0 := by
    intro h0
    have z0 : v 0 = 0 := (mul_eq_zero.mp (by rw [v0, h0, zero_mul])).resolve_left hM.ne'
    have z1 : v 1 = 0 := (mul_eq_zero.mp (by rw [v1, h0, zero_mul])).resolve_left hM.ne'
    have z2 : v 2 = 0 := (mul_eq_zero.mp (by rw [v2, h0, zero_mul])).resolve_left hM.ne'
    apply hV0 v hv
    funext i
    fin_cases i
    exacts [z0, z1, z2]
  have g0 : u 0 * kv = ku * v 0 :=
    mul_left_cancel₀ hM.ne' (by linear_combination kv * u0 - ku * v0)
  have g1 : u 1 * kv = ku * v 1 :=
    mul_left_cancel₀ hM.ne' (by linear_combination kv * u1 - ku * v1)
  have g2 : u 2 * kv = ku * v 2 :=
    mul_left_cancel₀ hM.ne' (by linear_combination kv * u2 - ku * v2)
  apply hV u hu v hv huv (ku / kv)
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hkv]
  fin_cases i
  exacts [g0, g1, g2]

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R4.H1 := by
  intro V W hV0 hV hW hW2
  have hB : ∀ w ∈ W, V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) ⊆ V ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 :=
    fun w hw => ⟨Finset.filter_subset _ _, (hW w hw).2⟩
  have hint : ∀ q ∈ W, ∀ r ∈ W, q ≠ r →
      (V.filter (fun v => q 0 * v 0 + q 1 * v 1 + q 2 * v 2 = 0) ∩
        V.filter (fun v => r 0 * v 0 + r 1 * v 1 + r 2 * v 2 = 0)).card ≤ 1 := by
    intro q hq r hr hne
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_inter, Finset.mem_filter] at hu hv
    exact inter9 V hV0 hV q r (hW r hr).1 (hW2 q hq r hr hne) u v hu.1.1 hv.1.1
      hu.1.2 hu.2.2 hv.1.2 hv.2.2
  obtain ⟨a, b, -, -⟩ :=
    pack V W (fun w => V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) hB hint
  have hf : ∀ v ∈ V, W.filter (fun q => v ∈ V.filter
      (fun x => q 0 * x 0 + q 1 * x 1 + q 2 * x 2 = 0)) =
      W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
    intro v hv
    apply Finset.filter_congr
    intro q _
    simp [Finset.mem_filter, hv]
  exact ⟨a, fun v hv => by rw [← hf v hv]; exact b v hv⟩

end OMAProof65607H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4.H1 := OMAProof65607H1.main
