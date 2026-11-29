import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1
import Mathlib

namespace OMAProof63839H1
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

lemma key10 (n0 n1 n2 p0 p1 p2 a0 a1 a2 m0 m1 m2 : ℝ)
    (hm0 : m0 = n1 * p2 - n2 * p1) (hm1 : m1 = n2 * p0 - n0 * p2) (hm2 : m2 = n0 * p1 - n1 * p0)
    (h1 : n0 * a0 + n1 * a1 + n2 * a2 = 0) (h2 : p0 * a0 + p1 * a1 + p2 * a2 = 0)
    (hs : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 2 * a2) (ha : 0 < a2) (hM : 0 < m0 ^ 2 + m1 ^ 2 + m2 ^ 2) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a0 = 2 * m2 * m0 ∧ (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a1 = 2 * m2 * m1 ∧
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a2 = 2 * m2 * m2 := by
  have c0 : a1 * m2 - a2 * m1 = 0 := by linear_combination n0 * h2 - p0 * h1 + a1 * hm2 - a2 * hm1
  have c1 : a2 * m0 - a0 * m2 = 0 := by linear_combination n1 * h2 - p1 * h1 + a2 * hm0 - a0 * hm2
  have c2 : a0 * m1 - a1 * m0 = 0 := by linear_combination n2 * h2 - p2 * h1 + a0 * hm1 - a1 * hm0
  have q0 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a0 = (a0 * m0 + a1 * m1 + a2 * m2) * m0 := by
    linear_combination m1 * c2 - m2 * c1
  have q1 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a1 = (a0 * m0 + a1 * m1 + a2 * m2) * m1 := by
    linear_combination m2 * c0 - m0 * c2
  have q2 : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a2 = (a0 * m0 + a1 * m1 + a2 * m2) * m2 := by
    linear_combination m0 * c1 - m1 * c0
  have hk : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * ((a0 * m0 + a1 * m1 + a2 * m2) ^ 2
      - 2 * (a0 * m0 + a1 * m1 + a2 * m2) * m2) = 0 := by
    linear_combination -((m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a0 + (a0 * m0 + a1 * m1 + a2 * m2) * m0) * q0
      - ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a1 + (a0 * m0 + a1 * m1 + a2 * m2) * m1) * q1
      - ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a2 + (a0 * m0 + a1 * m1 + a2 * m2) * m2) * q2
      + (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) ^ 2 * hs + 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * q2
  have hk2 : (a0 * m0 + a1 * m1 + a2 * m2) * ((a0 * m0 + a1 * m1 + a2 * m2) - 2 * m2) = 0 := by
    rcases mul_eq_zero.mp hk with h | h
    · linarith
    · linear_combination h
  have hk0 : (a0 * m0 + a1 * m1 + a2 * m2) ≠ 0 := by
    intro h0
    have : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * a2 = 0 := by linear_combination q2 + m2 * h0
    have := mul_pos hM ha
    linarith
  have hk' : a0 * m0 + a1 * m1 + a2 * m2 = 2 * m2 := by
    rcases mul_eq_zero.mp hk2 with h | h
    · exact absurd h hk0
    · linarith
  exact ⟨by linear_combination q0 + m0 * hk', by linear_combination q1 + m1 * hk',
    by linear_combination q2 + m2 * hk'⟩

lemma mnz10 (n0 n1 n2 p0 p1 p2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 = 1 ∧ (0 < n0 ∨ (n0 = 0 ∧ 0 < n1)))
    (hp : p0 ^ 2 + p1 ^ 2 = 1 ∧ (0 < p0 ∨ (p0 = 0 ∧ 0 < p1)))
    (hne : ¬(n0 = p0 ∧ n1 = p1 ∧ n2 = p2)) :
    0 < (n1 * p2 - n2 * p1) ^ 2 + (n2 * p0 - n0 * p2) ^ 2 + (n0 * p1 - n1 * p0) ^ 2 := by
  by_contra hM
  replace hM := not_lt.mp hM
  have s0 := sq_nonneg (n1 * p2 - n2 * p1)
  have s1 := sq_nonneg (n2 * p0 - n0 * p2)
  have s2 := sq_nonneg (n0 * p1 - n1 * p0)
  have e0 : n1 * p2 - n2 * p1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e1 : n2 * p0 - n0 * p2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e2 : n0 * p1 - n1 * p0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have hd : (n0 * p0 + n1 * p1) ^ 2 = 1 := by
    linear_combination (p0 ^ 2 + p1 ^ 2) * hn.1 + hp.1 - (n0 * p1 - n1 * p0) * e2
  have hx0 : p0 = (n0 * p0 + n1 * p1) * n0 := by linear_combination (-p0) * hn.1 - n1 * e2
  have hx1 : p1 = (n0 * p0 + n1 * p1) * n1 := by linear_combination (-p1) * hn.1 + n0 * e2
  have hdd : ((n0 * p0 + n1 * p1) - 1) * ((n0 * p0 + n1 * p1) + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hdd with h | h
  · have q0 : p0 = n0 := by linear_combination hx0 + n0 * h
    have q1 : p1 = n1 := by linear_combination hx1 + n1 * h
    have q2 : p2 = n2 := by
      linear_combination (n2 - p2) * hn.1 + n1 * e0 + n1 * n2 * q1 - n0 * e1 + n0 * n2 * q0
    exact hne ⟨q0.symm, q1.symm, q2.symm⟩
  · have q0 : p0 = -n0 := by linear_combination hx0 + n0 * h
    have q1 : p1 = -n1 := by linear_combination hx1 + n1 * h
    rcases hn.2 with h3 | ⟨h3, h4⟩ <;> rcases hp.2 with h5 | ⟨h5, h6⟩ <;> linarith

lemma inter10 (n p u v : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1))) (hnp : n ≠ p)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (hun : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) (hup : p 0 * u 0 + p 1 * u 1 + p 2 * (1 - u 2) = 0)
    (hvn : n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0) (hvp : p 0 * v 0 + p 1 * v 1 + p 2 * (1 - v 2) = 0) :
    u = v := by
  have hne : ¬(n 0 = p 0 ∧ n 1 = p 1 ∧ n 2 = p 2) := by
    rintro ⟨a, b, c⟩
    apply hnp
    funext i
    fin_cases i
    exacts [a, b, c]
  have hM := mnz10 _ _ _ _ _ _ hn hp hne
  obtain ⟨u0, u1, u2⟩ := key10 (n 0) (n 1) (n 2) (p 0) (p 1) (p 2) (u 0) (u 1) (1 - u 2) _ _ _
    rfl rfl rfl hun hup (by linear_combination hu.1) (by linarith [hu.2]) hM
  obtain ⟨v0, v1, v2⟩ := key10 (n 0) (n 1) (n 2) (p 0) (p 1) (p 2) (v 0) (v 1) (1 - v 2) _ _ _
    rfl rfl rfl hvn hvp (by linear_combination hv.1) (by linarith [hv.2]) hM
  have hM' := hM.ne'
  funext i
  fin_cases i
  · exact mul_left_cancel₀ hM' (u0.trans v0.symm)
  · exact mul_left_cancel₀ hM' (u1.trans v1.symm)
  · have := mul_left_cancel₀ hM' (u2.trans v2.symm)
    show u 2 = v 2
    linarith

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1.H1 := by
  intro U C hU hC
  have hB : ∀ n ∈ C, U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) ⊆ U ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4 :=
    fun n hn => ⟨Finset.filter_subset _ _, (hC n hn).2⟩
  have hint : ∀ q ∈ C, ∀ r ∈ C, q ≠ r →
      (U.filter (fun u => q 0 * u 0 + q 1 * u 1 + q 2 * (1 - u 2) = 0) ∩
        U.filter (fun u => r 0 * u 0 + r 1 * u 1 + r 2 * (1 - u 2) = 0)).card ≤ 1 := by
    intro q hq r hr hne
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_inter, Finset.mem_filter] at hu hv
    exact inter10 q r u v (hC q hq).1 (hC r hr).1 hne (hU u hu.1.1) (hU v hv.1.1)
      hu.1.2 hu.2.2 hv.1.2 hv.2.2
  obtain ⟨a, b, c, d⟩ :=
    pack U C (fun n => U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) hB hint
  have hf : ∀ u ∈ U, C.filter (fun q => u ∈ U.filter
      (fun w => q 0 * w 0 + q 1 * w 1 + q 2 * (1 - w 2) = 0)) =
      C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
    intro u hu
    apply Finset.filter_congr
    intro q _
    simp [Finset.mem_filter, hu]
  refine ⟨a, fun u hu => by rw [← hf u hu]; exact b u hu, ?_, ?_⟩
  · rw [← c]
    exact Finset.sum_congr rfl (fun u hu => by rw [hf u hu])
  · have e : ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ^ 2 =
        ∑ u ∈ U, (C.filter (fun q => u ∈ U.filter
          (fun w => q 0 * w 0 + q 1 * w 1 + q 2 * (1 - w 2) = 0))).card ^ 2 :=
      Finset.sum_congr rfl (fun u hu => by rw [hf u hu])
    rw [e]
    exact d

end OMAProof63839H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1.H1 := OMAProof63839H1.main
