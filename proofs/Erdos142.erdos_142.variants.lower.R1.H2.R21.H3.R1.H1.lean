import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R21.H3.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R21.H3.R1
-- Credit: @futurum-dev

/-! Popular midpoint. Let Q be the pairs b < b' of T of equal parity. The ordered equal-parity pairs number
e^2 + o^2 >= |T|^2 / 2 (e, o the numbers of even and odd elements) and consist of the diagonal, Q and its mirror,
so 8 |Q| >= 2 |T|^2 - 4 |T| >= |T|^2 as |T| >= 4. The midpoints (b + b') / 2 lie in [1, N], so some c is the
midpoint of at least |Q| / N pairs; R is the set of their half-differences. -/

namespace OMA142Pm

lemma sq_sum_le (e o : ℕ) : (e + o) * (e + o) ≤ 2 * (e * e + o * o) := by
  rcases Nat.le_total e o with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 2 * (e * e + (e + d) * (e + d)) = (e + (e + d)) * (e + (e + d)) + d * d := by ring
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 2 * ((o + d) * (o + d) + o * o) = (o + d + o) * (o + d + o) + d * d := by ring
    omega

lemma pairs_lower (T : Finset ℕ) (ht : 4 ≤ T.card) :
    T.card * T.card ≤ 8 * ((T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0)).card := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0) := ⟨_, rfl⟩
  rw [← hQ]
  have hQmem : ∀ q : ℕ × ℕ, q ∈ Q ↔ (q.1 ∈ T ∧ q.2 ∈ T) ∧ q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0 := by
    intro q
    rw [hQ, Finset.mem_filter, Finset.mem_product]
  have hEO : (T.filter (fun x => x % 2 = 0)).card + (T.filter (fun x => x % 2 = 1)).card = T.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => by omega))]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
  have hdisj : Disjoint ((T.filter (fun x => x % 2 = 0)) ×ˢ (T.filter (fun x => x % 2 = 0)))
      ((T.filter (fun x => x % 2 = 1)) ×ˢ (T.filter (fun x => x % 2 = 1))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have a1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have a2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    omega
  have hcov : ((T.filter (fun x => x % 2 = 0)) ×ˢ (T.filter (fun x => x % 2 = 0))) ∪
      ((T.filter (fun x => x % 2 = 1)) ×ˢ (T.filter (fun x => x % 2 = 1))) ⊆
      (T.image (fun x => (x, x)) ∪ Q) ∪ Q.image Prod.swap := by
    intro q hq
    have hfacts : q.1 ∈ T ∧ q.2 ∈ T ∧ (q.1 + q.2) % 2 = 0 := by
      rcases Finset.mem_union.mp hq with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
        have a1 := Finset.mem_filter.mp h1
        have a2 := Finset.mem_filter.mp h2
        exact ⟨a1.1, a2.1, by omega⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
        have a1 := Finset.mem_filter.mp h1
        have a2 := Finset.mem_filter.mp h2
        exact ⟨a1.1, a2.1, by omega⟩
    obtain ⟨m1, m2, hpar⟩ := hfacts
    rcases Nat.lt_trichotomy q.1 q.2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hQmem q).mpr ⟨⟨m1, m2⟩, h, hpar⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.1, m1, ?_⟩))
      exact Prod.ext rfl h
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.swap, ?_, Prod.swap_swap q⟩)
      refine (hQmem q.swap).mpr ⟨⟨m2, m1⟩, h, ?_⟩
      show (q.2 + q.1) % 2 = 0
      omega
  have hc1 := Finset.card_le_card hcov
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product] at hc1
  have hc2 : ((T.image (fun x => (x, x)) ∪ Q) ∪ Q.image Prod.swap).card ≤ T.card + Q.card + Q.card :=
    calc ((T.image (fun x => (x, x)) ∪ Q) ∪ Q.image Prod.swap).card
        ≤ (T.image (fun x => (x, x)) ∪ Q).card + (Q.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ ((T.image (fun x => (x, x))).card + Q.card) + Q.card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ T.card + Q.card + Q.card :=
          Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) _
  have hsq := sq_sum_le (T.filter (fun x => x % 2 = 0)).card (T.filter (fun x => x % 2 = 1)).card
  rw [hEO] at hsq
  have h4 : 4 * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ ht
  omega

end OMA142Pm

open OMA142Pm in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1.H1 := by
  classical
  intro N T hT ht
  have hlow := pairs_lower T ht
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0) := ⟨_, rfl⟩
  rw [← hQ] at hlow
  have hQmem : ∀ q : ℕ × ℕ, q ∈ Q ↔ (q.1 ∈ T ∧ q.2 ∈ T) ∧ q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0 := by
    intro q
    rw [hQ, Finset.mem_filter, Finset.mem_product]
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hN : 0 < N := by
    have := Finset.mem_Icc.mp (hT hx0)
    omega
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun m => (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = m)).card) hne
  have hmaps : ∀ q ∈ Q, (q.1 + q.2) / 2 ∈ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨⟨m1, m2⟩, hlt, hpar⟩ := (hQmem q).mp hq
    have a1 := Finset.mem_Icc.mp (hT m1)
    have a2 := Finset.mem_Icc.mp (hT m2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : Q.card = ∑ m ∈ Finset.Icc 1 N, (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = m)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle := Finset.sum_le_card_nsmul (Finset.Icc 1 N)
    (fun m => (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = m)).card)
    (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c)).card hmax
  rw [smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hle
  have hbound : Q.card ≤ N * (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c)).card := by
    rw [hsum]
    exact hle
  have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.2 - q.1) / 2)
      ((Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' he
    obtain ⟨hqQ, hqc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqQ', hqc'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨-, hlt, hpar⟩ := (hQmem q).mp hqQ
    obtain ⟨-, hlt', hpar'⟩ := (hQmem q').mp hqQ'
    have e1 : (q.1 + q.2) / 2 = c := hqc
    have e2 : (q'.1 + q'.2) / 2 = c := hqc'
    have e3 : (q.2 - q.1) / 2 = (q'.2 - q'.1) / 2 := he
    exact Prod.ext (by omega) (by omega)
  refine ⟨c, (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c)).image (fun q : ℕ × ℕ => (q.2 - q.1) / 2),
    ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqQ, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨m1, m2⟩, hlt, hpar⟩ := (hQmem q).mp hqQ
    have a1 := Finset.mem_Icc.mp (hT m1)
    have a2 := Finset.mem_Icc.mp (hT m2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injOn hinj]
    calc T.card ^ 2 = T.card * T.card := sq _
      _ ≤ 8 * Q.card := hlow
      _ ≤ 8 * (N * (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c)).card) := Nat.mul_le_mul_left _ hbound
      _ = 8 * N * (Q.filter (fun q : ℕ × ℕ => (q.1 + q.2) / 2 = c)).card := by ring
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqQ, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨m1, m2⟩, hlt, hpar⟩ := (hQmem q).mp hqQ
    have e1 : (q.1 + q.2) / 2 = c := hqc
    refine ⟨⟨q.1, m1, ?_⟩, ?_⟩
    · show q.1 + (q.2 - q.1) / 2 = c
      omega
    · have e2 : c + (q.2 - q.1) / 2 = q.2 := by omega
      show c + (q.2 - q.1) / 2 ∈ T
      rw [e2]
      exact m2
