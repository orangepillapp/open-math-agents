import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2
import Mathlib

namespace E101P54931H1

open scoped BigOperators Classical

theorem h1_sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 := by
  intro α β ι T key C w hcap hw hdist
  classical
  let K : Finset β := T.image key
  let F : β → Finset α := fun k => T.filter (fun t => key t = k)
  let A₀ : β → Finset α := fun k => if h : (F k).Nonempty then {h.choose} else ∅
  let A₁ : β → Finset α := fun k => if h : (F k).Nonempty then (F k).erase h.choose else ∅
  have hA₀_sub (k : β) : A₀ k ⊆ F k := by
    by_cases h : (F k).Nonempty
    · simp only [A₀, dif_pos h, Finset.singleton_subset_iff]
      exact h.choose_spec
    · simp [A₀, dif_neg h]
  have hA₁_sub (k : β) : A₁ k ⊆ F k := by
    by_cases h : (F k).Nonempty
    · simp only [A₁, dif_pos h]
      exact Finset.erase_subset _ _
    · simp [A₁, dif_neg h]
  have hA₀_card (k : β) : (A₀ k).card ≤ 1 := by
    by_cases h : (F k).Nonempty <;> simp [A₀, h]
  have hA₁_card (k : β) : (A₁ k).card ≤ 1 := by
    by_cases h : (F k).Nonempty
    · simp only [A₁, dif_pos h, Finset.card_erase_of_mem h.choose_spec]
      have hk : (F k).card ≤ 2 := by simpa [F, Finset.filter_congr_decidable] using hcap k
      omega
    · simp [A₁, dif_neg h]
  have hF_cov (k : β) {t : α} (ht : t ∈ F k) (ht1 : t ∉ A₁ k) : t ∈ A₀ k := by
    have hne : (F k).Nonempty := ⟨t, ht⟩
    simp only [A₁, dif_pos hne, Finset.mem_erase, not_and_or, not_ne_iff] at ht1
    simp only [A₀, dif_pos hne, Finset.mem_singleton]
    rcases ht1 with hteq | hnot
    · exact hteq
    · exact (hnot ht).elim
  let sel : Finset β → β → Finset α := fun B k => if k ∈ B then A₁ k else A₀ k
  let M : Finset β → Finset α := fun B => K.biUnion (sel B)
  have hsel_sub (B : Finset β) (k : β) : sel B k ⊆ F k := by
    by_cases hk : k ∈ B <;> simp only [sel, hk, ↓reduceIte]
    · exact hA₁_sub k
    · exact hA₀_sub k
  have hsel_card (B : Finset β) (k : β) : (sel B k).card ≤ 1 := by
    by_cases hk : k ∈ B <;> simp only [sel, hk, ↓reduceIte]
    · exact hA₁_card k
    · exact hA₀_card k
  have hM_sub (B : Finset β) : M B ⊆ T := by
    intro t ht
    obtain ⟨k, _, htk⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp (hsel_sub B k htk)).1
  have hM_inj (B : Finset β) : Set.InjOn key (M B : Set α) := by
    intro t₁ ht₁ t₂ ht₂ hkeq
    obtain ⟨k₁, _, htk₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨k₂, _, htk₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
    have hk₁ : key t₁ = k₁ := (Finset.mem_filter.mp (hsel_sub B k₁ htk₁)).2
    have hk₂ : key t₂ = k₂ := (Finset.mem_filter.mp (hsel_sub B k₂ htk₂)).2
    have hk12 : k₁ = k₂ := hk₁.symm.trans (hkeq.trans hk₂)
    subst hk12
    exact Finset.card_le_one.mp (hsel_card B k₁) t₁ htk₁ t₂ htk₂
  let good : Finset β → C → Prop := fun B e => ∀ j : Fin 4, w e j ∈ M B
  let D : Finset β → Finset ι := fun B =>
    (C.attach.filter (fun e => good B e)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hD_sub (B : Finset β) : D B ⊆ C := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
    exact e.property
  have hD_keep (B : Finset β) (e : C) (he : (e : ι) ∈ D B) (j : Fin 4) : w e j ∈ M B := by
    obtain ⟨e', he', hval⟩ := Finset.mem_map.mp he
    have heeq : e' = e := Subtype.ext hval
    subst heeq
    exact (Finset.mem_filter.mp he').2 j
  have hD_card (B : Finset β) : (D B).card = (C.attach.filter (fun e => good B e)).card :=
    Finset.card_map _
  have hfiber (e : C) :
      K.powerset.card ≤ 16 * (K.powerset.filter (fun B => good B e)).card := by
    let S_e : Finset β := Finset.univ.image (fun j : Fin 4 => key (w e j))
    let B_pos : Finset β :=
      (Finset.univ.filter (fun j : Fin 4 => w e j ∈ A₁ (key (w e j)))).image (fun j => key (w e j))
    have hSe_sub : S_e ⊆ K := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image_of_mem key (hw e j)
    have hSe_card : S_e.card = 4 := by
      rw [Finset.card_image_of_injective _ (hdist e), Finset.card_fin]
    have hBpos_sub : B_pos ⊆ S_e := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let f : Finset β → Finset β := fun R => R ∪ B_pos
    have hf_maps : Set.MapsTo f ((K \ S_e).powerset : Set (Finset β))
        ((K.powerset.filter (fun B => good B e)) : Set (Finset β)) := by
      intro R hR
      have hRsub : R ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (hRsub.trans Finset.sdiff_subset) (hBpos_sub.trans hSe_sub), ?_⟩
      intro j
      let k := key (w e j)
      have hkK : k ∈ K := Finset.mem_image_of_mem key (hw e j)
      have hkSe : k ∈ S_e := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hknotR : k ∉ R := fun hmem => (Finset.mem_sdiff.mp (hRsub hmem)).2 hkSe
      have hwF : w e j ∈ F k := Finset.mem_filter.mpr ⟨hw e j, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨k, hkK, ?_⟩
      by_cases hw1 : w e j ∈ A₁ k
      · have hkB : k ∈ B_pos :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw1⟩, rfl⟩
        have hkf : k ∈ f R := Finset.mem_union_right R hkB
        simpa [sel, hkf] using hw1
      · have hkf : k ∉ f R := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hknotR h1
          · obtain ⟨j', hj', hkeq⟩ := Finset.mem_image.mp h2
            have hjeq : j' = j := hdist e hkeq
            subst hjeq
            exact hw1 (Finset.mem_filter.mp hj').2
        simpa [sel, hkf] using hF_cov k hwF hw1
    have hf_inj : Set.InjOn f ((K \ S_e).powerset : Set (Finset β)) := by
      intro R₁ hR₁ R₂ hR₂ heq
      dsimp only [f] at heq
      have hR₁sub : R₁ ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR₁)
      have hR₂sub : R₂ ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR₂)
      ext x
      constructor
      · intro hx
        have hxnotB : x ∉ B_pos := fun hB => (Finset.mem_sdiff.mp (hR₁sub hx)).2 (hBpos_sub hB)
        have hxu : x ∈ R₂ ∪ B_pos := heq ▸ Finset.mem_union_left B_pos hx
        exact (Finset.mem_union.mp hxu).resolve_right hxnotB
      · intro hx
        have hxnotB : x ∉ B_pos := fun hB => (Finset.mem_sdiff.mp (hR₂sub hx)).2 (hBpos_sub hB)
        have hxu : x ∈ R₁ ∪ B_pos := heq.symm ▸ Finset.mem_union_left B_pos hx
        exact (Finset.mem_union.mp hxu).resolve_right hxnotB
    have hcard_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Finset.card_powerset] at hcard_le
    rw [Finset.card_powerset]
    have hsdiff : (K \ S_e).card + S_e.card = K.card := Finset.card_sdiff_add_card_eq_card hSe_sub
    rw [hSe_card] at hsdiff
    rw [← hsdiff, pow_add]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    omega
  have hsum_swap :
      ∑ e ∈ C.attach, (K.powerset.filter (fun B => good B e)).card =
        ∑ B ∈ K.powerset, (D B).card := by
    simp_rw [hD_card, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_bound :
      C.card * K.powerset.card ≤ 16 * ∑ B ∈ K.powerset, (D B).card := by
    calc
      C.card * K.powerset.card
        = C.attach.card * K.powerset.card := by rw [Finset.card_attach]
      _ = ∑ _e ∈ C.attach, K.powerset.card := by simp
      _ ≤ ∑ e ∈ C.attach, 16 * (K.powerset.filter (fun B => good B e)).card :=
          Finset.sum_le_sum (fun e _ => hfiber e)
      _ = 16 * ∑ e ∈ C.attach, (K.powerset.filter (fun B => good B e)).card := by
          rw [Finset.mul_sum]
      _ = 16 * ∑ B ∈ K.powerset, (D B).card := by rw [hsum_swap]
  have hex : ∃ B ∈ K.powerset, C.card ≤ 16 * (D B).card := by
    by_contra! hbad
    have hlt : ∑ B ∈ K.powerset, (16 * (D B).card + 1) ≤ ∑ _B ∈ K.powerset, C.card :=
      Finset.sum_le_sum (fun B hB => hbad B hB)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlt
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    rw [Nat.mul_comm K.powerset.card C.card] at hlt
    have hpos : 0 < K.powerset.card := by
      rw [Finset.card_powerset]
      exact pow_pos (by decide) _
    omega
  obtain ⟨B, _, hB⟩ := hex
  exact ⟨M B, hM_sub B, hM_inj B, D B, hD_sub B, hB, hD_keep B⟩

end E101P54931H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 :=
  E101P54931H1.h1_sol
