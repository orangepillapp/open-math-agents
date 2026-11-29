import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3`
Three-coloring rainbow triple separation (`≤ 27×`) and horizontal-line excision (`≤ |S|`).
Also includes `H2` for `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2` (3-slot core peeling).
Credit: @DPS0340
-/

namespace ScratchR1H2R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem r2_h2 :
    ∀ ρ : ℝ, 0 < ρ → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
      ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
        ∃ T2 ⊆ T, (ρ / 2) * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) ∧
          (∀ t ∈ T2,
            (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.1 = t.1)).card : ℝ) ∧
            (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
            (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.2 = t.2.2)).card : ℝ)) := by
  intro ρ hρ n S hSn T hTcard
  let τ : ℝ := (ρ / 6) * (n : ℝ)
  have hτ : 0 ≤ τ := by positivity
  have hpeel : ∀ m : ℕ, ∀ A1 A2 A3 : Finset S, A1.card + A2.card + A3.card = m →
      ∀ U : Finset (S × S × S),
        (∀ t ∈ U, t.1 ∈ A1 ∧ t.2.1 ∈ A2 ∧ t.2.2 ∈ A3) →
        ∃ U' ⊆ U, (U.card : ℝ) - (m : ℝ) * τ ≤ (U'.card : ℝ) ∧
          ∀ t ∈ U',
            τ ≤ ((U'.filter (fun u => u.1 = t.1)).card : ℝ) ∧
            τ ≤ ((U'.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
            τ ≤ ((U'.filter (fun u => u.2.2 = t.2.2)).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A1 A2 A3 hm U hU
      by_cases hall : ∀ t ∈ U,
          τ ≤ ((U.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          τ ≤ ((U.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          τ ≤ ((U.filter (fun u => u.2.2 = t.2.2)).card : ℝ)
      · refine ⟨U, Finset.Subset.refl _, ?_, hall⟩
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
        linarith
      · push Not at hall
        obtain ⟨t₀, ht₀U, hbad⟩ := hall
        have hmem := hU t₀ ht₀U
        by_cases h1 : ¬ (τ ≤ ((U.filter (fun u => u.1 = t₀.1)).card : ℝ))
        · let U1 := U.filter (fun u => u.1 ≠ t₀.1)
          let A1' := A1.erase t₀.1
          have hlt : A1'.card + A2.card + A3.card < m := by
            have : A1'.card < A1.card := Finset.card_erase_lt_of_mem hmem.1; omega
          have hdrop : (U.card : ℝ) - τ ≤ (U1.card : ℝ) := by
            have hsp : ((U.filter (fun u => u.1 = t₀.1)).card : ℝ) + (U1.card : ℝ) = (U.card : ℝ) := by
              exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (p := fun u => u.1 = t₀.1)
            linarith
          have hU1 : ∀ t ∈ U1, t.1 ∈ A1' ∧ t.2.1 ∈ A2 ∧ t.2.2 ∈ A3 := by
            intro t ht; obtain ⟨htU, hne⟩ := Finset.mem_filter.mp ht
            exact ⟨Finset.mem_erase.mpr ⟨hne, (hU t htU).1⟩, (hU t htU).2.1, (hU t htU).2.2⟩
          obtain ⟨U', hU'sub, hU'card, hU'deg⟩ :=
            ih (A1'.card + A2.card + A3.card) hlt A1' A2 A3 rfl U1 hU1
          have hm' : ((A1'.card + A2.card + A3.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          exact ⟨U', hU'sub.trans (Finset.filter_subset _ _), by nlinarith, hU'deg⟩
        · push Not at h1
          by_cases h2 : ¬ (τ ≤ ((U.filter (fun u => u.2.1 = t₀.2.1)).card : ℝ))
          · let U1 := U.filter (fun u => u.2.1 ≠ t₀.2.1)
            let A2' := A2.erase t₀.2.1
            have hlt : A1.card + A2'.card + A3.card < m := by
              have : A2'.card < A2.card := Finset.card_erase_lt_of_mem hmem.2.1; omega
            have hdrop : (U.card : ℝ) - τ ≤ (U1.card : ℝ) := by
              have hsp : ((U.filter (fun u => u.2.1 = t₀.2.1)).card : ℝ) + (U1.card : ℝ) = (U.card : ℝ) := by
                exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (p := fun u => u.2.1 = t₀.2.1)
              linarith
            have hU1 : ∀ t ∈ U1, t.1 ∈ A1 ∧ t.2.1 ∈ A2' ∧ t.2.2 ∈ A3 := by
              intro t ht; obtain ⟨htU, hne⟩ := Finset.mem_filter.mp ht
              exact ⟨(hU t htU).1, Finset.mem_erase.mpr ⟨hne, (hU t htU).2.1⟩, (hU t htU).2.2⟩
            obtain ⟨U', hU'sub, hU'card, hU'deg⟩ :=
              ih (A1.card + A2'.card + A3.card) hlt A1 A2' A3 rfl U1 hU1
            have hm' : ((A1.card + A2'.card + A3.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
            exact ⟨U', hU'sub.trans (Finset.filter_subset _ _), by nlinarith, hU'deg⟩
          · push Not at h2
            have h3 : ((U.filter (fun u => u.2.2 = t₀.2.2)).card : ℝ) < τ := hbad h1 h2
            let U1 := U.filter (fun u => u.2.2 ≠ t₀.2.2)
            let A3' := A3.erase t₀.2.2
            have hlt : A1.card + A2.card + A3'.card < m := by
              have : A3'.card < A3.card := Finset.card_erase_lt_of_mem hmem.2.2; omega
            have hdrop : (U.card : ℝ) - τ ≤ (U1.card : ℝ) := by
              have hsp : ((U.filter (fun u => u.2.2 = t₀.2.2)).card : ℝ) + (U1.card : ℝ) = (U.card : ℝ) := by
                exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (p := fun u => u.2.2 = t₀.2.2)
              linarith
            have hU1 : ∀ t ∈ U1, t.1 ∈ A1 ∧ t.2.1 ∈ A2 ∧ t.2.2 ∈ A3' := by
              intro t ht; obtain ⟨htU, hne⟩ := Finset.mem_filter.mp ht
              exact ⟨(hU t htU).1, (hU t htU).2.1, Finset.mem_erase.mpr ⟨hne, (hU t htU).2.2⟩⟩
            obtain ⟨U', hU'sub, hU'card, hU'deg⟩ :=
              ih (A1.card + A2.card + A3'.card) hlt A1 A2 A3' rfl U1 hU1
            have hm' : ((A1.card + A2.card + A3'.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
            exact ⟨U', hU'sub.trans (Finset.filter_subset _ _), by nlinarith, hU'deg⟩
  let Uall : Finset S := Finset.univ
  have hUall_card : Uall.card = S.card := by simp [Uall]
  obtain ⟨T2, hT2T, hT2card, hT2deg⟩ :=
    hpeel (Uall.card + Uall.card + Uall.card) Uall Uall Uall rfl T
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
  have hsum_le : ((Uall.card + Uall.card + Uall.card : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    have : Uall.card + Uall.card + Uall.card ≤ 3 * n := by omega
    exact_mod_cast this
  have hsub : ((Uall.card + Uall.card + Uall.card : ℕ) : ℝ) * τ ≤ (3 * (n : ℝ)) * τ :=
    mul_le_mul_of_nonneg_right hsum_le hτ
  have h3tau : (3 * (n : ℝ)) * τ = (ρ / 2) * (n : ℝ) ^ 2 := by dsimp only [τ]; ring
  exact ⟨T2, hT2T, by linarith, hT2deg⟩

theorem r3_h1 :
    ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
      (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
      ∃ V1 V2 V3 : Finset ℝ², V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ T1 ⊆ T, T.card ≤ 27 * T1.card ∧
          ∀ t ∈ T1, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 := by
  intro S T hT
  let Col := S → Fin 3
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 3) : Finset ℝ² :=
    (S.attach.filter (fun x => c x = k)).image Subtype.val
  have hcls_mem : ∀ c k x, x ∈ cls c k ↔ ∃ hx : x ∈ S, c ⟨x, hx⟩ = k := by
    intro c k x
    simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hcy, hyx⟩ => hyx ▸ ⟨hy, hcy⟩, fun ⟨hx, hcx⟩ => ⟨⟨x, hx⟩, hcx, rfl⟩⟩
  let goodT (c : Col) (t : S × S × S) : Prop :=
    c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2
  have hper_t : ∀ t ∈ T, Fintype.card Col ≤ 27 * (Finset.univ.filter (fun c : Col => goodT c t)).card := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := hT t ht
    let w : Fin 3 → S := ![t.1, t.2.1, t.2.2]
    have hw_inj : Function.Injective w := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [w] at hij ⊢
      all_goals first
        | rfl
        | exact absurd hij h12 | exact absurd hij.symm h12
        | exact absurd hij h13 | exact absurd hij.symm h13
        | exact absurd hij h23 | exact absurd hij.symm h23
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 3, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 3, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 3, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact hw_inj (Classical.choose_spec h)
    let encode : Col → Col × (Fin 3 → Fin 3) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 3, w i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x; simp only [paint, dif_neg hx] at hfx; exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodT c t)) ×ˢ (Finset.univ : Finset (Fin 3 → Fin 3)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpainted c 0, hpainted c 1, hpainted c 2⟩, Finset.mem_univ _⟩
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h33 : Fintype.card (Fin 3 → Fin 3) = 27 := by rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h33] at hle
    linarith
  have hsum_le : Fintype.card Col * T.card ≤ 27 * ∑ c : Col, (T.filter (goodT c)).card := by
    calc Fintype.card Col * T.card
        = ∑ _t ∈ T, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ t ∈ T, 27 * (Finset.univ.filter (fun c : Col => goodT c t)).card :=
          Finset.sum_le_sum fun t ht => hper_t t ht
      _ = 27 * ∑ t ∈ T, (Finset.univ.filter (fun c : Col => goodT c t)).card := by rw [Finset.mul_sum]
      _ = 27 * ∑ c : Col, (T.filter (goodT c)).card := by
          congr 1; simp only [Finset.card_filter]
          exact Finset.sum_comm (s := T) (t := (Finset.univ : Finset Col))
            (f := fun t c => if goodT c t then (1 : ℕ) else 0)
  have hex : ∃ c : Col, T.card ≤ 27 * (T.filter (goodT c)).card := by
    by_contra hall
    push Not at hall
    have hlt : 27 * ∑ c : Col, (T.filter (goodT c)).card < Fintype.card Col * T.card := by
      calc 27 * ∑ c : Col, (T.filter (goodT c)).card
          = ∑ c : Col, 27 * (T.filter (goodT c)).card := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), T.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * T.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hcls_sub : ∀ k, cls c k ⊆ S := fun k x hx => (hcls_mem c k x).mp hx |>.1
  have hcls_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨_, h1⟩ := (hcls_mem c i x).mp hxi
    obtain ⟨_, h2⟩ := (hcls_mem c j x).mp hxj
    exact hij (h1.symm.trans h2)
  refine ⟨cls c 0, cls c 1, cls c 2, hcls_sub 0, hcls_sub 1, hcls_sub 2,
    hcls_disj 0 1 (by decide), hcls_disj 0 2 (by decide), hcls_disj 1 2 (by decide),
    T.filter (goodT c), Finset.filter_subset _ _, hc, ?_⟩
  intro t ht
  obtain ⟨_, hc0, hc1, hc2⟩ := Finset.mem_filter.mp ht
  exact ⟨(hcls_mem c 0 _).mpr ⟨t.1.2, hc0⟩, (hcls_mem c 1 _).mpr ⟨t.2.1.2, hc1⟩,
    (hcls_mem c 2 _).mpr ⟨t.2.2.2, hc2⟩⟩

private lemma mem_line_of_collinear {a b c : ℝ²} (hab : a ≠ b)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) : c ∈ line[ℝ, a, b] := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hr₁0 : r₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_vadd] at hr₁; exact hab hr₁.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨r₂ * r₁⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp only [vadd_eq_add] at hr₁ hr₂
  rw [hr₁, hr₂]
  have hcancel : (r₂ * r₁⁻¹) * r₁ = r₂ := by field_simp [hr₁0]
  rw [smul_add, smul_smul, hcancel]
  module

private lemma horiz_line_eq {a b : ℝ²} (hab : a 0 ≠ b 0) (hy : a 1 = b 1) :
    line[ℝ, a, b] = line[ℝ, !₂[(0 : ℝ), a 1], !₂[(1 : ℝ), a 1]] := by
  have hne : (!₂[(0 : ℝ), a 1] : ℝ²) ≠ !₂[(1 : ℝ), a 1] := by
    intro h; have := congrArg (fun p : ℝ² => p 0) h; norm_num at this
  have hmem : ∀ p : ℝ², p 1 = a 1 → p ∈ line[ℝ, !₂[(0 : ℝ), a 1], !₂[(1 : ℝ), a 1]] := by
    intro p hp1
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p 0, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i; fin_cases i
    · simp
    · simp [hp1]; ring
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem a rfl) (hmem b hy.symm)
    (fun h => hab (congrArg (fun p : ℝ² => p 0) h))

theorem r3_h2 :
    ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
      (T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
        (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)).card ≤ S.card := by
  intro S T hInj hTri
  let H := T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
    (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)
  have hH_eq : ∀ t ∈ H, (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 := by
    intro t ht
    obtain ⟨htT, h12 | h13 | h23⟩ := Finset.mem_filter.mp ht
    · exact h12
    · obtain ⟨h01, h02, _, hcol⟩ := hTri t htT
      have hne13 : (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) := fun h => h02 (congrArg (fun p : ℝ² => p 0) h)
      have hcol' : Collinear ℝ ({(t.1 : ℝ²), (t.2.2 : ℝ²), (t.2.1 : ℝ²)} : Set ℝ²) := by
        have hset : ({(t.1 : ℝ²), (t.2.2 : ℝ²), (t.2.1 : ℝ²)} : Set ℝ²) =
            {(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} := by ext x; simp; tauto
        rwa [hset]
      have hbL : (t.2.1 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)] := mem_line_of_collinear hne13 hcol'
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hbL
      rw [← hr, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h13]
      ring
    · obtain ⟨_, _, h12', hcol⟩ := hTri t htT
      have hne23 : (t.2.1 : ℝ²) ≠ (t.2.2 : ℝ²) := fun h => h12' (congrArg (fun p : ℝ² => p 0) h)
      have hcol' : Collinear ℝ ({(t.2.1 : ℝ²), (t.2.2 : ℝ²), (t.1 : ℝ²)} : Set ℝ²) := by
        have hset : ({(t.2.1 : ℝ²), (t.2.2 : ℝ²), (t.1 : ℝ²)} : Set ℝ²) =
            {(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} := by ext x; simp; tauto
        rwa [hset]
      have haL : (t.1 : ℝ²) ∈ line[ℝ, (t.2.1 : ℝ²), (t.2.2 : ℝ²)] := mem_line_of_collinear hne23 hcol'
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp haL
      rw [← hr, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h23]
      ring
  have himg : H.image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) ⊆
      S.image (fun p => line[ℝ, !₂[(0 : ℝ), p 1], !₂[(1 : ℝ), p 1]]) := by
    intro L hL
    obtain ⟨t, htH, rfl⟩ := Finset.mem_image.mp hL
    have htT : t ∈ T := (Finset.mem_filter.mp htH).1
    refine Finset.mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, ?_⟩
    exact (horiz_line_eq (hTri t htT).1 (hH_eq t htH)).symm
  have hInjH : (H : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
    hInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  calc H.card = (H.image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])).card :=
        (Finset.card_image_of_injOn hInjH).symm
    _ ≤ (S.image (fun p => line[ℝ, !₂[(0 : ℝ), p 1], !₂[(1 : ℝ), p 1]])).card :=
        Finset.card_le_card himg
    _ ≤ S.card := Finset.card_image_le

end ScratchR1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := ScratchR1H2R1H2R1H1.r3_h1
