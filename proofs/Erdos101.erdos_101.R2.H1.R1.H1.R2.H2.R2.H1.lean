import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Line-Injective Collinear Triple Fiber Caps, Cherry Energy, and Heavy-Pivot Extraction
Shared proved lemmas for `Erdos101` line-injective `S × S × S` reductions.
-/

-- Credit: @DPS0340

namespace Scratch101LineInjTriples

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma eq_of_fst_snd_eq {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {e1 e2 : S × S × S} (h1 : e1 ∈ T) (h2 : e2 ∈ T)
    (hx : e1.1 = e2.1) (hy : e1.2.1 = e2.2.1) : e1 = e2 :=
  hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (by dsimp only; rw [hx, hy])

theorem l1_first_coord_cherry :
    ∀ δ : ℝ, 0 < δ →
      ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        δ * (S.card : ℝ) ^ 2 ≤ T.card →
        (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧
        δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
  intro δ hδ S T hinj hT
  have hcap : ∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card := fun x => by
    let Fx := T.filter (fun e => e.1 = x)
    let f : S × S × S → S := fun e => e.2.1
    have hmaps : (Fx : Set (S × S × S)).MapsTo f ((Finset.univ : Finset S) : Set S) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hfi : (Fx : Set (S × S × S)).InjOn f := by
      intro e1 he1 e2 he2 heq
      obtain ⟨h1T, hx1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
      obtain ⟨h2T, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
      exact eq_of_fst_snd_eq hinj h1T h2T (hx1.trans hx2.symm) heq
    calc
      Fx.card ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn f hmaps hfi
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : δ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum_nat : ∑ x : S, (T.filter (fun e => e.1 = x)).card = T.card := by
    have h1 : ∀ x ∈ (Finset.univ : Finset S), (T.filter (fun e => e.1 = x)).card =
        ∑ e ∈ T, if e.1 = x then 1 else 0 := fun x _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T, (∑ x : S, if e.1 = x then 1 else 0) = 1 := fun _ _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
    (fun x => ((T.filter (fun e => e.1 = x)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
      _ ≤ (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
  exact le_of_mul_le_mul_left hmul hSR_pos

theorem l2_middle_pivot_bijection :
    ∀ δ : ℝ, 0 < δ →
      ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
        1 ≤ S.card →
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        δ * (S.card : ℝ) ^ 2 ≤ T.card →
        ∃ y₀ : S,
          δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
          ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
            (T.filter (fun e => e.2.1 = y₀)).card := by
  intro δ hδ S T hS1 hinj hT
  have hSpos : 0 < S.card := by omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hSpos
  have huniv_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨p₀, hp₀⟩, Finset.mem_univ _⟩
  have hsum_nat : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    have h1 : ∀ y ∈ (Finset.univ : Finset S), (T.filter (fun e => e.2.1 = y)).card =
        ∑ e ∈ T, if e.2.1 = y then 1 else 0 := fun y _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T, (∑ y : S, if e.2.1 = y then 1 else 0) = 1 := fun _ _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex : ∃ y₀ : S, δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card := by
    by_contra! hlt
    have hsum_lt : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) <
        ∑ _y : S, δ * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne (fun y _ => hlt y)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_lt
    nlinarith
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, Finset.card_image_of_injOn ?_⟩
  intro e1 he1 e2 he2 heq
  obtain ⟨h1T, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
  obtain ⟨h2T, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
  exact eq_of_fst_snd_eq hinj h1T h2T heq (hy1.trans hy2.symm)

theorem l3_second_coord_cherry :
    ∀ δ : ℝ, 0 < δ →
      ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        δ * (S.card : ℝ) ^ 2 ≤ T.card →
        (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) ∧
        δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 := by
  intro δ hδ S T hinj hT
  have hcap : ∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card := fun y => by
    let Fy := T.filter (fun e => e.2.1 = y)
    let f : S × S × S → S := fun e => e.1
    have hmaps : (Fy : Set (S × S × S)).MapsTo f ((Finset.univ : Finset S) : Set S) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hfi : (Fy : Set (S × S × S)).InjOn f := by
      intro e1 he1 e2 he2 heq
      obtain ⟨h1T, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
      obtain ⟨h2T, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
      exact eq_of_fst_snd_eq hinj h1T h2T heq (hy1.trans hy2.symm)
    calc
      Fy.card ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn f hmaps hfi
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : δ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum_nat : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    have h1 : ∀ y ∈ (Finset.univ : Finset S), (T.filter (fun e => e.2.1 = y)).card =
        ∑ e ∈ T, if e.2.1 = y then 1 else 0 := fun y _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T, (∑ y : S, if e.2.1 = y then 1 else 0) = 1 := fun _ _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
    (fun y => ((T.filter (fun e => e.2.1 = y)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
      _ ≤ (S.card : ℝ) * ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 := hcs
  exact le_of_mul_le_mul_left hmul hSR_pos

end Scratch101LineInjTriples

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2.H1 := Scratch101LineInjTriples.l1_first_coord_cherry
