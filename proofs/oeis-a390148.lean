import OMAStatements.S_oeis_a390148
import Mathlib

/-!
# A390148: split primes divide one or two other radii

Source of the Lean proof: the-omega-institute/trureturing, file(s)
D5/S3/Arith/Descartes/PrimitiveSphereRadii.lean and
D5/S3/Arith/Descartes/SplitPrimeSphereRadii.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: modules concatenated, imports, options, metadata comments and axiom printouts removed, and a final bridge to the statement added.
-/

section

namespace D5.S3.Arith.Descartes.PrimitiveSphereRadii

open Finset

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The common gcd of the four radii; no pairwise coprimality is required. -/
def gcd4 (r : Fin 4 → ℕ) : ℕ := univ.gcd r

/-- Descartes' equation for four spheres together with a tangent plane. -/
def sphereDescartes (r : Fin 4 → ℕ) : Prop :=
  (∑ i, (1 / r i : ℚ)) ^ 2 = 3 * ∑ i, (1 / r i : ℚ) ^ 2

def commonMultiple (r : Fin 4 → ℕ) : ℕ := univ.lcm r

def curvature (r : Fin 4 → ℕ) (i : Fin 4) : ℕ := commonMultiple r / r i

private lemma radius_dvd (r : Fin 4 → ℕ) (i : Fin 4) : r i ∣ commonMultiple r :=
  dvd_lcm (mem_univ i)

private lemma commonMultiple_pos (r : Fin 4 → ℕ) (hpos : ∀ i, 0 < r i) :
    0 < commonMultiple r := by
  exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hpos i).ne')

lemma curvature_pos (r : Fin 4 → ℕ) (hpos : ∀ i, 0 < r i) (i : Fin 4) :
    0 < curvature r i :=
  Nat.div_pos (Nat.le_of_dvd (commonMultiple_pos r hpos) (radius_dvd r i)) (hpos i)

lemma curvature_mul_radius (r : Fin 4 → ℕ) (i : Fin 4) :
    curvature r i * r i = commonMultiple r := Nat.div_mul_cancel (radius_dvd r i)

lemma curvature_primitive (r : Fin 4 → ℕ) (hpos : ∀ i, 0 < r i) :
    gcd4 (curvature r) = 1 := by
  let d := gcd4 (curvature r)
  have hd (i : Fin 4) : d ∣ curvature r i := gcd_dvd (mem_univ i)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (hd 0) (curvature_pos r hpos 0)
  have hdL : d ∣ commonMultiple r :=
    (hd 0).trans (Nat.div_dvd_of_dvd (radius_dvd r 0))
  have hsmaller : commonMultiple r ∣ commonMultiple r / d := by
    apply Finset.lcm_dvd
    intro i _
    apply (Nat.dvd_div_iff_mul_dvd hdL).mpr
    simpa only [Nat.mul_comm] using Nat.mul_dvd_of_dvd_div (radius_dvd r i) (hd i)
  have hLpos := commonMultiple_pos r hpos
  have hquotpos := Nat.div_pos (Nat.le_of_dvd hLpos hdL) hdpos
  have hle := Nat.le_of_dvd hquotpos hsmaller
  by_contra hne
  have htwo : 1 < d := by change d ≠ 1 at hne; omega
  have := Nat.div_lt_self hLpos htwo
  omega

lemma curvature_equation (r : Fin 4 → ℕ) (hpos : ∀ i, 0 < r i)
    (hdesc : sphereDescartes r) :
    (∑ i, curvature r i) ^ 2 = 3 * ∑ i, curvature r i ^ 2 := by
  have hc (i : Fin 4) : (curvature r i : ℚ) = commonMultiple r * (1 / r i : ℚ) := by
    rw [curvature, Nat.cast_div (radius_dvd r i) (by exact_mod_cast (hpos i).ne')]
    ring
  have heq : (∑ i, (curvature r i : ℚ)) ^ 2 =
      3 * ∑ i, (curvature r i : ℚ) ^ 2 := by
    simp_rw [hc, mul_pow]
    rw [← mul_sum, ← mul_sum, mul_pow]
    rw [sphereDescartes] at hdesc
    rw [hdesc]
    ring
  exact_mod_cast heq

private lemma exists_three_unit (b : Fin 4 → ℕ) (hprim : gcd4 b = 1) :
    ∃ i, ¬3 ∣ b i := by
  by_contra! hall
  have hd : 3 ∣ gcd4 b := Finset.dvd_gcd fun i _ => hall i
  rw [hprim] at hd
  norm_num at hd

private lemma curvature_unit_count (b : Fin 4 → ℕ) (hprim : gcd4 b = 1)
    (heq : (∑ i, b i) ^ 2 = 3 * ∑ i, b i ^ 2) :
    (univ.filter fun i => ¬3 ∣ b i).card = 3 := by
  have hsum : 3 ∣ ∑ i, b i :=
    (show Nat.Prime 3 by decide).dvd_of_dvd_pow ⟨∑ i, b i ^ 2, heq⟩
  obtain ⟨k, hk⟩ := hsum
  have hsquares : 3 ∣ ∑ i, b i ^ 2 := ⟨k ^ 2, by nlinarith [heq]⟩
  have hs : (∑ i, (b i : ZMod 3) ^ 2) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ i, b i ^ 2) 3).mpr hsquares
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hc : ((univ.filter fun i => ¬3 ∣ b i).card : ZMod 3) = 0 := by
    rw [← Finset.sum_boole]
    convert hs using 1
    apply sum_congr rfl
    intro i _
    simpa only [Nat.reduceSub, ne_eq, ZMod.natCast_eq_zero_iff] using
      (ZMod.pow_card_sub_one (b i : ZMod 3)).symm
  have hd := (ZMod.natCast_eq_zero_iff _ 3).mp hc
  have hle : (univ.filter fun i => ¬3 ∣ b i).card ≤ 4 :=
    (card_filter_le _ _).trans (by simp)
  obtain ⟨i, hi⟩ := exists_three_unit b hprim
  have hpos : 0 < (univ.filter fun i => ¬3 ∣ b i).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  omega

/-- In a positive primitive spherical Descartes quadruple, exactly three radii have
the same positive 3-adic order, and the remaining radius has order zero. -/
theorem primitive_sphere_radii_v3 (r : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < r i) (hprim : gcd4 r = 1) (hdesc : sphereDescartes r) :
    ∃ e : ℕ, 0 < e
      ∧ (univ.filter (fun i => padicValNat 3 (r i) = e)).card = 3
      ∧ ∀ i, padicValNat 3 (r i) = 0 ∨ padicValNat 3 (r i) = e := by
  let e := padicValNat 3 (commonMultiple r)
  have hval (i : Fin 4) : padicValNat 3 (curvature r i) + padicValNat 3 (r i) = e := by
    rw [← padicValNat.mul (curvature_pos r hpos i).ne' (hpos i).ne',
      curvature_mul_radius]
  have hunit (i : Fin 4) : ¬3 ∣ curvature r i ↔ padicValNat 3 (r i) = e := by
    rw [dvd_iff_padicValNat_ne_zero (curvature_pos r hpos i).ne', not_not]
    have := hval i
    omega
  have hcount : (univ.filter fun i => padicValNat 3 (r i) = e).card = 3 := by
    have hc := curvature_unit_count (curvature r) (curvature_primitive r hpos)
      (curvature_equation r hpos hdesc)
    simpa only [hunit] using hc
  have he : 0 < e := by
    by_contra h
    have he0 : e = 0 := by omega
    have hall (i : Fin 4) : padicValNat 3 (r i) = e := by
      have := hval i
      omega
    have hfilter : (univ.filter fun i => padicValNat 3 (r i) = e) = univ :=
      filter_eq_self.mpr fun i _ => hall i
    rw [hfilter] at hcount
    norm_num at hcount
  have hother : (univ.filter fun i => ¬padicValNat 3 (r i) = e).card = 1 := by
    have h := card_filter_add_card_filter_not (s := univ)
      (fun i => padicValNat 3 (r i) = e)
    simp only [hcount, card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨j, hj⟩ := card_eq_one.mp hother
  have hindex (i : Fin 4) (hi : padicValNat 3 (r i) ≠ e) : i = j := by
    have hm : i ∈ univ.filter (fun i => ¬padicValNat 3 (r i) = e) :=
      mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [hj] at hm
    exact mem_singleton.mp hm
  obtain ⟨k, hk⟩ := exists_three_unit r hprim
  have hk0 := padicValNat.eq_zero_of_not_dvd hk
  have hkj : k = j := hindex k (by omega)
  refine ⟨e, he, hcount, fun i => ?_⟩
  by_cases hi : padicValNat 3 (r i) = e
  · exact Or.inr hi
  · have hik : i = k := (hindex i hi).trans hkj.symm
    exact Or.inl (hik ▸ hk0)

end D5.S3.Arith.Descartes.PrimitiveSphereRadii

end

section
/-! Shared divisibility at every positive prime-power threshold. -/


namespace D5.S3.Arith.Descartes.SplitPrimeSphereRadii

open Finset PrimitiveSphereRadii

private lemma other_curvature_unit (b : Fin 4 → ℕ) (hprim : gcd4 b = 1)
    (heq : (∑ i, b i) ^ 2 = 3 * ∑ i, b i ^ 2)
    (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (i : Fin 4) :
    ∃ j, j ≠ i ∧ ¬p ∣ b j := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra! hall
  have hunit : ¬p ∣ b i := by
    intro hi
    have hd : p ∣ gcd4 b := Finset.dvd_gcd fun j _ => by
      by_cases hji : j = i
      · simpa [hji] using hi
      · exact hall j hji
    rw [hprim] at hd
    exact hp.not_dvd_one hd
  have hz (j : Fin 4) (hji : j ≠ i) : (b j : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hall j hji)
  have hs : (∑ j, (b j : ZMod p)) = b i := by
    apply sum_eq_single i
    · intro j _ hji
      exact hz j hji
    · simp
  have hss : (∑ j, (b j : ZMod p) ^ 2) = (b i : ZMod p) ^ 2 := by
    apply sum_eq_single i
    · intro j _ hji
      rw [hz j hji, zero_pow (by decide)]
    · simp
  have he : (∑ j, (b j : ZMod p)) ^ 2 = 3 * ∑ j, (b j : ZMod p) ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) heq
    push_cast at h
    exact h
  rw [hs, hss] at he
  have hzero : (2 : ZMod p) * (b i : ZMod p) ^ 2 = 0 := by
    linear_combination -he
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have hbzero : (b i : ZMod p) = 0 := by
    exact sq_eq_zero_iff.mp (Or.resolve_left (mul_eq_zero.mp hzero) htwo)
  exact hunit ((ZMod.natCast_eq_zero_iff _ _).mp hbzero)

/-- Every positive split-prime power in one radius occurs in one or two other
coordinates, counting equal radii separately. -/
theorem result (r : Fin 4 → ℕ) (hpos : ∀ i, 0 < r i)
    (hprim : gcd4 r = 1) (hdesc : sphereDescartes r)
    (p : ℕ) (hp : p.Prime) (hsplit : p % 3 = 1)
    (k : ℕ) (hk : 0 < k) (i : Fin 4) (hi : p ^ k ∣ r i) :
    (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j).card = 1 ∨
    (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j).card = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by intro h; subst p; norm_num at hsplit
  obtain ⟨j, hji, hj⟩ := other_curvature_unit (curvature r)
    (curvature_primitive r hpos) (curvature_equation r hpos hdesc) p hp hodd i
  have hval (a : Fin 4) :
      padicValNat p (curvature r a) + padicValNat p (r a) =
        padicValNat p (commonMultiple r) := by
    rw [← padicValNat.mul (curvature_pos r hpos a).ne' (hpos a).ne',
      curvature_mul_radius]
  have hjval := padicValNat.eq_zero_of_not_dvd hj
  have hle : padicValNat p (r i) ≤ padicValNat p (r j) := by
    have := hval i
    have := hval j
    omega
  have hjk : p ^ k ∣ r j := (padicValNat_dvd_iff_le (hpos j).ne').mpr
    (((padicValNat_dvd_iff_le (hpos i).ne').mp hi).trans hle)
  let t := univ.filter fun a => p ^ k ∣ r a
  have hit : i ∈ t := mem_filter.mpr ⟨mem_univ i, hi⟩
  have hjt : j ∈ t := mem_filter.mpr ⟨mem_univ j, hjk⟩
  have hlow : 2 ≤ t.card := by
    have hsub : {i, j} ⊆ t := by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hit, hjt⟩
    have := card_le_card hsub
    simpa [hji, Ne.symm hji] using this
  have hnotall : ∃ a, ¬p ^ k ∣ r a := by
    by_contra! hall
    have hd : p ∣ gcd4 r := Finset.dvd_gcd fun a _ =>
      (dvd_pow_self p (by omega : k ≠ 0)).trans (hall a)
    rw [hprim] at hd
    exact hp.not_dvd_one hd
  obtain ⟨a, ha⟩ := hnotall
  have hupp : t.card < 4 := by
    have hstrict : t ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, by
      intro he
      have : a ∈ t := he.symm ▸ mem_univ a
      exact ha (mem_filter.mp this).2⟩
    simpa using card_lt_card hstrict
  have hcount : (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j).card = t.card - 1 := by
    have he : (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j) = t.erase i := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase, t]
    rw [he, card_erase_of_mem hit]
  omega

end D5.S3.Arith.Descartes.SplitPrimeSphereRadii

end


theorem OMA.solution : type_of% @OMA.S_oeis_a390148.main :=
  fun r hpos hprim hdesc p hp hsplit k hk i hi =>
    D5.S3.Arith.Descartes.SplitPrimeSphereRadii.result r hpos hprim hdesc p hp hsplit k hk i hi
