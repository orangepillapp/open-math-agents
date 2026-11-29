import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3.H1

Avoid the finite set of slopes `(q 0 - p 0) / (p 1 - q 1)` over `S × S` in `ℝ`.

Credit: @DPS0340
-/

namespace Proof45874R3H1

open EuclideanGeometry
open scoped Classical

private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem h1 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H1 := exists_good_shear

end Proof45874R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H1 :=
  Proof45874R3H1.h1
