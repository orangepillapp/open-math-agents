import OMAStatements.S_mo_354736

-- Problem: MO 354736 bivector cross product in dimension 13 from the (13,4,1) difference set
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_354736.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO354736

open OMA.S_mo_354736
open scoped BigOperators

abbrev I := Fin 13

/-- The complementary ordered pair for each entry in row zero. -/
def offsets : I → I × I :=
  ![(0,0), (3,9), (12,8), (9,1), (7,5), (4,7), (10,11),
    (5,4), (2,12), (1,3), (11,6), (6,10), (8,2)]

def compPair (p : I × I) : I × I :=
  let uv := offsets (p.2 - p.1)
  (uv.1 + p.1, uv.2 + p.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem comp_twice : ∀ i j : I, compPair (compPair (i,j)) = (i,j) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem comp_swap : ∀ i j : I, compPair (j,i) = (compPair (i,j)).swap := by decide

def pairPerm : (I × I) ≃ (I × I) where
  toFun := compPair
  invFun := compPair
  left_inv := fun ⟨i,j⟩ => comp_twice i j
  right_inv := fun ⟨i,j⟩ => comp_twice i j

def minor (x y : Vectors 13) (p : I × I) : ℝ := x p.1 * y p.2 - x p.2 * y p.1

noncomputable def scale : ℝ := (Real.sqrt 2)⁻¹

theorem scale_sq : scale ^ 2 = (2 : ℝ)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by norm_num)]

noncomputable def entry (x y : Vectors 13) (i j : I) : ℝ :=
  scale * minor x y (compPair (i,j))

noncomputable def productMap : BilinearProduct 13 :=
  LinearMap.mk₂ ℝ (fun x y => (entry x y : Matrix I I ℝ))
    (by intro x z y; ext i j; change entry (x+z) y i j = entry x y i j + entry z y i j; simp [entry, minor]; ring)
    (by intro c x y; ext i j; change entry (c • x) y i j = c * entry x y i j; simp [entry, minor]; ring)
    (by intro x y z; ext i j; change entry x (y+z) i j = entry x y i j + entry x z i j; simp [entry, minor]; ring)
    (by intro c x y; ext i j; change entry x (c • y) i j = c * entry x y i j; simp [entry, minor]; ring)

theorem skew (x y : Vectors 13) : (productMap x y).transpose = -(productMap x y) := by
  ext i j
  change scale * minor x y (compPair (j,i)) = -(scale * minor x y (compPair (i,j)))
  rw [comp_swap]
  simp [minor]
  ring

theorem row_zero (x y : Vectors 13) :
    (∑ d : I, minor x y (offsets d) * x d) = 0 ∧
    (∑ d : I, minor x y (offsets d) * y d) = 0 := by
  constructor <;> simp [Fin.sum_univ_succ, minor, offsets] <;> ring

theorem contraction (x y z : Vectors 13)
    (hz : ∀ i : I, (∑ d : I, minor (fun k => x (k+i)) (fun k => y (k+i))
      (offsets d) * z (d+i)) = 0) : (productMap x y).mulVec z = 0 := by
  funext i
  change (∑ j : I, scale * minor x y (compPair (i,j)) * z j) = 0
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  suffices h : (∑ j : I, minor x y (compPair (i,j)) * z j) = 0 by rw [h, mul_zero]
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => minor x y (compPair (i,j)) * z j)]
  simpa [compPair, minor] using hz i

theorem minor_sum (x y : Vectors 13) :
    (∑ i, ∑ j, (minor x y (i,j))^2) =
      2 * (dotProduct x x * dotProduct y y - (dotProduct x y)^2) := by
  classical
  calc
    _ = ∑ i, ∑ j,
          ((x i * x i) * (y j * y j) + (y i * y i) * (x j * x j) -
            ((x i * y i) * (x j * y j) + (x i * y i) * (x j * y j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold minor
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, dotProduct]
      ring

theorem norm_identity (x y : Vectors 13) : frobeniusSquared (productMap x y) =
    dotProduct x x * dotProduct y y - (dotProduct x y)^2 := by
  have h := pairPerm.sum_comp (fun p => minor x y p ^ 2)
  simp only [Fintype.sum_prod_type] at h
  change (∑ i : I, ∑ j : I, (scale * minor x y (compPair (i,j)))^2) = _
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [show (∑ i : I, ∑ j : I, minor x y (compPair (i,j)) ^ 2) = _ from h,
    minor_sum, scale_sq]
  ring

end MO354736

theorem OMA.solution : type_of% @OMA.S_mo_354736.main := by
  refine ⟨13, by decide, MO354736.productMap, ?_⟩
  intro x y
  refine ⟨MO354736.skew x y, MO354736.contraction x y x ?_,
    MO354736.contraction x y y ?_, MO354736.norm_identity x y⟩
  · intro i
    exact (MO354736.row_zero (fun k => x (k+i)) (fun k => y (k+i))).1
  · intro i
    exact (MO354736.row_zero (fun k => x (k+i)) (fun k => y (k+i))).2
