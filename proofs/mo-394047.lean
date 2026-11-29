import OMAStatements.S_mo_394047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394047.main := by
  intro X _ _
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  let g (x z : X) := dist x z - (dist a z + dist b z)/2
  have bound (x z : X) : ‖g x z‖ ≤ dist x a + dist x b := by
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨l₁,u₁⟩ := abs_le.mp (abs_dist_sub_le x a z)
    obtain ⟨l₂,u₂⟩ := abs_le.mp (abs_dist_sub_le x b z)
    dsimp [g]
    constructor <;> linarith [dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)]
  let f (x : X) : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (g x)
    (by dsimp [g]; fun_prop) (dist x a + dist x b) (bound x)
  have hval (x z : X) : f x z = g x z := rfl
  refine ⟨BoundedContinuousFunction X ℝ, inferInstance, inferInstance, f, Isometry.of_dist_eq ?_, ?_, ?_⟩
  · intro x y
    apply le_antisymm
    · apply (BoundedContinuousFunction.dist_le dist_nonneg).2
      intro z
      simpa [hval, g, Real.dist_eq] using abs_dist_sub_le x y z
    · have hh := BoundedContinuousFunction.dist_coe_le_dist (f := f x) (g := f y) y
      simpa [hval, g, Real.dist_eq] using hh
  · rintro ⟨x,hx⟩
    have hh := congrArg (fun v : BoundedContinuousFunction X ℝ => v x) hx
    change dist x x - (dist a x + dist b x)/2 = 0 at hh
    rw [dist_self] at hh
    have ht := dist_triangle a x b
    rw [dist_comm x b] at ht
    linarith [dist_pos.mpr hab]
  · intro h
    have hsum : f a + f b = 0 := by
      ext z
      change g a z + g b z = 0
      dsimp [g]
      ring
    have hh := linearIndependent_iff'.mp h {a,b} (fun _ => (1 : ℝ))
      (by simpa [hab] using hsum) a (by simp)
    exact one_ne_zero hh
