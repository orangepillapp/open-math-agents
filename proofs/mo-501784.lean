import OMAStatements.S_mo_501784
import Mathlib

open OMA.S_mo_501784

/-- The triangular-lattice point `x + y ω` written in coordinates. -/
noncomputable def mo501784_pt (x y : ℤ) : ℂ := ⟨(x : ℝ) - (y : ℝ) / 2, (y : ℝ) * Real.sqrt 3 / 2⟩

def mo501784_X : Fin 5 → ℤ := ![0, 0, 1, 2, 2]
def mo501784_Y : Fin 5 → ℤ := ![0, 1, 1, 1, 2]

noncomputable def mo501784_f (i : Fin 5) : ℂ := mo501784_pt (mo501784_X i) (mo501784_Y i)

def mo501784_D (i j : Fin 5) : ℤ :=
  (mo501784_X i - mo501784_X j) ^ 2 - (mo501784_X i - mo501784_X j) * (mo501784_Y i - mo501784_Y j)
    + (mo501784_Y i - mo501784_Y j) ^ 2

lemma mo501784_sq (x y x' y' : ℤ) :
    dist (mo501784_pt x y) (mo501784_pt x' y') ^ 2 =
      (((x - x') ^ 2 - (x - x') * (y - y') + (y - y') ^ 2 : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [mo501784_pt, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination (((y : ℝ) - y') ^ 2 / 4) * h3

lemma mo501784_deq (k i j : Fin 5) :
    dist (mo501784_f k) (mo501784_f i) = dist (mo501784_f k) (mo501784_f j) ↔
      mo501784_D k i = mo501784_D k j := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg (two_ne_zero), mo501784_f, mo501784_f,
    mo501784_f, mo501784_sq, mo501784_sq, Int.cast_inj]
  rfl

lemma mo501784_comb : ∀ i j : Fin 5, i ≠ j →
    (Finset.univ.filter (fun k => mo501784_D k i = mo501784_D k j)).card = 1 := by
  decide

lemma mo501784_self : ∀ i j : Fin 5, mo501784_D i i = mo501784_D i j → i = j := by
  decide

lemma mo501784_inj : Function.Injective mo501784_f := by
  intro i j h
  apply mo501784_self
  rw [← mo501784_deq, h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501784.main) := by
  intro h
  set S : Finset ℂ := Finset.univ.image mo501784_f with hSdef
  have hcard : S.card = 5 := by
    rw [hSdef, Finset.card_image_of_injective _ mo501784_inj]
    rfl
  have hprop : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃! C, C ∈ S ∧ dist C A = dist C B := by
    intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB
    have hij : i ≠ j := fun e => hAB (e ▸ rfl)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (mo501784_comb i j hij)
    have hkmem : k ∈ Finset.univ.filter (fun k => mo501784_D k i = mo501784_D k j) := by
      rw [hk]; exact Finset.mem_singleton_self k
    refine ⟨mo501784_f k, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩, ?_⟩
    · exact (mo501784_deq k i j).mpr (Finset.mem_filter.mp hkmem).2
    · rintro y ⟨hy, hyd⟩
      obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hy
      have : k' ∈ Finset.univ.filter (fun k => mo501784_D k i = mo501784_D k j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mo501784_deq k' i j).mp hyd⟩
      rw [hk, Finset.mem_singleton] at this
      rw [this]
  obtain ⟨-, c, r, hr, θ, hS⟩ := h S (by rw [hcard]; norm_num) hprop
  have hdist : ∀ m : Fin 5, ‖mo501784_f m - c‖ = r := by
    intro m
    have hm : mo501784_f m ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ m)
    rw [hS] at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    rw [← hk, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hsq : ∀ m : Fin 5, ((mo501784_f m).re - c.re) ^ 2 + ((mo501784_f m).im - c.im) ^ 2 = r ^ 2 := by
    intro m
    rw [← hdist m, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have h1 := hsq 1
  have h2 := hsq 2
  have h3 := hsq 3
  rw [show mo501784_f 1 = mo501784_pt 0 1 from rfl] at h1
  rw [show mo501784_f 2 = mo501784_pt 1 1 from rfl] at h2
  rw [show mo501784_f 3 = mo501784_pt 2 1 from rfl] at h3
  simp only [mo501784_pt] at h1 h2 h3
  push_cast at h1 h2 h3
  nlinarith
