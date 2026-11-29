import OMAStatements.S_mo_364781
import Mathlib

-- Problem: Given a chain of commuting matrices over the complex numbers, can we build one over
-- the real numbers? (MathOverflow 364781)
-- Upstream: statements/mo-364781.lean (declaration OMA.S_mo_364781.main)
-- Credit: @marcusbuffett
-- Refutation: the answer on the source page (December 2020) points to Example 4.14 of
-- M. Elyze, A. Guterman, R. Morrison, K. Sivic, Higher-distance commuting varieties,
-- arXiv:1811.09553. The real 3 x 3 matrices A and B below admit the complex chain
-- A ~ X ~ Y ~ B. Over the reals, every matrix commuting with A has the shape
-- [[a, b, 0], [-b, a, 0], [0, 0, c]], every matrix commuting with B has the shape
-- [[u, v, w], [-v, u, -v], [0, 0, u - w]], and such a pair commutes only if
-- (a - c) w = b v and b w + (a - c) v = 0. The determinant b^2 + (a - c)^2 of that system is
-- positive for a non-scalar real first link, so v = w = 0 and the second link is scalar.

namespace OMA.P364781

open OMA.S_mo_364781 Matrix

/-- The real matrix `A` of Example 4.14 of the cited paper. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- The real matrix `B` of Example 4.14 of the cited paper. -/
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 1; 0, 0, 0]

/-- The complex link commuting with `A`. -/
def X : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, Complex.I]

/-- The complex link commuting with `B`. -/
def Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, Complex.I; -1, 0, -1; 0, 0, -Complex.I]

theorem complex_chain : NonScalar X ∧ NonScalar Y ∧
    A.map ((↑) : ℝ → ℂ) * X = X * A.map ((↑) : ℝ → ℂ) ∧ X * Y = Y * X ∧
    B.map ((↑) : ℝ → ℂ) * Y = Y * B.map ((↑) : ℝ → ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c h
    have h01 := congrFun (congrFun h 0) 1
    simp [X] at h01
  · intro c h
    have h01 := congrFun (congrFun h 0) 1
    simp [Y] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Y, Matrix.mul_apply, Fin.sum_univ_three]

theorem no_real_chain (P Q : Matrix (Fin 3) (Fin 3) ℝ) (hP : NonScalar P) (hQ : NonScalar Q)
    (h1 : A * P = P * A) (h2 : P * Q = Q * P) (h3 : B * Q = Q * B) : False := by
  have e1 : ∀ i j, (A * P) i j = (P * A) i j := fun i j => congrFun (congrFun h1 i) j
  have e2 : ∀ i j, (P * Q) i j = (Q * P) i j := fun i j => congrFun (congrFun h2 i) j
  have e3 : ∀ i j, (B * Q) i j = (Q * B) i j := fun i j => congrFun (congrFun h3 i) j
  have a00 := e1 0 0
  have a01 := e1 0 1
  have a02 := e1 0 2
  have a12 := e1 1 2
  have a20 := e1 2 0
  have a21 := e1 2 1
  have b00 := e3 0 0
  have b01 := e3 0 1
  have b02 := e3 0 2
  have b10 := e3 1 0
  have b12 := e3 1 2
  have b20 := e3 2 0
  have b21 := e3 2 1
  have c02 := e2 0 2
  have c12 := e2 1 2
  simp [A, Matrix.mul_apply, Fin.sum_univ_three] at a00 a01 a02 a12 a20 a21
  simp [B, Matrix.mul_apply, Fin.sum_univ_three] at b00 b01 b02 b10 b12 b20 b21
  simp [Matrix.mul_apply, Fin.sum_univ_three] at c02 c12
  have q12 : Q 1 2 = -Q 0 1 := by linarith
  rw [a12, a02, q12] at c02
  rw [a00, a01, a02, a12, q12] at c12
  have k1 : (P 0 0 - P 2 2) * Q 0 2 = P 0 1 * Q 0 1 := by
    linear_combination c02
  have k2 : P 0 1 * Q 0 2 + (P 0 0 - P 2 2) * Q 0 1 = 0 := by
    linear_combination (-1 : ℝ) * c12
  by_cases hs : P 0 1 = 0 ∧ P 0 0 = P 2 2
  · apply hP (P 0 0)
    obtain ⟨hs1, hs2⟩ := hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have hpos : 0 < P 0 1 ^ 2 + (P 0 0 - P 2 2) ^ 2 := by
      by_contra hn
      apply hs
      constructor <;> nlinarith [sq_nonneg (P 0 1), sq_nonneg (P 0 0 - P 2 2)]
    have hw : (P 0 1 ^ 2 + (P 0 0 - P 2 2) ^ 2) * Q 0 2 = 0 := by
      linear_combination (P 0 0 - P 2 2) * k1 + P 0 1 * k2
    have hv : (P 0 1 ^ 2 + (P 0 0 - P 2 2) ^ 2) * Q 0 1 = 0 := by
      linear_combination -(P 0 1) * k1 + (P 0 0 - P 2 2) * k2
    have hw' : Q 0 2 = 0 := (mul_eq_zero.mp hw).resolve_left hpos.ne'
    have hv' : Q 0 1 = 0 := (mul_eq_zero.mp hv).resolve_left hpos.ne'
    apply hQ (Q 0 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

end OMA.P364781

open OMA.P364781 OMA.S_mo_364781 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364781.main) := by
  intro h
  obtain ⟨P, Q, hP, hQ, h1, h2, h3⟩ := h 3 A B ⟨X, Y, complex_chain⟩
  exact no_real_chain P Q hP hQ h1 h2 h3
