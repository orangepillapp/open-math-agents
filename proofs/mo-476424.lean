import OMAStatements.S_mo_476424
import Mathlib

-- Problem mo-476424: no bisymmetric Hadamard matrix of order 2; one of every order 4^a * 36^b.
-- Upstream: statements/mo-476424.lean (declaration OMA.S_mo_476424.main)
--
-- Order 2: symmetry about both diagonals forces H = [[x, y], [y, x]], whose rows have inner
-- product 2xy, which is not 0 for entries in {1, -1}.
-- Order 4: J - 2I. Order 36 (from the MathOverflow answer): index the cells of the cyclic Latin
-- square L(r, c) = r + c (mod 6) by 0..35 and put 1 where two distinct cells share a row, a
-- column or a symbol, and -1 elsewhere (including the diagonal). The labelling below sends index
-- 35 - t to the cell (r + 3, c + 3) of the cell (r, c) of t, which preserves all three relations,
-- so the matrix is also symmetric about the anti-diagonal. Both base cases are checked by the
-- kernel. The Kronecker product of two bisymmetric Hadamard matrices (indexed through
-- finProdFinEquiv) is again one, which gives all orders 4^a * 36^b by induction.

namespace OMA.P_mo_476424

open OMA.S_mo_476424

/-- Bisymmetric Hadamard matrices of order `n` exist. -/
def P (n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard n H ∧ IsBisymmetric n H

theorem not_two : ¬ P 2 := by
  rintro ⟨H, ⟨hpm, horth⟩, hsym, hanti⟩
  have e1 : H 0 0 = H 1 1 := hanti 0 0
  have e2 : H 1 0 = H 0 1 := hsym 1 0
  have h := congrFun (congrFun horth 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply] at h
  norm_num at h
  rw [← e1, e2] at h
  rcases hpm 0 0 with h0 | h0 <;> rcases hpm 0 1 with h1 | h1 <;> rw [h0, h1] at h <;> norm_num at h

/-- Order 4: `J - 2 I`. -/
def H4 : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if i = j then -1 else 1

theorem p4 : P 4 := by
  refine ⟨H4, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; unfold H4; split_ifs <;> simp
  · unfold H4; decide +kernel
  · intro i j; unfold H4; simp [eq_comm]
  · intro i j; unfold H4; simp [Fin.rev_inj, eq_comm]

/-- Relabelling of `0..5` with `f (5 - x) = f x + 3 (mod 6)`. -/
def f (x : ℕ) : ℕ := if x < 3 then x else 8 - x

/-- Two distinct cells of the Latin square share a row, a column or a symbol. -/
def adj (i j : Fin 36) : Bool :=
  i ≠ j && (i.val / 6 == j.val / 6 || i.val % 6 == j.val % 6 ||
    (f (i.val / 6) + f (i.val % 6)) % 6 == (f (j.val / 6) + f (j.val % 6)) % 6)

def H36 : Matrix (Fin 36) (Fin 36) ℤ := fun i j => if adj i j then 1 else -1

theorem orth36 : H36 * H36.transpose = (36 : ℤ) • (1 : Matrix (Fin 36) (Fin 36) ℤ) := by
  decide +kernel

theorem symm36 : H36.transpose = H36 := by decide +kernel

theorem anti36 : H36.transpose.submatrix Fin.rev Fin.rev = H36 := by decide +kernel

theorem p36 : P 36 := by
  refine ⟨H36, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j; unfold H36; split_ifs <;> simp
  · exact_mod_cast orth36
  · intro i j; exact congrFun (congrFun symm36 j) i
  · intro i j; exact (congrFun (congrFun anti36 i) j).symm

theorem p1 : P 1 := by
  refine ⟨fun _ _ => 1, ⟨fun _ _ => Or.inl rfl, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  decide +kernel

theorem rev_fp {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.rev (finProdFinEquiv (a, b)) = finProdFinEquiv (Fin.rev a, Fin.rev b) := by
  apply Fin.ext
  simp only [Fin.val_rev, finProdFinEquiv_apply_val]
  have ha := a.isLt
  have hb := b.isLt
  generalize (a : ℕ) = x at *
  generalize (b : ℕ) = y at *
  obtain ⟨a', rfl⟩ : ∃ a', m = x + 1 + a' := ⟨m - (x + 1), by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', n = y + 1 + b' := ⟨n - (y + 1), by omega⟩
  have h1 : y + 1 + b' - (y + 1) = b' := by omega
  have h2 : x + 1 + a' - (x + 1) = a' := by omega
  rw [h1, h2]
  apply Nat.sub_eq_of_eq_add
  ring

theorem rev_e {m n : ℕ} (i : Fin (m * n)) :
    finProdFinEquiv.symm (Fin.rev i) =
      (Fin.rev (finProdFinEquiv.symm i).1, Fin.rev (finProdFinEquiv.symm i).2) := by
  rw [Equiv.symm_apply_eq]
  conv_lhs => rw [← Equiv.apply_symm_apply finProdFinEquiv i]
  exact rev_fp _ _

theorem pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

open scoped Kronecker in
theorem p_mul {m n : ℕ} (hm : P m) (hn : P n) : P (m * n) := by
  obtain ⟨A, ⟨hApm, hAo⟩, hAs, hAa⟩ := hm
  obtain ⟨B, ⟨hBpm, hBo⟩, hBs, hBa⟩ := hn
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨(A ⊗ₖ B).submatrix e e, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact pm_mul (hApm _ _) (hBpm _ _)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, hAo, hBo, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff,
      smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · intro i j
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [hAs, hBs]
  · intro i j
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [show e (Fin.rev j) = _ from rev_e j, show e (Fin.rev i) = _ from rev_e i]
    exact congrArg₂ (· * ·) (hAa _ _) (hBa _ _)

theorem p_all (a b : ℕ) : P (4 ^ a * 36 ^ b) := by
  induction a with
  | zero =>
    induction b with
    | zero => simpa using p1
    | succ b ih =>
      have h : 4 ^ 0 * 36 ^ (b + 1) = 4 ^ 0 * 36 ^ b * 36 := by ring
      rw [h]; exact p_mul ih p36
  | succ a ih =>
    have h : 4 ^ (a + 1) * 36 ^ b = 4 * (4 ^ a * 36 ^ b) := by ring
    rw [h]; exact p_mul p4 ih

end OMA.P_mo_476424

theorem OMA.solution : type_of% @OMA.S_mo_476424.main :=
  ⟨OMA.P_mo_476424.not_two, OMA.P_mo_476424.p_all⟩
