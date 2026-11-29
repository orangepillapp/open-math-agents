import OMAStatements.S_mo_510479
import Mathlib

-- Disproof for MathOverflow question 510479: the hypotheses only ask G to act by additive maps,
-- so any proper (non-associative) semifield with an elementary abelian additive group of order
-- 2^4 is a counterexample. We take the additive group V of bit vectors of length 4 (addition is
-- xor), a 16-element semifield multiplication on it obtained from a 4-dimensional spread set of
-- invertible 4 by 4 matrices over GF(2) containing the identity (found by computer search), with
-- identity element 1, and the cyclic group of order 15 acting by powers of multiplication by a
-- primitive element of GF(16) = GF(2)[t]/(t^4 + t + 1), a Singer cycle. The semifield is not
-- associative: (2 ∘ 2) ∘ 4 = 14 but 2 ∘ (2 ∘ 4) = 13.

namespace OMA.P_mo_510479

open OMA.S_mo_510479

/-- Bit vectors of length four. -/
def V : Type := Fin 16

instance : DecidableEq V := inferInstanceAs (DecidableEq (Fin 16))
instance : Fintype V := inferInstanceAs (Fintype (Fin 16))

/-- Addition of bit vectors is xor. -/
def vadd (a b : V) : V := Fin.ofNat 16 ((a : Fin 16).val ^^^ (b : Fin 16).val)

def vzero : V := (0 : Fin 16)

theorem vadd_assoc : ∀ a b c : V, vadd (vadd a b) c = vadd a (vadd b c) := by decide +kernel
theorem vzero_add : ∀ a : V, vadd vzero a = a := by decide +kernel
theorem vadd_zero : ∀ a : V, vadd a vzero = a := by decide +kernel
theorem vadd_self : ∀ a : V, vadd a a = vzero := by decide +kernel
theorem vadd_comm : ∀ a b : V, vadd a b = vadd b a := by decide +kernel

instance : Zero V := ⟨vzero⟩
instance : Add V := ⟨vadd⟩
instance : Neg V := ⟨id⟩

instance : AddCommGroup V where
  add_assoc := vadd_assoc
  zero_add := vzero_add
  add_zero := vadd_zero
  neg_add_cancel := vadd_self
  add_comm := vadd_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The multiplication table of the semifield. -/
def tab : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [0, 2, 3, 1, 10, 8, 9, 11, 14, 12, 13, 15, 4, 6, 7, 5],
   [0, 3, 1, 2, 14, 13, 15, 12, 6, 5, 7, 4, 8, 11, 9, 10],
   [0, 4, 13, 9, 6, 2, 11, 15, 3, 7, 14, 10, 5, 1, 8, 12],
   [0, 5, 15, 10, 2, 7, 13, 8, 11, 14, 4, 1, 9, 12, 6, 3],
   [0, 6, 14, 8, 12, 10, 2, 4, 13, 11, 3, 5, 1, 7, 15, 9],
   [0, 7, 12, 11, 8, 15, 4, 3, 5, 2, 9, 14, 13, 10, 1, 6],
   [0, 8, 6, 14, 3, 11, 5, 13, 9, 1, 15, 7, 10, 2, 12, 4],
   [0, 9, 4, 13, 7, 14, 3, 10, 1, 8, 5, 12, 6, 15, 2, 11],
   [0, 10, 5, 15, 9, 3, 12, 6, 7, 13, 2, 8, 14, 4, 11, 1],
   [0, 11, 7, 12, 13, 6, 10, 1, 15, 4, 8, 3, 2, 9, 5, 14],
   [0, 12, 11, 7, 5, 9, 14, 2, 10, 6, 1, 13, 15, 3, 4, 8],
   [0, 13, 9, 4, 1, 12, 8, 5, 2, 15, 11, 6, 3, 14, 10, 7],
   [0, 14, 8, 6, 15, 1, 7, 9, 4, 10, 12, 2, 11, 5, 3, 13],
   [0, 15, 10, 5, 11, 4, 1, 14, 12, 3, 6, 9, 7, 8, 13, 2]]

def smul' (a b : V) : V :=
  Fin.ofNat 16 ((tab.getD (a : Fin 16).val []).getD (b : Fin 16).val 0)

def vone : V := (1 : Fin 16)

theorem smul'_left_distrib : ∀ x y z : V, smul' x (vadd y z) = vadd (smul' x y) (smul' x z) := by
  decide +kernel
theorem smul'_right_distrib : ∀ x y z : V, smul' (vadd x y) z = vadd (smul' x z) (smul' y z) := by
  decide +kernel
theorem smul'_ne_zero : ∀ x y : V, smul' x y = vzero → x = vzero ∨ y = vzero := by decide +kernel
theorem smul'_one : ∀ x : V, smul' x vone = x := by decide +kernel
theorem one_smul' : ∀ x : V, smul' vone x = x := by decide +kernel

/-- The proper semifield of order 16. -/
def S : SemifieldMul V where
  mul := smul'
  one := vone
  left_distrib := smul'_left_distrib
  right_distrib := smul'_right_distrib
  eq_zero_or_eq_zero := smul'_ne_zero
  mul_one := smul'_one
  one_mul := one_smul'

/-- Multiplication by the class of `t` in `GF(2)[t]/(t^4 + t + 1)`. -/
def sing (x : V) : V :=
  if 8 ≤ (x : Fin 16).val then Fin.ofNat 16 ((2 * (x : Fin 16).val) ^^^ 19)
  else Fin.ofNat 16 (2 * (x : Fin 16).val)

theorem sing_add : ∀ x y : V, sing (vadd x y) = vadd (sing x) (sing y) := by decide +kernel

theorem sing_iter_add (n : ℕ) (x y : V) :
    sing^[n] (vadd x y) = vadd (sing^[n] x) (sing^[n] y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, sing_add, ih]

/-- `sing` has order 15. -/
theorem sing_iter_mod : ∀ a b : Fin 15, ∀ x : V,
    sing^[(a.val + b.val) % 15] x = sing^[a.val] (sing^[b.val] x) := by decide +kernel

abbrev G : Type := Multiplicative (ZMod 15)

instance : MulAction G V where
  smul g x := sing^[(Multiplicative.toAdd g).val] x
  one_smul x := rfl
  mul_smul g h x := by
    show sing^[(Multiplicative.toAdd g + Multiplicative.toAdd h).val] x =
      sing^[(Multiplicative.toAdd g).val] (sing^[(Multiplicative.toAdd h).val] x)
    rw [ZMod.val_add]
    exact sing_iter_mod (Multiplicative.toAdd g) (Multiplicative.toAdd h) x

theorem act_add (g : G) (x y : V) : g • (x + y) = g • x + g • y :=
  sing_iter_add _ x y

theorem transitive_aux : ∀ x y : V, x ≠ vzero → y ≠ vzero → ∃ k : Fin 15, sing^[k.val] x = y := by
  decide +kernel

theorem transitive (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : G, g • x = y := by
  obtain ⟨k, hk⟩ := transitive_aux x y hx hy
  exact ⟨Multiplicative.ofAdd (k : ZMod 15), hk⟩

theorem card_eq : Fintype.card V = Fintype.card G + 1 := by
  rw [Fintype.card_multiplicative, ZMod.card]
  rfl

theorem not_assoc : smul' (smul' (2 : Fin 16) (2 : Fin 16)) (4 : Fin 16) ≠
    smul' (2 : Fin 16) (smul' (2 : Fin 16) (4 : Fin 16)) := by decide +kernel

theorem disproof_core : ¬ (type_of% @OMA.S_mo_510479.main) := by
  intro h
  have := (h V S G card_eq act_add transitive).1 (2 : Fin 16) (2 : Fin 16) (4 : Fin 16)
  exact not_assoc this

end OMA.P_mo_510479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510479.main) :=
  OMA.P_mo_510479.disproof_core
