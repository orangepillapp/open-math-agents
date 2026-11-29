import OMAStatements.S_mo_417741
import Mathlib

open OMA.S_mo_417741

lemma mo417741_key (G : Type) [Group G] (g : G) (hg : g ^ 2 = 1) (a b : ZMod 2) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  fin_cases a <;> fin_cases b
  · show g ^ 0 = g ^ 0 * g ^ 0
    simp
  · show g ^ 1 = g ^ 0 * g ^ 1
    simp
  · show g ^ 1 = g ^ 1 * g ^ 0
    simp
  · show g ^ 0 = g ^ 1 * g ^ 1
    rw [← pow_add, hg, pow_zero]

/-- Homomorphisms from the group of order two are its elements of order dividing two. -/
def mo417741_homEquiv (G : Type) [Group G] :
    (Multiplicative (ZMod 2) →* G) ≃ {g : G // g ^ 2 = 1} where
  toFun φ := ⟨φ (Multiplicative.ofAdd 1), by
    rw [← map_pow]
    have : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    rw [this, map_one]⟩
  invFun g :=
    { toFun := fun x => g.1 ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul]
        exact mo417741_key G g.1 g.2 _ _ }
  left_inv φ := by
    ext x
    show φ (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd x).val = φ x
    induction x using Multiplicative.rec with
    | ofAdd a =>
      fin_cases a
      · show φ (Multiplicative.ofAdd 1) ^ 0 = φ (Multiplicative.ofAdd 0)
        rw [pow_zero, ofAdd_zero, map_one]
      · show φ (Multiplicative.ofAdd 1) ^ 1 = φ (Multiplicative.ofAdd 1)
        rw [pow_one]
  right_inv g := by
    apply Subtype.ext
    show g.1 ^ (1 : ZMod 2).val = g.1
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- Elements of order dividing two in `GL_1(F)` are the scalars with square one. -/
def mo417741_glEquiv (F : Type) [Field F] :
    {g : GL (Fin 1) F // g ^ 2 = 1} ≃ {a : F // a ^ 2 = 1} where
  toFun g := ⟨(g.1 : Matrix (Fin 1) (Fin 1) F) 0 0, by
    have h := congrArg (fun u : GL (Fin 1) F => (u : Matrix (Fin 1) (Fin 1) F) 0 0) g.2
    simp only [pow_two, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Units.val_one,
      Matrix.one_apply_eq] at h
    rw [pow_two]; exact h⟩
  invFun a :=
    ⟨⟨Matrix.diagonal (fun _ => a.1), Matrix.diagonal (fun _ => a.1),
      by rw [Matrix.diagonal_mul_diagonal, ← pow_two, a.2, Matrix.diagonal_one],
      by rw [Matrix.diagonal_mul_diagonal, ← pow_two, a.2, Matrix.diagonal_one]⟩, by
      apply Units.ext
      simp only [pow_two, Units.val_mul, Units.val_one]
      rw [Matrix.diagonal_mul_diagonal, ← pow_two, a.2, Matrix.diagonal_one]⟩
  left_inv g := by
    apply Subtype.ext; apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    simp
  right_inv a := by
    apply Subtype.ext
    simp

lemma mo417741_card (F : Type) [Field F] :
    Nat.card (Multiplicative (ZMod 2) →* GL (Fin 1) F) = ({1, -1} : Set F).ncard := by
  rw [Nat.card_congr ((mo417741_homEquiv _).trans (mo417741_glEquiv F)),
    ← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact sq_eq_one_iff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417741.main) := by
  intro h
  obtain ⟨P, hP⟩ := h (Multiplicative (ZMod 2)) 1 one_pos
  -- odd primes
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → P.eval (p : ℚ) = 2 := by
    intro p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have e := hP p 1 one_pos
    rw [pow_one, mo417741_card] at e
    have hne : (1 : GaloisField p 1) ≠ -1 := by
      intro e1
      have h2 : ((2 : ℕ) : GaloisField p 1) = 0 := by
        push_cast
        linear_combination e1
      rw [CharP.cast_eq_zero_iff (GaloisField p 1) p] at h2
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact hp2 this
    rw [Set.ncard_pair hne] at e
    rw [← e]; norm_num
  have hroot : P - Polynomial.C 2 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((Nat.cast : ℕ → ℚ) '' ({p : ℕ | p.Prime} \ {2})).Infinite :=
      (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).image
        (Nat.cast_injective.injOn)
    apply hinf.mono
    rintro x ⟨p, ⟨hp, hp2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    rw [hodd p hp hp2]; ring
  have hP2 : P = Polynomial.C 2 := sub_eq_zero.mp hroot
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e := hP 2 1 one_pos
  rw [pow_one, mo417741_card, hP2, Polynomial.eval_C] at e
  have hm : (-1 : GaloisField 2 1) = 1 := by
    have h2 : ((2 : ℕ) : GaloisField 2 1) = 0 := CharP.cast_eq_zero _ 2
    push_cast at h2
    linear_combination (-1 : GaloisField 2 1) * h2
  rw [hm, Set.pair_eq_singleton, Set.ncard_singleton] at e
  norm_num at e
