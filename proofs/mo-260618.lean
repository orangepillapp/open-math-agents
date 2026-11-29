import OMAStatements.S_mo_260618
import Mathlib

open OMA.S_mo_260618

namespace Mo260618Proof

theorem main :
    ∀ A : Set ℤ,
      (∃ q : ℕ, 0 < q ∧ ∀ lower : ℕ, ∃ N ≥ lower, N ≤ q * initialCount A N) →
      ∀ n : ℕ, ∃ b : ℤ, b ≠ 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ x ∈ A, ∃ y ∈ A, x - y = (k : ℤ) * b := by
  classical
  intro A ⟨q, _, hDensity⟩ n
  let B : ℕ := (n + 2) * q
  obtain ⟨N, hN, hDense⟩ := hDensity (q * B ^ n + 1)
  let s : Finset (Fin N) := Finset.univ.filter fun j => (j.val : ℤ) + 1 ∈ A
  have hDense' : N ≤ q * s.card := by simpa [initialCount, s] using hDense
  have hCard : B ^ n < s.card := by
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Nat.lt_of_succ_le hN) hDense')
  have hPos : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) hCard
  have hBound : (n + 2) * N ≤ B * s.card := by
    simpa only [B, Nat.mul_assoc] using Nat.mul_le_mul_left (n + 2) hDense'
  have hSize : ((n + 2) * N) ^ n < s.card ^ (n + 1) := by
    calc
      _ ≤ (B * s.card) ^ n := Nat.pow_le_pow_left hBound _
      _ = B ^ n * s.card ^ n := mul_pow _ _ _
      _ < s.card * s.card ^ n := Nat.mul_lt_mul_of_pos_right hCard (pow_pos hPos _)
      _ = _ := by rw [pow_succ, Nat.mul_comm]
  let label (x : Fin (n + 1) → s) (i : Fin n) : Fin ((n + 2) * N) :=
    ⟨(x i.succ).val.val + (i.val + 2) * (N - (x 0).val.val), by
      have hIndex : i.val + 2 ≤ n + 1 := by omega
      have hMul := Nat.mul_le_mul hIndex (Nat.sub_le N (x 0).val.val)
      calc
        _ < N + (n + 1) * N := Nat.add_lt_add_of_lt_of_le (x i.succ).val.isLt hMul
        _ = _ := by ring⟩
  have hCardTypes : Fintype.card (Fin n → Fin ((n + 2) * N)) <
      Fintype.card (Fin (n + 1) → s) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hSize
  obtain ⟨x, y, hLabels, hXY⟩ := Function.not_injective_iff.mp
    (Fintype.not_injective_of_card_lt label hCardTypes)
  have hLabel (i : Fin n) :
      (x i.succ).val.val + (i.val + 2) * (N - (x 0).val.val) =
        (y i.succ).val.val + (i.val + 2) * (N - (y 0).val.val) :=
    congrArg (fun w : Fin n → Fin ((n + 2) * N) => (w i).val) hLabels
  have hZero : x 0 ≠ y 0 := by
    intro h
    apply hXY
    funext j
    refine Fin.cases h (fun i => ?_) j
    apply Subtype.ext
    apply Fin.ext
    have hi := hLabel i
    rw [h] at hi
    exact Nat.add_right_cancel hi
  have hMem (a : s) : (a.val.val : ℤ) + 1 ∈ A :=
    (Finset.mem_filter.mp a.property).2
  let b : ℤ := (x 0).val.val - (y 0).val.val
  have hb : b ≠ 0 := by
    intro hb
    apply hZero
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp hb
  refine ⟨b, hb, ?_⟩
  intro k hk hkN
  by_cases h1 : k = 1
  · subst k
    refine ⟨(x 0).val.val + 1, hMem _, (y 0).val.val + 1, hMem _, ?_⟩
    dsimp [b]
    ring
  · let i : Fin n := ⟨k - 2, by omega⟩
    refine ⟨(x i.succ).val.val + 1, hMem _, (y i.succ).val.val + 1, hMem _, ?_⟩
    have hi := congrArg (fun t : ℕ => (t : ℤ)) (hLabel i)
    push_cast [Nat.cast_sub (Nat.le_of_lt (x 0).val.isLt),
      Nat.cast_sub (Nat.le_of_lt (y 0).val.isLt)] at hi
    have hk' : (i.val : ℤ) + 2 = (k : ℤ) := by
      exact_mod_cast (show i.val + 2 = k by dsimp [i]; omega)
    rw [← hk']
    dsimp [b]
    linear_combination hi

end Mo260618Proof

theorem OMA.solution : type_of% @OMA.S_mo_260618.main := Mo260618Proof.main
