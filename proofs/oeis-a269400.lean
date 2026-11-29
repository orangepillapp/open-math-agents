import OMAStatements.S_oeis_a269400
import Mathlib

namespace OMA.F1A269400

open OMA.S_oeis_a269400

-- The only admissible representation of 231: (w, x, y, z) = (5, 11, 2, 9).
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem key : ∀ w : ℕ, w < 16 → ∀ x : ℕ, x < 16 → ∀ y : ℕ, y < 16 → ∀ z : ℕ, z < 16 →
    w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 231 →
    IsSquare (6 * w ^ 2 * x ^ 2 + 12 * x ^ 2 * y ^ 2 + 52 * y ^ 2 * z ^ 2 + 27 * z ^ 2 * w ^ 2) →
    w = 5 ∧ x = 11 ∧ y = 2 ∧ z = 9 := by
  decide +kernel

theorem set_eq :
    {t : ℕ × ℕ × ℕ × ℕ | P 231 t.1 t.2.1 t.2.2.1 t.2.2.2} = {((5 : ℕ), (11 : ℕ), (2 : ℕ), (9 : ℕ))} := by
  ext ⟨w, x, y, z⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, P]
  constructor
  · rintro ⟨_, hs, hsq⟩
    have hw : w < 16 := by nlinarith
    have hx : x < 16 := by nlinarith
    have hy : y < 16 := by nlinarith
    have hz : z < 16 := by nlinarith
    exact key w hw x hx y hy z hz hs hsq
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, ⟨309, by norm_num⟩⟩

theorem a231 : a 231 = 1 := by
  unfold a
  rw [set_eq, Set.ncard_singleton]

end OMA.F1A269400

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269400.main) := by
  intro h
  have h1 := (h 231 (by norm_num)).2 OMA.F1A269400.a231
  rcases h1 with h1 | ⟨k, hk⟩ | ⟨k, hk⟩
  · revert h1
    decide
  · cases k with
    | zero => norm_num at hk
    | succ k =>
      rw [pow_succ] at hk
      omega
  · rw [pow_succ] at hk
    omega
