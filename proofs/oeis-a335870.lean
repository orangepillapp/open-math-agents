import OMAStatements.S_oeis_a335870
import Mathlib

open OMA.S_oeis_a335870

theorem T_one_three : T^[3] 1 = 1 := by decide

theorem T_iter_mul3 (m : ℕ) : T^[3 * m] 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 + 3 * m by ring, Function.iterate_add_apply, ih, T_one_three]

theorem OMA.solution : type_of% @OMA.S_oeis_a335870.main := by
  intro hC n
  have hex : ∃ k : ℕ, 0 < k ∧ T^[k] n = T^[2 * k] n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨1, by norm_num, ?_⟩
      decide
    · obtain ⟨j, hj⟩ := hC n hpos
      refine ⟨3 * (j + 1), by omega, ?_⟩
      have e1 : 3 * (j + 1) = (3 * (j + 1) - j) + j := by omega
      have e2 : 2 * (3 * (j + 1)) = (2 * (3 * (j + 1)) - j) + j := by omega
      rw [e1, Function.iterate_add_apply, hj]
      rw [show 2 * (3 * (j + 1) - j + j) = (2 * (3 * (j + 1)) - j) + j by omega]
      rw [Function.iterate_add_apply, hj]
      have h3 : 3 * (j + 1) - j = 3 * (j + 1) - j := rfl
      obtain ⟨q, hq⟩ : ∃ q, 3 * (j + 1) - j = 3 * q + (3 - j % 3) % 3 := ⟨(3 * (j + 1) - j) / 3, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, 2 * (3 * (j + 1)) - j = 3 * r + (3 - j % 3) % 3 := ⟨(2 * (3 * (j + 1)) - j) / 3, by omega⟩
      rw [hq, hr, add_comm (3 * q), add_comm (3 * r), Function.iterate_add_apply,
        Function.iterate_add_apply, T_iter_mul3, T_iter_mul3]
  unfold a
  rw [dif_pos hex]
  have := (Nat.find_spec hex).1
  exact_mod_cast this
