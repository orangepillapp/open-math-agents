import OMAStatements.S_oeis_a242076

-- Proof of the statement in #26225 (statement by @dwilfand-sys). Credit for the proof: @bnb9001
-- For k = 4t+2, 5 | 2^k+1 forces the Fermat factor to be 5 (j = 1); then the Aurifeuillean
-- factorization 4x^4+1 = (2x^2-2x+1)(2x^2+2x+1), x = 2^t, makes (2^k+1)/5 composite for t >= 2,
-- and t = 0 gives q = 1; so k = 6 (65 = 5 * 13).

namespace OMA_OEIS_A242076_Proof

open OMA.S_oeis_a242076

theorem stmt' : ∀ k : ℕ, (isTerm k ∧ 2 ∣ k ∧ ¬ 4 ∣ k) ↔ k = 6 := by
  intro k
  constructor
  · rintro ⟨⟨j, q, hq, he⟩, h2, h4⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
    have h : ∀ n, 16 ^ n % 15 = 1 := fun n => by rw [Nat.pow_mod]; norm_num
    have p : ∀ n, 16 ^ n = (2 ^ n) ^ 4 := fun n => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [show 2 ^ (4 * t + 2) = 4 * 16 ^ t by rw [pow_add, pow_mul]; ring] at he
    have ht := h t
    rcases j with _ | _ | i
    · norm_num at he; omega
    · norm_num at he
      rcases t with _ | _ | t
      · have := hq.one_lt; norm_num at he; omega
      · omega
      · exfalso
        obtain ⟨y, hy⟩ : ∃ y, 2 ^ (t + 1 + 1) = y + 4 :=
          ⟨2 ^ (t + 1 + 1) - 4, by have := Nat.two_pow_pos t; rw [pow_succ, pow_succ]; omega⟩
        rw [p, hy] at he
        have key : ∀ A B : ℕ, 25 ≤ A → 25 ≤ B → A * B = 5 * q → False := fun A B hA hB k => by
          have hd : q ∣ A * B := ⟨5, by rw [k]; ring⟩
          rcases (Nat.Prime.dvd_mul hq).1 hd with h | h <;>
            nlinarith [Nat.le_of_dvd (by omega) h, Nat.mul_le_mul_left A hB, Nat.mul_le_mul_right B hA]
        exact key (2 * (y + 4) * (y + 3) + 1) (2 * (y + 4) * (y + 5) + 1) (by nlinarith)
          (by nlinarith) (by rw [← he]; ring)
    · rw [show 2 ^ 2 ^ (i + 1 + 1) = 16 ^ 2 ^ i by
        rw [show 2 ^ (i + 1 + 1) = 4 * 2 ^ i by ring, pow_mul]; norm_num] at he
      have := h (2 ^ i)
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).1
        (by omega : 5 ∣ (16 ^ 2 ^ i + 1) * q) with h5 | h5
      · omega
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 h5
        omega
  · rintro rfl
    exact ⟨⟨1, 13, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end OMA_OEIS_A242076_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a242076.main := OMA_OEIS_A242076_Proof.stmt'
