import OMAStatements.S_oeis_a372867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a372867.main := by
  intro n _ h
  by_cases he : Even n
  · obtain ⟨m, hm⟩ := he
    exact ⟨m, by rw [hm, ← two_mul, pow_mul]; rfl⟩
  rw [Nat.even_iff] at he
  obtain ⟨m, hm⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  have hd : 3 ∣ 2^n+1 := by
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hc : 2 * 4^m + 1 ≡ 0 [MOD 3] := by
      have hh : 2 * 4^m + 1 ≡ 3 [MOD 3] := by
        simpa using ((Nat.ModEq.refl 2).mul (h4.pow m)).add (Nat.ModEq.refl 1)
      exact hh.trans (by decide)
    have hp : 2^n = 2 * 4^m := by rw [hm, pow_succ', pow_mul]; rfl
    rw [hp]
    exact Nat.dvd_of_mod_eq_zero hc
  have hne : 2^n+1 ≠ 1 := by have := Nat.pow_pos (by decide : 0 < 2) (n := n); omega
  have hm2 := (Nat.minFac_prime hne).two_le
  have hm3 := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
  have hn2 : (2^n+1).minFac ≠ 2 := by
    intro hf
    have hh := Nat.minFac_dvd (2^n+1)
    rw [hf, hm, pow_succ'] at hh
    omega
  omega