import OMAStatements.S_mo_435850
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435850.main) := by
  intro h
  let a (i : ℕ) : ℤ := (i / 2 : ℕ)
  let c : Fin 3 → ℤ := ![-1, 1, 1]
  have hrec (i : ℕ) : a (i + 3) = ∑ k : Fin 3, c k * a (i + k) := by
    simp [Fin.sum_univ_succ, a, c]
    omega
  obtain ⟨M, r, _, ⟨i, hi⟩, hsame⟩ :=
    h 3 c a (by decide) (Or.inr rfl) hrec 2 (by decide)
  have he : a (2 * (i / 2)) = a i := by
    dsimp [a]
    omega
  have ho : a (2 * (i / 2) + 1) = a i := by
    dsimp [a]
    omega
  have hz := hsame (2 * (i / 2)) (2 * (i / 2) + 1)
    (by rw [he]; exact hi) (by rw [ho]; exact hi)
  unfold Nat.ModEq at hz
  omega
