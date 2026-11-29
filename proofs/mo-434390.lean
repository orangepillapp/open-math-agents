import OMAStatements.S_mo_434390
import Mathlib

namespace Sandwich434390

/-- Allowing the coefficients on the two sides to differ makes the
induction stable under replacing x by p * x * q. -/
theorem regular {S : Type*} [Semigroup S] (b : S) (n : ℕ)
    (l r : Fin n → S)
    (cover : ∀ x, ∃ i t, b = l i * x * t * x * r i) :
    ∃ y, b = b * y * b := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := cover b
    exact i.elim0
  | succ n ih =>
    by_contra hn
    by_cases hzero : ∃ x t, b = l 0 * x * t * x * r 0
    · obtain ⟨u, v, huv⟩ := hzero
      let p := u * v * u * r 0
      let q := l 0 * u * v * u
      have hp : l 0 * p = b := by simpa [p, mul_assoc] using huv.symm
      have hq : q * r 0 = b := huv.symm
      apply hn
      apply ih (fun j => l j.succ * p) (fun j => q * r j.succ)
      intro x
      obtain ⟨i, t, ht⟩ := cover (p * x * q)
      cases i using Fin.cases with
      | zero =>
        exfalso
        apply hn
        refine ⟨x * q * t * p * x, ?_⟩
        calc
          b = (l 0 * p) * (x * q * t * p * x) * (q * r 0) := by
            simpa only [mul_assoc] using ht
          _ = _ := by rw [hp, hq]
      | succ j =>
        exact ⟨j, q * t * p, by simpa only [mul_assoc] using ht⟩
    · apply hn
      apply ih (fun j => l j.succ) (fun j => r j.succ)
      intro x
      obtain ⟨i, t, ht⟩ := cover x
      cases i using Fin.cases with
      | zero => exact (hzero ⟨x, t, ht⟩).elim
      | succ j => exact ⟨j, t, ht⟩

end Sandwich434390

theorem OMA.solution : type_of% @OMA.S_mo_434390.main := by
  intro S _ n a b h
  obtain ⟨t, ht⟩ := Sandwich434390.regular b n a a h
  exact ⟨b * t, by simpa only [mul_assoc] using congrArg (fun x => x * t) ht.symm⟩
