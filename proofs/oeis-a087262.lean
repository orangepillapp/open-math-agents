import OMAStatements.S_oeis_a087262

namespace RooCol

/-- The trajectory of 1 only visits 1, 4 and 2. -/
private theorem cyc (k : ℕ) :
    OMA.S_oeis_a087262.collatz^[k] 1 = 1 ∨ OMA.S_oeis_a087262.collatz^[k] 1 = 4 ∨
      OMA.S_oeis_a087262.collatz^[k] 1 = 2 := by
  induction k with
  | zero =>
    left
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · rw [h]
      right
      left
      decide
    · rw [h]
      right
      right
      decide
    · rw [h]
      left
      decide

end RooCol

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087262.main) := by
  intro h
  have hb : BddAbove (OMA.S_oeis_a087262.trajectory 1) := by
    unfold OMA.S_oeis_a087262.trajectory
    refine ⟨4, ?_⟩
    rintro x ⟨k, rfl⟩
    show OMA.S_oeis_a087262.collatz^[k] 1 ≤ 4
    rcases RooCol.cyc k with h1 | h1 | h1 <;> omega
  have h4 : 4 ∈ OMA.S_oeis_a087262.trajectory 1 := by
    unfold OMA.S_oeis_a087262.trajectory
    exact ⟨1, by decide⟩
  have hs := h 1 (le_refl 1) hb (one_dvd _)
  have hle : 4 ≤ sSup (OMA.S_oeis_a087262.trajectory 1) := le_csSup hb h4
  omega
