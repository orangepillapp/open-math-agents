import OMAStatements.S_oeis_a335407
import Mathlib

open OMA.S_oeis_a335407

private theorem count_bound (l : List ℕ) (h : IsAntiRun l) :
    2 * l.count 1 ≤ l.length + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => by_cases ha : a = 1 <;> simp [ha]
  | cons_cons a b l ih =>
    have hab : a ≠ b := by simpa using h 0 (by simp)
    have hl : IsAntiRun l := by
      intro i hi
      have hh := h (i + 2) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    have hh := ih hl
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · exact (hab (ha.trans hb.symm)).elim
    · simp [ha, hb]; omega
    · simp [ha, hb]; omega
    · simp [ha, hb]; omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem majority :
    (primeIndices (Nat.factorial 16)).count 1 = 15 ∧
      (primeIndices (Nat.factorial 16)).length = 28 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335407.main) := by
  intro h
  have hz : a 16 = 0 := by
    unfold a
    have hn : ((primeIndices (Nat.factorial 16)).permutations.dedup.filter
        (fun l => decide (IsAntiRun l))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      have ht := List.mem_filter.mp hl
      have hp := List.mem_permutations.mp (List.mem_dedup.mp ht.1)
      have hc := count_bound l (of_decide_eq_true ht.2)
      have h₁ := hp.count_eq 1
      have h₂ := hp.length_eq
      obtain ⟨h₃,h₄⟩ := majority
      omega
    simp [hn]
  simpa using (h 16).mp hz