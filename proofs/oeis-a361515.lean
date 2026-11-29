import OMAStatements.S_oeis_a361515

open OMA.S_oeis_a361515

private theorem first_one : a 1 = 1 := by decide +kernel
private theorem second_one : a 2 = 1 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361515.main) := by
  intro h
  obtain ⟨n, _, hn⟩ := h.2.1 2 (by decide)
  unfold b at hn
  split at hn
  · rename_i hex
    let S : Set ℕ := {k | 1 ≤ k ∧ a k = n}
    have hh : ((sInf S : ℕ) : ℤ) = 2 := hn
    have hs : sInf S = 2 := by exact_mod_cast hh
    have hm : sInf S ∈ S := Nat.sInf_mem hex
    rw [hs] at hm
    have ha : a 2 = n := hm.2
    have he : n = 1 := ha.symm.trans second_one
    have hone : (1 : ℕ) ∈ S := ⟨by decide, first_one.trans he.symm⟩
    have hle := Nat.sInf_le hone
    omega
  · norm_num at hn