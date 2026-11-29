import OMAStatements.S_mo_320714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320714.main := by
  intro R _ I J _ _
  constructor
  · intro h x hx
    let S : Submonoid R :=
      { carrier := {z | ∃ i ∈ I, ∃ n : ℕ, (1 + i) * x ^ n = z}
        one_mem' := ⟨0, I.zero_mem, 0, by simp⟩
        mul_mem' := by
          rintro a b ⟨i, hi, n, rfl⟩ ⟨j, hj, m, rfl⟩
          refine ⟨i+j+i*j, I.add_mem (I.add_mem hi hj) (I.mul_mem_left _ hj), n+m, ?_⟩
          rw [pow_add]
          ring }
    change 0 ∈ S
    by_contra h0
    have hd : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
      apply Set.disjoint_left.mpr
      intro a ha
      have : a = 0 := Ideal.mem_bot.mp ha
      simpa [this] using h0
    obtain ⟨p, hp, _, hdis⟩ := (⊥ : Ideal R).exists_le_prime_disjoint S hd
    have hn (i : R) (hi : i ∈ I) : 1+i ∉ p := fun hpi =>
      Set.disjoint_left.mp hdis hpi (show 1+i ∈ S from ⟨i, hi, 0, by simp⟩)
    exact Set.disjoint_left.mp hdis (h p hp hn hx) (show x ∈ S from ⟨0, I.zero_mem, 1, by simp⟩)
  · intro h p hp hn x hx
    obtain ⟨i, hi, n, he⟩ := h x hx
    have hm : (1+i)*x^n ∈ p := he ▸ p.zero_mem
    exact hp.mem_of_pow_mem n ((hp.mem_or_mem hm).resolve_left (hn i hi))
