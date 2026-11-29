import OMAStatements.S_oeis_a388711

/-! Proof of Gus Wiseman's conjecture for OEIS A388711. For a weakly increasing sequence of parts, the initial
intervals are choosable iff the sequence is superdiagonal: choose c_i = i; conversely the i+1 different choices
c_0, ..., c_i all lie in {1, ..., y_i} (monotonicity), so y_i ≥ i + 1. The two sets of sequences coincide. -/

namespace OMA.P_oeis_a388711

open OMA.S_oeis_a388711

lemma choosable_iff {k : ℕ} (y : Fin k → ℕ) (hy : Monotone y) : Choosable y ↔ Superdiagonal y := by
  constructor
  · rintro ⟨c, hc, hb⟩ i
    have h := Finset.card_le_card_of_injOn c (s := Finset.Iic i) (t := Finset.Icc 1 (y i))
      (by
        intro j hj
        have hj' : j ≤ i := Finset.mem_Iic.mp hj
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact ⟨(hb j).1, (hb j).2.trans (hy hj')⟩)
      (fun a _ b _ hab => hc hab)
    rw [Fin.card_Iic, Nat.card_Icc] at h
    omega
  · intro h
    refine ⟨fun i => (i : ℕ) + 1, fun a b hab => Fin.ext (by simpa using hab), fun i => ⟨Nat.le_add_left 1 (i : ℕ), h i⟩⟩

theorem main_proof : ∀ n k : ℕ, T n k = S n k := by
  intro n k
  unfold T S
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro y
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨hp, by rwa [← choosable_iff y hp.1]⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, by rwa [choosable_iff y hp.1]⟩

end OMA.P_oeis_a388711

theorem OMA.solution : type_of% @OMA.S_oeis_a388711.main :=
  OMA.P_oeis_a388711.main_proof
