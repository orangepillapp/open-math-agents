import OMAStatements.S_mo_266731

open OMA.S_mo_266731
open scoped BigOperators

private lemma no_large_n {n m : ℕ} (hn : 2 ≤ n) (h : Feasible n m) : False := by
  classical
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨_, ε, hε, hε₁, Φ, Ψ, hσ⟩ := h
  let c : Fin n → (Fin n → Fin n) := fun j _ => j
  let rot (a : Fin n) : Equiv.Perm (Fin n) := Equiv.addRight a
  let F : Finset (Fin n → Fin n) := Finset.univ.image c
  have hF : F ⊆ nonPermutations n := by
    apply Finset.image_subset_iff.mpr
    intro j _
    unfold nonPermutations
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hb
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a = b := hb.injective rfl
    have he := congrArg Fin.val hab
    change 0 = 1 at he
    omega
  have hc : Function.Injective c := fun _ _ he => congrFun he 0
  have habs : ‖∑ j, score Φ Ψ (c j)‖ ≤ defect Φ Ψ := by
    unfold defect
    have he : (∑ f ∈ F, score Φ Ψ f) = ∑ j, score Φ Ψ (c j) :=
      Finset.sum_image hc.injOn
    rw [← he]
    exact Finset.single_le_sum (fun G _ => norm_nonneg (∑ f ∈ G, score Φ Ψ f))
      (Finset.mem_powerset.mpr hF)
  have hB : 0 ≤ defect Φ Ψ := (norm_nonneg _).trans habs
  have hgt (a : Fin n) : defect Φ Ψ < (score Φ Ψ (rot a)).re := by
    have h := (hσ (rot a)).2
    have hpos : 0 < (score Φ Ψ (rot a)).re := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hε hn)) (hB.trans_lt h)
    exact h.trans_le (mul_le_of_le_one_left hpos.le hε₁.le)
  have hsum :
      (∑ a, score Φ Ψ (rot a)) = ∑ j, score Φ Ψ (c j) := by
    unfold score
    calc
      _ = ∑ i : Fin n, ∑ a : Fin n, (Φ i * Ψ (i + a)).trace := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, (Φ i * Ψ j).trace := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp (Equiv.addLeft i) (fun j => (Φ i * Ψ j).trace)
      _ = _ := Finset.sum_comm
  have htotal : defect Φ Ψ < ∑ a : Fin n, (score Φ Ψ (rot a)).re :=
    (hgt 0).trans_le (Finset.single_le_sum (fun a _ => hB.trans (hgt a).le)
      (Finset.mem_univ 0))
  rw [← Complex.re_sum, hsum] at htotal
  exact (not_lt_of_ge ((Complex.re_le_norm _).trans habs)) htotal

theorem OMA.solution : type_of% @OMA.S_mo_266731.main := by
  classical
  intro n m
  constructor
  · intro h
    have hn : n = 1 := by
      by_contra hn
      by_cases hn₀ : n = 0
      · subst n
        obtain ⟨_, ε, _, _, Φ, Ψ, hσ⟩ := h
        have ht := (hσ (Equiv.refl (Fin 0))).2
        simp [score, defect] at ht
      · exact no_large_n (by omega) h
    exact ⟨hn, hn ▸ h.1⟩
  · rintro ⟨rfl, hm⟩
    have he : nonPermutations 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      exact hf' ⟨fun a b _ => Subsingleton.elim a b, fun x => ⟨0, Subsingleton.elim (f 0) x⟩⟩
    refine ⟨hm, 1 / 2, by norm_num, by norm_num, fun _ => 1, fun _ => 1, ?_⟩
    intro σ
    have ht : score (m := m) (fun _ => 1) (fun _ => 1) σ = (m : ℂ) := by
      simp [score, Matrix.trace_one]
    have hd : defect (n := 1) (m := m) (fun _ => 1) (fun _ => 1) = 0 := by
      simp [defect, he]
    rw [ht, hd, Complex.natCast_im, Complex.natCast_re]
    exact ⟨rfl, mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))⟩
