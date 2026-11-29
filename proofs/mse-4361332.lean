import OMAStatements.S_mse_4361332
import Mathlib

/-!
MSE 4361332. The set of costs is finite (allocations range over a finite type) and nonempty
(the all-ones allocation, as n+1 ≤ h), so it has a least element t > 0. If the ceilings sum to at
most h, they form an allocation of cost at most x; conversely an optimal allocation q has
p i / q i ≤ t ≤ x, so ceil(p i / x) ≤ q i and the ceilings sum to at most h.
-/

open OMA.S_mse_4361332

theorem OMA.solution : type_of% @OMA.S_mse_4361332.main := by
  intro n h p hp hh
  have hcost_le : ∀ (q : Fin (n+1) → Fin (h+1)) (x : ℝ),
      cost p q ≤ x ↔ ∀ i, p i / ((q i).val : ℝ) ≤ x := by
    intro q x
    unfold cost
    rw [Finset.sup'_le_iff]
    simp
  have hcost_pos : ∀ q : Fin (n+1) → Fin (h+1), (∀ i, 0 < (q i).val) → 0 < cost p q := by
    intro q hq
    have h0 : p 0 / ((q 0).val : ℝ) ≤ cost p q := by
      unfold cost
      exact Finset.le_sup' (fun i => p i / ((q i).val : ℝ)) (Finset.mem_univ 0)
    have : 0 < p 0 / ((q 0).val : ℝ) := div_pos (hp 0) (by exact_mod_cast hq 0)
    linarith
  have hfin : (costs p h).Finite := by
    have hsub : costs p h ⊆ Set.range (fun q : Fin (n+1) → Fin (h+1) => cost p q) := by
      rintro t ⟨q, -, -, rfl⟩
      exact ⟨q, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hne : (costs p h).Nonempty := by
    refine ⟨cost p (fun _ => ⟨1, by omega⟩), fun _ => ⟨1, by omega⟩, fun i => by simp, ?_, rfl⟩
    simp
    omega
  obtain ⟨t, htmem, htmin⟩ := Set.exists_min_image (costs p h) id hfin hne
  refine ⟨t, ⟨htmem, fun s hs => htmin s hs⟩, ?_, ?_⟩
  · obtain ⟨q, hq, -, rfl⟩ := htmem
    exact hcost_pos q hq
  · intro x hx
    constructor
    · intro hsum
      have hle : ∀ i, ⌈p i / x⌉₊ < h + 1 := by
        intro i
        have : ⌈p i / x⌉₊ ≤ ∑ j, ⌈p j / x⌉₊ :=
          Finset.single_le_sum (f := fun j => ⌈p j / x⌉₊) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      let q : Fin (n+1) → Fin (h+1) := fun i => ⟨⌈p i / x⌉₊, hle i⟩
      have hqpos : ∀ i, 0 < (q i).val := fun i => Nat.ceil_pos.mpr (div_pos (hp i) hx)
      have hmem : cost p q ∈ costs p h := ⟨q, hqpos, hsum, rfl⟩
      have h1 : t ≤ cost p q := htmin _ hmem
      have h2 : cost p q ≤ x := by
        rw [hcost_le]
        intro i
        have hc : (0 : ℝ) < ((q i).val : ℝ) := by exact_mod_cast hqpos i
        rw [div_le_iff₀ hc]
        have h3 := Nat.le_ceil (p i / x)
        rw [div_le_iff₀ hx] at h3
        have hq' : ((q i).val : ℝ) = (⌈p i / x⌉₊ : ℝ) := rfl
        rw [hq']
        calc p i ≤ (⌈p i / x⌉₊ : ℝ) * x := h3
          _ = x * (⌈p i / x⌉₊ : ℝ) := mul_comm _ _
      linarith
    · intro htx
      obtain ⟨q, hq, hqs, hqt⟩ := htmem
      have hall : ∀ i, p i / ((q i).val : ℝ) ≤ x := by
        have : cost p q ≤ x := by rw [hqt]; exact htx
        exact (hcost_le q x).mp this
      calc (∑ i, ⌈p i / x⌉₊) ≤ ∑ i, (q i).val := by
            apply Finset.sum_le_sum
            intro i _
            apply Nat.ceil_le.mpr
            have hc : (0 : ℝ) < ((q i).val : ℝ) := by exact_mod_cast hq i
            have h4 := hall i
            rw [div_le_iff₀ hc] at h4
            rw [div_le_iff₀ hx]
            calc p i ≤ x * ((q i).val : ℝ) := h4
              _ = ((q i).val : ℝ) * x := mul_comm _ _
        _ ≤ h := hqs
