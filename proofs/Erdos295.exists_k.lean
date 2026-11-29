import FormalConjectures.ErdosProblems.«295»

-- Problem: Erdős Problem 295 — exists k
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/295.lean:37 (declaration Erdos295.exists_k)
-- Credit: @eitanteperman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open Finset

lemma greedy : ∀ a : ℕ, ∀ b K : ℕ, 0 < a → 1 ≤ K → a * K < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b K ha hK hab
  have h1 := Nat.div_add_mod (b + a - 1) a
  have h2 := Nat.mod_lt (b + a - 1) ha
  have h3 := Nat.le_mul_of_pos_right a hK
  set d := (b + a - 1) / a with hd
  have hKd : K < d := by
    by_contra hc
    have := Nat.mul_le_mul_left a (not_lt.1 hc)
    omega
  have hd0 : 0 < d := by omega
  by_cases he : a * d = b
  · refine ⟨{d}, by simpa using hKd, ?_⟩
    rw [sum_singleton, ← he]
    push_cast
    field_simp
  · obtain ⟨S, hS, hsum⟩ := ih (a * d - b) (by omega) (b * d) d (by omega) (by omega)
      (Nat.mul_lt_mul_of_pos_right (by omega) hd0)
    refine ⟨insert d S, fun s hs => ?_, ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      · exact hKd
      · exact hKd.trans (hS s hs)
    · rw [sum_insert fun h => lt_irrefl d (hS d h), hsum, Nat.cast_sub (by omega)]
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
      have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      push_cast
      field_simp
      ring

lemma block (m : ℕ) (hm : 0 < m) : (1 / 2 : ℚ) ≤ ∑ i ∈ Ico m (2 * m), (1 / i : ℚ) := by
  have := card_nsmul_le_sum (Ico m (2 * m)) (fun i => (1 / i : ℚ)) (1 / (2 * m)) fun i hi => by
    rw [mem_Ico] at hi
    exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast hi.2.le)
  rw [Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul] at this
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  refine le_trans (le_of_eq ?_) this
  field_simp

lemma exists_set (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Finset ℕ, (∀ s ∈ S, N ≤ s) ∧ ∑ s ∈ S, (1 / s : ℚ) = 1 := by
  classical
  let h : ℕ → ℚ := fun M => ∑ i ∈ Ico N M, (1 / i : ℚ)
  have hex : ∃ M, 1 ≤ h (M + 1) := ⟨4 * N - 1, by
    show 1 ≤ ∑ i ∈ Ico N (4 * N - 1 + 1), (1 / i : ℚ)
    rw [show 4 * N - 1 + 1 = 2 * (2 * N) by omega,
      ← sum_Ico_consecutive _ (show N ≤ 2 * N by omega) (by omega)]
    linarith [block N (by omega), block (2 * N) (by omega)]⟩
  have hM : 1 ≤ h (Nat.find hex + 1) := Nat.find_spec hex
  set M := Nat.find hex
  have hNM : N ≤ M := by
    by_contra hc
    have : h (M + 1) = 0 := sum_eq_zero fun i hi => by rw [mem_Ico] at hi; omega
    linarith
  have hhM : h M < 1 := by
    have := Nat.find_min hex (show M - 1 < M by omega)
    rw [show M - 1 + 1 = M by omega] at this
    exact not_le.1 this
  have hstep : h (M + 1) = h M + 1 / M := sum_Ico_succ_top hNM _
  have hM0 : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hnum : 0 < (1 - h M).num := Rat.num_pos.2 (by linarith)
  set a := (1 - h M).num.toNat with ha
  set b := (1 - h M).den with hb
  have hra : 1 - h M = (a : ℚ) / b := by
    rw [ha, show ((a : ℕ) : ℚ) = ((1 - h M).num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum.le]
    exact (Rat.num_div_den _).symm
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (1 - h M).den_pos
  have hle : (a : ℚ) * M ≤ b := by
    have : (a : ℚ) / b ≤ 1 / M := by rw [← hra]; linarith
    rw [div_le_div_iff₀ hb0 hM0] at this
    linarith
  obtain ⟨S', hS', hsum'⟩ := greedy a b (M - 1) (by omega) (by omega) (by
    have : a * M ≤ b := by exact_mod_cast hle
    have := (1 - h M).den_pos
    rw [Nat.mul_sub_one]
    omega)
  refine ⟨Ico N M ∪ S', fun s hs => ?_, ?_⟩
  · rcases mem_union.1 hs with hs | hs
    · exact (mem_Ico.1 hs).1
    · have := hS' s hs; omega
  · rw [sum_union (disjoint_left.2 fun x hx hx' => by have := hS' x hx'; rw [mem_Ico] at hx; omega),
      hsum', ← hra]
    show h M + (1 - h M) = 1
    ring

end OMA

theorem OMA.solution : type_of% @Erdos295.exists_k := by
  intro N
  obtain ⟨S, hS, hsum⟩ := OMA.exists_set (max N 2) (le_max_right _ _)
  refine ⟨S.card, fun i => S.orderEmbOfFin rfl i,
    fun i => (le_max_left _ _).trans (hS _ (S.orderEmbOfFin_mem rfl i)),
    (S.orderEmbOfFin rfl).strictMono, ?_⟩
  have hR : ∑ s ∈ S, (1 / s : ℝ) = 1 := by simpa using congrArg (Rat.cast : ℚ → ℝ) hsum
  refine Eq.trans ?_ hR
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ (fun i => rfl)
