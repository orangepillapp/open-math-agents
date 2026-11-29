import FormalConjectures.ErdosProblems.«1000»

-- Problem: Erdős Problem 1000 — not tendsto zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1000.lean:140 (declaration Erdos1000.erdos_1000.variants.not_tendsto_zero)
-- Credit: @ldy985 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.O10

open Filter Topology

/-- If a prime power `p ^ a` divides `n k` but no earlier `n j`, then at least half of the
fractions `m / n k` are new. -/
theorem half (n : ℕ → ℕ) (k p a : ℕ) (hp : p.Prime) (hpa : p ^ a ∣ n k)
    (hnot : ∀ j < k, ¬ p ^ a ∣ n j) : n k ≤ 2 * Erdos1000.phiSeq n k := by
  classical
  set N := n k with hN
  have hcard := Finset.card_le_card (s := (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m))
    (t := (Finset.Icc 1 N).filter (fun m => ∀ j < k, ¬ (N / Nat.gcd m N) ∣ n j)) fun m hm => by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, fun j hj hd => hnot j hj (((((Nat.Prime.coprime_iff_not_dvd hp).2
      fun h => hm.2 (h.trans (Nat.gcd_dvd_left m N))).pow_left a).dvd_of_dvd_mul_right
      (by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right m N)])).trans hd)⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (fun m => p ∣ m)
  have hdiv : ((Finset.Icc 1 N).filter (fun m => p ∣ m)).card = N / p :=
    Nat.Ioc_filter_dvd_card_eq_div N p
  have hp2 : N / p ≤ N / 2 := Nat.div_le_div_left hp.two_le (by norm_num)
  have hphi : Erdos1000.phiSeq n k =
      ((Finset.Icc 1 N).filter (fun m => ∀ j < k, ¬ (N / Nat.gcd m N) ∣ n j)).card := rfl
  rw [hphi]
  simp at hsplit
  omega

end OMA.O10

open Filter Topology in
theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.not_tendsto_zero := by
  intro n hn hn0 hT
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hpos k : 0 < n k := hn0.trans_le (hn.monotone (Nat.zero_le k))
  obtain ⟨k, hkK, hk⟩ : ∃ k ≥ K, ¬ n k ∣ (Finset.range k).lcm n := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, n k ∣ (Finset.range K).lcm n := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < K
        · exact Finset.dvd_lcm (Finset.mem_range.mpr hk)
        · exact (hcon k (by omega)).trans
            (Finset.lcm_dvd (fun j hj => ih j (Finset.mem_range.mp hj)))
    have hne : (Finset.range K).lcm n ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact (hpos j).ne' hj
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hall ((Finset.range K).lcm n + 1))
    have h2 : (Finset.range K).lcm n + 1 ≤ n ((Finset.range K).lcm n + 1) := hn.id_le _
    omega
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hk
  push Not at hk
  obtain ⟨p, a, hp, hpa, hnot⟩ := hk
  have h2 := OMA.O10.half n k p a hp hpa fun j hj h =>
    hnot (h.trans (Finset.dvd_lcm (Finset.mem_range.mpr hj)))
  have hK' := hK k hkK
  rw [div_lt_iff₀ (by exact_mod_cast hpos k)] at hK'
  have h3 : (n k : ℝ) ≤ 2 * (Erdos1000.phiSeq n k : ℝ) := by exact_mod_cast h2
  linarith
