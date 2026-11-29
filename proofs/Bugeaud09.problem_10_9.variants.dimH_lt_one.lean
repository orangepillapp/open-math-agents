import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9

-- Problem: Bugeaud Collection of Conjectures and Open Questions: Mahler's Z-numbers — dimH lt one
-- Upstream: formal-conjectures FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_9.lean:73 (declaration Bugeaud09.problem_10_9.variants.dimH_lt_one)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof idea (Mahler). Write `g = ⌊x⌋` and `k = ⌊3x/2⌋` for `x = ξ (3/2)^n`. If both fractional
parts are below `1/2` then `3g ≤ 2k ≤ 3g + 1`, so `k` is determined by `g`. Hence for a Z-number
all the floors `⌊ξ (3/2)^n⌋` are determined by the first one. Two Z-numbers with the same first
floor then satisfy `|ξ - η| (3/2)^n < 1` for all `n ≥ 1`, so they are equal. The set of
Z-numbers therefore injects into `ℤ`, is countable, so its Hausdorff dimension is zero.
-/

theorem OMA.solution : type_of% @Bugeaud09.problem_10_9.variants.dimH_lt_one := by
  have fb (z : ℝ) (h1 : Int.fract z < 1 / 2) (h2 : Int.fract (z * (3 / 2)) < 1 / 2) :
      3 * ⌊z⌋ ≤ 2 * ⌊z * (3 / 2)⌋ ∧ 2 * ⌊z * (3 / 2)⌋ ≤ 3 * ⌊z⌋ + 1 := by
    rw [Int.fract] at h1 h2
    have a1 := Int.floor_le z
    have a2 := Int.floor_le (z * (3 / 2))
    have h : 3 * ⌊z⌋ < 2 * ⌊z * (3 / 2)⌋ + 1 := by exact_mod_cast (by linarith : (3 * ⌊z⌋ : ℝ) < 2 * ⌊z * (3 / 2)⌋ + 1)
    have h' : 2 * ⌊z * (3 / 2)⌋ < 3 * ⌊z⌋ + 2 := by exact_mod_cast (by linarith : (2 * ⌊z * (3 / 2)⌋ : ℝ) < 3 * ⌊z⌋ + 2)
    omega
  have e (x : ℝ) (n : ℕ) : x * (3 / 2 : ℝ) ^ (n + 1) = x * (3 / 2) ^ n * (3 / 2) := by ring
  have hi : Function.Injective
      (fun x : {ξ : ℝ | IsZNumber ξ} => ⌊x.1 * (3 / 2 : ℝ) ^ 1⌋) := fun ⟨ξ, hξ⟩ ⟨η, hη⟩ h1 => by
    have hfl : ∀ n, 1 ≤ n → ⌊ξ * (3 / 2 : ℝ) ^ n⌋ = ⌊η * (3 / 2 : ℝ) ^ n⌋ := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact h1
      | succ n hn ih =>
        have := fb _ (hξ.2 n hn) (by rw [← e]; exact hξ.2 (n + 1) (by omega))
        have := fb _ (hη.2 n hn) (by rw [← e]; exact hη.2 (n + 1) (by omega))
        rw [e, e]
        omega
    have hb : ∀ n, 1 ≤ n → |ξ - η| * (3 / 2 : ℝ) ^ n < 1 := fun n hn => by
      have hx := hξ.2 n hn
      have hy := hη.2 n hn
      rw [Int.fract] at hx hy
      have a := Int.floor_le (ξ * (3 / 2 : ℝ) ^ n)
      have b := Int.floor_le (η * (3 / 2 : ℝ) ^ n)
      rw [hfl n hn] at hx a
      rw [← abs_of_pos (by positivity : (0 : ℝ) < (3 / 2) ^ n), ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith
    refine Subtype.ext (by_contra fun hne => ?_)
    have hpos : 0 < |ξ - η| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |ξ - η|) (by norm_num : (1 : ℝ) < 3 / 2)
    have h' := hb (n + 1) (by omega)
    rw [div_lt_iff₀ hpos, pow_succ] at *
    linarith
  rw [(Set.countable_coe_iff.1 hi.countable).dimH_zero]
  exact zero_lt_one
