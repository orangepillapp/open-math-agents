import OMAStatements.S_mo_261484

open Filter
open scoped Topology

namespace OMA.S_mo_261484

private theorem expTail (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ 1 - Real.exp (-x) * expPartial x j ∧
      1 - Real.exp (-x) * expPartial x j ≤ x ^ j := by
  let f : ℕ → ℝ := fun k => x ^ k / (k.factorial : ℝ)
  have hs : Summable f := Real.summable_pow_div_factorial x
  have hExp : (∑' k, f k) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have ht : expPartial x j + (∑' k, f (k + j)) = Real.exp x :=
    (hs.sum_add_tsum_nat_add j).trans hExp
  have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : 1 - Real.exp (-x) * expPartial x j = Real.exp (-x) * (∑' k, f (k + j)) := by
    calc
      _ = Real.exp (-x) * (Real.exp x - expPartial x j) := by rw [mul_sub, hprod]
      _ = _ := by rw [← ht, add_sub_cancel_left]
  rw [he]
  constructor
  · apply mul_nonneg (Real.exp_nonneg _)
    exact tsum_nonneg fun k => by dsimp [f]; positivity
  · have htail : Summable (fun k => f (k + j)) := (summable_nat_add_iff j).2 hs
    have hcmp : (∑' k, f (k + j)) ≤ x ^ j * Real.exp x := by
      rw [← hExp, ← tsum_mul_left]
      refine htail.tsum_le_tsum (fun k => ?_) (hs.mul_left (x ^ j))
      have hf : (k.factorial : ℝ) ≤ ((k + j).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right k j)
      dsimp [f]
      rw [pow_add, mul_comm (x ^ k), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) (by positivity)
    calc
      _ ≤ Real.exp (-x) * (x ^ j * Real.exp x) :=
        mul_le_mul_of_nonneg_left hcmp (Real.exp_nonneg _)
      _ = x ^ j := by rw [mul_left_comm, hprod, mul_one]

private theorem numerator_bounds {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ numerator γ n ∧ numerator γ n ≤ 2 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hthree : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ γ / (n : ℝ) := by positivity
  have hr : (4 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith)
  constructor
  · exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (by unfold weight; positivity) (expTail _ hx _).1
  · calc
      numerator γ n ≤ ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        have hchoose : (Nat.centralBinom k : ℝ) ≤ (4 : ℝ) ^ k := by
          exact_mod_cast Nat.centralBinom_le_four_pow k
        calc
          _ ≤ ((4 : ℝ) ^ k / γ ^ (2 * k + 1)) * (γ / (n : ℝ)) ^ (2 * k + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right hchoose (by positivity))
              (expTail _ hx _).2 (expTail _ hx _).1 (by positivity)
          _ = (1 / (n : ℝ)) * ((4 : ℝ) / (n : ℝ) ^ 2) ^ k := by
            simp only [div_pow, pow_add, pow_one, pow_mul]
            field_simp
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
      _ ≤ 2 / (n : ℝ) := by
        rw [← Finset.mul_sum]
        have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_norm_lt_one (by norm_num)
        have hsum := hgeo.sum_le_tsum (Finset.range n) (fun k _ => by positivity)
        rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)] at hsum
        norm_num at hsum
        calc
          _ ≤ (1 / (n : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = _ := by ring

private theorem denominator_bound {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) :
    Real.exp (-γ) / γ ≤ denominator γ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have harg : γ / (n : ℝ) ≤ γ :=
    div_le_self hγ.le hn'
  have hexp := Real.exp_le_exp.mpr (neg_le_neg harg)
  calc
    _ ≤ Real.exp (-(γ / (n : ℝ))) / γ := div_le_div_of_nonneg_right hexp hγ.le
    _ = weight γ 0 * (Real.exp (-(γ / (n : ℝ))) * expPartial (γ / n) (2 * 0 + 1)) := by
      simp [weight, expPartial, div_eq_mul_inv, mul_comm]
    _ ≤ denominator γ n :=
      Finset.single_le_sum (f := fun k => weight γ k *
        (Real.exp (-(γ / n)) * expPartial (γ / n) (2 * k + 1)))
        (fun k _ => mul_nonneg (by unfold weight; positivity) (mul_nonneg
          (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)))
        (Finset.mem_range.mpr hn)

end OMA.S_mo_261484

open OMA.S_mo_261484

theorem OMA.solution : type_of% @OMA.S_mo_261484.main := by
  intro γ hγ
  let B := Real.exp (-γ) / γ
  have hB : 0 < B := by dsimp [B]; positivity
  have hn : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ numerator γ n / denominator γ n ∧
        numerator γ n / denominator γ n ≤ (2 / B) / (n : ℝ) := by
    filter_upwards [hn] with n hn
    have hnum := numerator_bounds hγ hn
    have hden := denominator_bound hγ (show 0 < n by omega)
    have hd : 0 < denominator γ n := hB.trans_le hden
    refine ⟨div_nonneg hnum.1 hd.le, ?_⟩
    calc
      _ ≤ (2 / (n : ℝ)) / denominator γ n := div_le_div_of_nonneg_right hnum.2 hd.le
      _ ≤ (2 / (n : ℝ)) / B := div_le_div_of_nonneg_left (by positivity) hB hden
      _ = _ := by ring
  have hx : Tendsto (fun n : ℕ => (2 / B) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 / B) / (n : ℝ) < 1 / 2 :=
    hx.eventually (gt_mem_nhds (by norm_num))
  have hgeo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo ?_ ?_
  · exact hbound.mono fun n hn => pow_nonneg hn.1 _
  · filter_upwards [hbound, hsmall] with n hb hs
    exact pow_le_pow_left₀ hb.1 (hb.2.trans hs.le) _
