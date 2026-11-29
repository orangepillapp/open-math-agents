import OMAStatements.S_oeis_a156170

-- Problem: oeis-a156170 (statement written in this run, statements/oeis-a156170.lean)
-- Credit: @julianibarz

open scoped BigOperators Topology
open OMA.S_oeis_a156170

namespace OMA.A156170Proof

-- All coefficients are nonnegative, so any single convolution term gives a lower bound.
lemma powerCoeff_nonneg (f : ℕ → ℚ) (hf : ∀ k, 0 ≤ f k) (j n : ℕ) : 0 ≤ powerCoeff f j n := by
  induction j generalizing n with
  | zero => simp only [powerCoeff]; split <;> norm_num
  | succ j ih =>
    simp only [powerCoeff]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hf k) (ih (n-k))

lemma innerCoeff_nonneg (m k : ℕ) : 0 ≤ innerCoeff m k := by
  unfold innerCoeff
  split <;> positivity

lemma logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff n := by
  exact Finset.sum_nonneg fun m hm => div_nonneg (powerCoeff_nonneg _ (innerCoeff_nonneg m) _ _) (Nat.cast_nonneg _)

lemma powerCoeff_one (f : ℕ → ℚ) (n : ℕ) : powerCoeff f 1 n = f n := by
  simp only [powerCoeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    have : n - b ≠ 0 := by have := Finset.mem_range.mp hb; omega
    simp [this]
  · simp

lemma logCoeff_zero : logCoeff 0 = 0 := by simp [logCoeff]

lemma logCoeff_le_a (n : ℕ) (hn : 1 ≤ n) : logCoeff n ≤ a n := by
  have h := Finset.single_le_sum (fun j _ => div_nonneg (powerCoeff_nonneg _ logCoeff_nonneg j n) (Nat.cast_nonneg j.factorial)) (show 1 ∈ Finset.range (n+1) by simp; omega)
  simpa [powerCoeff_one, a] using h

lemma nat_le_two_pow_pred (k : ℕ) (hk : 0 < k) : (k:ℝ) ≤ 2 ^ (k-1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one]
  induction r with
  | zero => norm_num
  | succ r ih =>
    have ih := ih (by omega)
    rw [pow_succ]
    push_cast at *
    have : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    nlinarith

-- A nonnegative quadratic exponential envelope survives Cauchy convolution.
-- The cutoff N supplies a bound on the number of summands at each step.
lemma powerCoeff_exp_bound (f : ℕ → ℚ) (hf : ∀ k, 0 ≤ f k)
    (N : ℕ) (α β γ : ℝ) (hγ : 0 ≤ γ)
    (hb : ∀ k ≤ N, (f k : ℝ) ≤ Real.exp (α * k + β + γ * (k:ℝ)^2))
    (j n : ℕ) (hn : n ≤ N) :
    (powerCoeff f j n : ℝ) ≤ (N+1:ℝ)^j *
      Real.exp (α*n + β*j + γ*(n:ℝ)^2) := by
  induction j generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst n; simp [powerCoeff]
    · simp only [powerCoeff, if_neg h, Rat.cast_zero, pow_zero, one_mul]
      positivity
  | succ j ih =>
    simp only [powerCoeff, Rat.cast_sum, Rat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ∑ k ∈ Finset.range (n+1), (N+1:ℝ)^j *
          Real.exp (α*n + β*(j+1) + γ*(n:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hs : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hk'
        have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk'
        calc
          _ ≤ Real.exp (α*k + β + γ*(k:ℝ)^2) *
              ((N+1:ℝ)^j * Real.exp (α*(n-k:ℕ) + β*j + γ*((n-k:ℕ):ℝ)^2)) :=
            mul_le_mul (hb k (hk'.trans hn)) (ih (n-k) (by omega))
              (by exact_mod_cast powerCoeff_nonneg f hf j (n-k)) (Real.exp_nonneg _)
          _ = (N+1:ℝ)^j * Real.exp
              ((α*k + β + γ*(k:ℝ)^2) +
                (α*(n-k:ℕ) + β*j + γ*((n-k:ℕ):ℝ)^2)) := by
            conv_rhs => rw [Real.exp_add]
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            rw [hs]
            have : 0 ≤ γ * (k:ℝ) * ((n:ℝ)-k) := by positivity
            nlinarith
      _ ≤ (N+1:ℝ)^(j+1) * Real.exp (α*n + β*(j+1) + γ*(n:ℝ)^2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [pow_succ (N+1:ℝ) j]
        have hnn : (n+1:ℝ) ≤ N+1 := by exact_mod_cast Nat.succ_le_succ hn
        push_cast
        calc
          _ ≤ (N+1:ℝ) * ((N+1:ℝ)^j *
              Real.exp (α*n + β*(j+1) + γ*(n:ℝ)^2)) :=
            mul_le_mul_of_nonneg_right hnn (by positivity)
          _ = _ := by ring

lemma two_pow_eq_exp (t : ℕ) : (2:ℝ)^t = Real.exp (Real.log 2 * t) := by
  rw [mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num)]

lemma innerCoeff_exp_bound (m k : ℕ) : (innerCoeff m k : ℝ) ≤
    Real.exp (Real.log 2 * m * ((k:ℝ)-1)) := by
  by_cases hk : k = 0
  · simp only [innerCoeff, if_pos hk, Rat.cast_zero]
    positivity
  · have h := pow_le_pow_left₀ (show (0:ℝ) ≤ k by positivity)
        (nat_le_two_pow_pred k (by omega)) m
    simp only [innerCoeff, if_neg hk, Rat.cast_pow, Rat.cast_natCast]
    calc
      _ ≤ (2 ^ (k-1))^m := h
      _ = _ := by
        rw [← pow_mul, two_pow_eq_exp]
        congr 1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring

noncomputable def growthConstant : ℝ := Real.log 2 / 4

lemma growthConstant_pos : 0 < growthConstant := by unfold growthConstant; positivity

-- Apply k ≤ 2^(k-1) to the inner series, then m*(n-m) ≤ n^2/4.
lemma logCoeff_exp_bound (n : ℕ) : (logCoeff n : ℝ) ≤
    (n+1:ℝ)^(n+1) * Real.exp (growthConstant * (n:ℝ)^2) := by
  unfold logCoeff
  push_cast
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 n, (n+1:ℝ)^n * Real.exp (growthConstant*(n:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      have hpc := powerCoeff_exp_bound (innerCoeff m) (innerCoeff_nonneg m) n
        (Real.log 2 * m) (-Real.log 2 * m) 0 (by norm_num)
        (fun k hk => by simpa only [zero_mul, add_zero] using
          (innerCoeff_exp_bound m k).trans_eq (congrArg Real.exp (by ring))) m n le_rfl
      have he : Real.log 2 * m * n + -Real.log 2 * m * m ≤ growthConstant*(n:ℝ)^2 := by
        have h := mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
          (sq_nonneg ((n:ℝ) - 2*m))
        unfold growthConstant
        nlinarith
      calc
        _ ≤ (powerCoeff (innerCoeff m) m n : ℝ) :=
          div_le_self (by exact_mod_cast powerCoeff_nonneg _ (innerCoeff_nonneg m) m n)
            (by exact_mod_cast hm1)
        _ ≤ (n+1:ℝ)^m * Real.exp (Real.log 2 * m * n + -Real.log 2 * m * m) := by
          simpa only [zero_mul, add_zero] using hpc
        _ ≤ _ := mul_le_mul
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n+1 by omega) : (1:ℝ) ≤ n+1) hmn)
          (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
    _ ≤ (n+1:ℝ)^(n+1) * Real.exp (growthConstant*(n:ℝ)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hcard : ((n+1-1:ℕ):ℝ) ≤ (n+1:ℝ) := by exact_mod_cast (show n+1-1 ≤ n+1 by omega)
      calc
        _ ≤ (n+1:ℝ) * ((n+1:ℝ)^n * Real.exp (growthConstant*(n:ℝ)^2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by rw [pow_succ (n+1:ℝ) n]; ring

lemma pow_eq_exp (x : ℝ) (hx : 0 < x) (j : ℕ) :
    x^j = Real.exp (Real.log x * j) := by
  rw [mul_comm (Real.log x), Real.exp_nat_mul, Real.exp_log hx]

lemma logCoeff_uniform_bound (N k : ℕ) (hk : k ≤ N) : (logCoeff k : ℝ) ≤
    Real.exp (2*Real.log (N+1)*k + growthConstant*(k:ℝ)^2) := by
  by_cases hk0 : k = 0
  · subst k; simp [logCoeff_zero]
  have hl : Real.log (k+1) ≤ Real.log (N+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  have hln : 0 ≤ Real.log (N+1) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega))
  have hkk : (k+1:ℝ) ≤ 2*k := by exact_mod_cast (show k+1 ≤ 2*k by omega)
  calc
    _ ≤ (k+1:ℝ)^(k+1)*Real.exp (growthConstant*(k:ℝ)^2) := logCoeff_exp_bound k
    _ = Real.exp (((k:ℝ)+1)*Real.log (k+1) + growthConstant*(k:ℝ)^2) := by
      rw [pow_eq_exp _ (by positivity), ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (k+1:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right hkk hln
      nlinarith

lemma powerCoeff_term_le (f : ℕ → ℚ) (hf : ∀ k, 0 ≤ f k) (j n k : ℕ) (hk : k ≤ n) :
    f k * powerCoeff f j (n-k) ≤ powerCoeff f (j+1) n := by
  exact Finset.single_le_sum (fun r hr => mul_nonneg (hf r) (powerCoeff_nonneg f hf j (n-r)))
    (show k ∈ Finset.range (n+1) by simp; omega)

lemma two_pow_le_innerCoeff (m k : ℕ) (hk : 2 ≤ k) : (2:ℚ)^m ≤ innerCoeff m k := by
  simp only [innerCoeff, if_neg (show k ≠ 0 by omega)]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) m

-- Choose j-1 factors of degree 2 and one factor of degree at least 2.
lemma powerCoeff_lower_bound (m j n : ℕ) (hj : 0 < j) (hn : 2*j ≤ n) :
    (2:ℚ)^(m*j) ≤ powerCoeff (innerCoeff m) j n := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j
      simpa only [Nat.zero_add, mul_one, powerCoeff_one] using two_pow_le_innerCoeff m n (by omega)
    · calc
        _ = (2:ℚ)^m * (2:ℚ)^(m*j) := by rw [Nat.mul_succ, pow_add]; ring
        _ ≤ innerCoeff m 2 * powerCoeff (innerCoeff m) j (n-2) :=
          mul_le_mul (two_pow_le_innerCoeff m 2 le_rfl) (ih (n-2) (by omega) (by omega))
            (by positivity) (innerCoeff_nonneg m 2)
        _ ≤ _ := powerCoeff_term_le _ (innerCoeff_nonneg m) j n 2 (by omega)

lemma logCoeff_lower_bound (n m : ℕ) (hm : 0 < m) (hmn : 2*m ≤ n) :
    (2:ℚ)^(m*m)/(m:ℚ) ≤ logCoeff n := by
  calc
    _ ≤ powerCoeff (innerCoeff m) m n / (m:ℚ) :=
      div_le_div_of_nonneg_right (powerCoeff_lower_bound m m n hm hmn) (Nat.cast_nonneg _)
    _ ≤ _ := by
      unfold logCoeff
      exact Finset.single_le_sum
        (fun j hj => div_nonneg (powerCoeff_nonneg _ (innerCoeff_nonneg j) j n) (Nat.cast_nonneg j))
        (show m ∈ Finset.Icc 1 n by simp; omega)

lemma a_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) : 0 < (a n : ℝ) := by
  have hm : 0 < n/2 := by omega
  have h := (logCoeff_lower_bound n (n/2) hm (by omega)).trans (logCoeff_le_a n (by omega))
  have hp : (0:ℚ) < (2:ℚ)^((n/2)*(n/2))/(n/2:ℕ) := by positivity
  exact_mod_cast hp.trans_le h

-- Taking m=floor(n/2) gives the leading quadratic term from below.
lemma log_a_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    growthConstant*(n:ℝ)^2 - Real.log 2 * n - Real.log (n+1) ≤ Real.log (a n : ℝ) := by
  let m := n/2
  have hm : 0 < m := by dsimp [m]; omega
  have hm2 : 2*m ≤ n := by dsimp [m]; omega
  have hm3 : n < 2*(m+1) := by dsimp [m]; omega
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hm2r : 2*(m:ℝ) ≤ n := by exact_mod_cast hm2
  have hm3r : (n:ℝ) < 2*((m:ℝ)+1) := by exact_mod_cast hm3
  have hsq : (n:ℝ)^2 / 4 - n ≤ (m:ℝ)^2 := by
    have hnn : (0:ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg ((n:ℝ)/2-m)]
  have hbound : (2:ℝ)^(m*m)/(m:ℝ) ≤ (a n : ℝ) := by
    have hq := (logCoeff_lower_bound n m hm hm2).trans (logCoeff_le_a n (by omega))
    have hr : (((2:ℚ)^(m*m)/(m:ℚ):ℚ):ℝ) ≤ (a n : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using hr
  have hlog := Real.log_le_log (show 0 < (2:ℝ)^(m*m)/(m:ℝ) by positivity) hbound
  rw [Real.log_div (by positivity) (ne_of_gt hmr), Real.log_pow, Nat.cast_mul] at hlog
  have hlm : Real.log (m:ℝ) ≤ Real.log (n+1) :=
    Real.log_le_log hmr (by exact_mod_cast (show m ≤ n+1 by omega))
  have hmul := mul_le_mul_of_nonneg_left hsq
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold growthConstant
  nlinarith

-- Apply the envelope once more to the outer exponential; factorials only help.
lemma a_exp_upper_bound (n : ℕ) : (a n : ℝ) ≤
    Real.exp ((3*(n:ℝ)+1)*Real.log (n+1) + growthConstant*(n:ℝ)^2) := by
  have hpc := powerCoeff_exp_bound logCoeff logCoeff_nonneg n (2*Real.log (n+1)) 0 growthConstant
    growthConstant_pos.le (fun k hk => by simpa only [add_zero] using logCoeff_uniform_bound n k hk)
  unfold a
  push_cast
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n+1:ℝ)^n *
        Real.exp (2*Real.log (n+1)*n + growthConstant*(n:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _ ≤ (powerCoeff logCoeff j n : ℝ) :=
          div_le_self (by exact_mod_cast powerCoeff_nonneg _ logCoeff_nonneg j n)
            (by exact_mod_cast (show 1 ≤ j.factorial by have := Nat.factorial_pos j; omega))
        _ ≤ (n+1:ℝ)^j * Real.exp (2*Real.log (n+1)*n + growthConstant*(n:ℝ)^2) := by
          simpa only [zero_mul, add_zero] using hpc j n le_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n+1 by omega) : (1:ℝ) ≤ n+1) hjn)
          (Real.exp_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_succ', pow_eq_exp _ (by positivity), ← Real.exp_add]
      congr 1
      push_cast
      ring

lemma log_a_upper_bound (n : ℕ) (hn : 2 ≤ n) : Real.log (a n : ℝ) ≤
    (3*(n:ℝ)+1)*Real.log (n+1) + growthConstant*(n:ℝ)^2 := by
  exact (Real.log_le_iff_le_exp (a_pos_of_two_le n hn)).mpr (a_exp_upper_bound n)

lemma tendsto_log_succ_div : Filter.Tendsto (fun n : ℕ => Real.log (n+1) / (n:ℝ))
    Filter.atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (Filter.tendsto_atTop_add_const_right Filter.atTop (1:ℝ)
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n:ℕ => (n:ℝ)) _ _))
  simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using h

end OMA.A156170Proof

open OMA.A156170Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a156170.main := by
  -- Divide the two logarithmic bounds by n^2 and squeeze.
  have hinv : Filter.Tendsto (fun n : ℕ => 1/(n:ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Filter.Tendsto (fun n : ℕ =>
      growthConstant - Real.log 2 / n - (Real.log (n+1)/n)*(1/(n:ℝ))) Filter.atTop (𝓝 growthConstant) := by
    simpa using (tendsto_const_nhds.sub
      ((tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n:ℕ => (n:ℝ)) _ _).const_div_atTop
        (Real.log 2))).sub (tendsto_log_succ_div.mul hinv)
  have hupp : Filter.Tendsto (fun n : ℕ =>
      growthConstant + (3+1/(n:ℝ))*(Real.log (n+1)/n)) Filter.atTop (𝓝 growthConstant) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.add hinv).mul tendsto_log_succ_div)
  have hnorm : Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ)/(n:ℝ)^2)
      Filter.atTop (𝓝 growthConstant) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      calc
        _ = (growthConstant*(n:ℝ)^2 - Real.log 2*n - Real.log (n+1))/(n:ℝ)^2 := by
          field_simp [hn0]
        _ ≤ _ := div_le_div_of_nonneg_right (log_a_lower_bound n hn) (sq_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      calc
        _ ≤ ((3*(n:ℝ)+1)*Real.log (n+1) + growthConstant*(n:ℝ)^2)/(n:ℝ)^2 :=
          div_le_div_of_nonneg_right (log_a_upper_bound n hn) (sq_nonneg _)
        _ = _ := by field_simp [hn0]; ring
  have h := hnorm.div_const growthConstant
  have heq : (fun n : ℕ => Real.log (a n : ℝ)/(n:ℝ)^2/growthConstant) =
      (fun n : ℕ => Real.log (a n : ℝ)/((n:ℝ)^2*Real.log 2/4)) := by
    funext n
    rw [div_div]
    congr 1
    unfold growthConstant
    ring
  rw [heq] at h
  simpa only [div_self (ne_of_gt growthConstant_pos)] using h
