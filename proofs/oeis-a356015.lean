import OMAStatements.S_oeis_a356015
import Mathlib

namespace OEISA356015Proof

open OMA.S_oeis_a356015
open scoped BigOperators Topology

private lemma mem_Ioc_div_iff {n m k : ℕ} (hm : 1 ≤ m) :
    k ∈ Finset.Ioc (n / (m + 1)) (n / m) ↔ k ∈ Finset.Icc 1 n ∧ n / k = m := by
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    have hkn : k ≤ n := le_trans h2 (Nat.div_le_self n m)
    have hle : m ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hk_pos, mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp h2
    have hlt : n / k < m + 1 := by
      rw [Nat.div_lt_iff_lt_mul hk_pos, mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp h1
    exact ⟨⟨hk_pos, hkn⟩, by omega⟩
  · rintro ⟨⟨hk_pos, _⟩, hdiv⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m), mul_comm]
      exact (Nat.div_lt_iff_lt_mul hk_pos).mp (hdiv ▸ Nat.lt_succ_self m)
    · rw [Nat.le_div_iff_mul_le hm, mul_comm]
      exact (Nat.le_div_iff_mul_le hk_pos).mp hdiv.ge

private noncomputable def g (n m : ℕ) : ℝ :=
  (((m + 1).factorial : ℝ))⁻¹ * ∑ k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)), (k : ℝ)⁻¹

private noncomputable def L (m : ℕ) : ℝ :=
  Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * (((m + 1).factorial : ℝ))⁻¹

private lemma a_div_factorial_eq_tsum (n : ℕ) :
    (a n : ℝ) / (n.factorial : ℝ) = ∑' m : ℕ, g n m := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ha_eq : (a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * (((n / k).factorial : ℝ))⁻¹ := by
    simp only [a, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_one,
      mul_div_cancel_left₀ _ hfac_ne]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div, mul_inv]
  have hmaps : ∀ k ∈ Finset.Icc 1 n, n / k ∈ Finset.Icc 1 n := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hkn hk1, Nat.div_le_self n k⟩
  have hfib : (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * (((n / k).factorial : ℝ))⁻¹) =
      ∑ m ∈ Finset.Icc 1 n,
        ((m.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.Ioc (n / (m + 1)) (n / m), (k : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfilt : (Finset.Icc 1 n).filter (fun k => n / k = m) =
        Finset.Ioc (n / (m + 1)) (n / m) := by
      ext k
      rw [Finset.mem_filter, mem_Ioc_div_iff hm1]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdiv : n / k = m := ((mem_Ioc_div_iff hm1).mp hk).2
    rw [hdiv, mul_comm]
  have hreidx : (∑ m ∈ Finset.Icc 1 n,
        ((m.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.Ioc (n / (m + 1)) (n / m), (k : ℝ)⁻¹) =
      ∑ m ∈ Finset.range n, g n m := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      exact Finset.mem_range.mpr (by omega)
    · intro m1 hm1 m2 hm2 h
      have h1 := (Finset.mem_Icc.mp hm1).1
      have h2 := (Finset.mem_Icc.mp hm2).1
      omega
    · intro j hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      simp only [g, show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
  have hzero : ∀ m ∉ Finset.range n, g n m = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hdiv0 : n / (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [g, hdiv0]
  rw [ha_eq, hfib, hreidx, tsum_eq_sum hzero]

private lemma sum_Ioc_inv_le_two (n m : ℕ) :
    ∑ k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)), (k : ℝ)⁻¹ ≤ 2 := by
  set A := n / (m + 2)
  set B := n / (m + 1)
  have hAB : B < 2 * (A + 1) := by
    have h1 : (m + 1) * B ≤ n := Nat.mul_div_le n (m + 1)
    have h2 : n < (m + 2) * (A + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos (m + 1))
    have h3 : (m + 2) * (A + 1) ≤ (2 * (m + 1)) * (A + 1) :=
      Nat.mul_le_mul_right (A + 1) (by omega)
    have h4 : (m + 1) * B < (m + 1) * (2 * (A + 1)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h4
  have hle_card : ∑ k ∈ Finset.Ioc A B, (k : ℝ)⁻¹ ≤
      ((Finset.Ioc A B).card : ℝ) * ((A + 1 : ℕ) : ℝ)⁻¹ := by
    calc ∑ k ∈ Finset.Ioc A B, (k : ℝ)⁻¹
        ≤ ∑ _k ∈ Finset.Ioc A B, ((A + 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_ge : A + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
          exact inv_anti₀ (by positivity) (by exact_mod_cast hk_ge)
      _ = ((Finset.Ioc A B).card : ℝ) * ((A + 1 : ℕ) : ℝ)⁻¹ := by
          simp [nsmul_eq_mul]
  have hcard : (Finset.Ioc A B).card ≤ 2 * (A + 1) := by
    rw [Nat.card_Ioc]
    omega
  calc ∑ k ∈ Finset.Ioc A B, (k : ℝ)⁻¹
      ≤ ((Finset.Ioc A B).card : ℝ) * ((A + 1 : ℕ) : ℝ)⁻¹ := hle_card
    _ ≤ ((2 * (A + 1) : ℕ) : ℝ) * ((A + 1 : ℕ) : ℝ)⁻¹ := by
        gcongr
    _ = 2 := by
        have hne : ((A + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]

private lemma g_nonneg (n m : ℕ) : 0 ≤ g n m := by
  dsimp [g]
  positivity

private lemma norm_g_le (n m : ℕ) :
    ‖g n m‖ ≤ (2 : ℝ) * (((m + 1).factorial : ℝ))⁻¹ := by
  rw [Real.norm_of_nonneg (g_nonneg n m)]
  calc g n m
      = (((m + 1).factorial : ℝ))⁻¹ * ∑ k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)), (k : ℝ)⁻¹ := rfl
    _ ≤ (((m + 1).factorial : ℝ))⁻¹ * 2 := by
        gcongr
        exact sum_Ioc_inv_le_two n m
    _ = (2 : ℝ) * (((m + 1).factorial : ℝ))⁻¹ := mul_comm _ _

private lemma summable_bound : Summable (fun m : ℕ => (2 : ℝ) * (((m + 1).factorial : ℝ))⁻¹) := by
  have hs := (Real.summable_pow_div_factorial 1).comp_injective Nat.succ_injective
  have hs' : Summable (fun m : ℕ => (((m + 1).factorial : ℝ))⁻¹) := by
    refine hs.congr fun m => ?_
    dsimp
    rw [one_pow, one_div]
  exact hs'.mul_left 2

private lemma sum_Ioc_sub_right (h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (h (k + 1) - h k) = h (b + 1) - h (a + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hmem : b + 1 ∉ Finset.Ioc a b := by simp
    have hins : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem, ih]
    ring

private lemma sum_Ioc_sub_left (h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (h k - h (k - 1)) = h b - h a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hmem : b + 1 ∉ Finset.Ioc a b := by simp
    have hins : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma tendsto_div_cast_atTop (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 ((d : ℝ)⁻¹)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmod : Filter.Tendsto (fun n : ℕ => ((n % d : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ h1
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
    calc ((n % d : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ))
        ≤ (d : ℝ) / ((d : ℝ) * (n : ℝ)) := by gcongr
      _ = (1 : ℝ) / (n : ℝ) := by field_simp [hd_pos.ne', hn_pos.ne']
  have hsub : Filter.Tendsto (fun n : ℕ => (d : ℝ)⁻¹ - ((n % d : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))
      Filter.atTop (𝓝 ((d : ℝ)⁻¹ - 0)) := tendsto_const_nhds.sub hmod
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  field_simp [hd_pos.ne', hn_pos.ne']
  linarith

private lemma tendsto_div_succ_cast_atTop (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => ((n / d + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 ((d : ℝ)⁻¹)) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hadd := (tendsto_div_cast_atTop d hd).add h1
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  push_cast
  ring

private lemma tendsto_g_atTop (m : ℕ) :
    Filter.Tendsto (fun n : ℕ => g n m) Filter.atTop (𝓝 (L m)) := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hlim_ratio : ((m + 1 : ℕ) : ℝ)⁻¹ / ((m + 2 : ℕ) : ℝ)⁻¹ = 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by
    field_simp [hm1_pos.ne', hm2_pos.ne']
    push_cast
    ring
  have hlo : Filter.Tendsto
      (fun n : ℕ => Real.log (((n / (m + 1) + 1 : ℕ) : ℝ) / ((n / (m + 2) + 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 (Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹))) := by
    have hq := (tendsto_div_succ_cast_atTop (m + 1) (by omega)).div
      (tendsto_div_succ_cast_atTop (m + 2) (by omega)) (by positivity)
    rw [hlim_ratio] at hq
    have hcont : ContinuousAt Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) :=
      Real.continuousAt_log (by positivity)
    have hc := hcont.tendsto.comp hq
    refine hc.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [(· ∘ ·), Pi.div_def]
    congr 1
    field_simp [hn_ne]
  have hhi : Filter.Tendsto
      (fun n : ℕ => Real.log (((n / (m + 1) : ℕ) : ℝ) / ((n / (m + 2) : ℕ) : ℝ)))
      Filter.atTop (𝓝 (Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹))) := by
    have hq := (tendsto_div_cast_atTop (m + 1) (by omega)).div
      (tendsto_div_cast_atTop (m + 2) (by omega)) (by positivity)
    rw [hlim_ratio] at hq
    have hcont : ContinuousAt Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) :=
      Real.continuousAt_log (by positivity)
    have hc := hcont.tendsto.comp hq
    refine hc.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨m + 2, fun n hn => hn⟩] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA_ne : ((n / (m + 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos hn (by omega)).ne'
    dsimp only [(· ∘ ·), Pi.div_def]
    congr 1
    field_simp [hn_ne, hA_ne]
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)), (k : ℝ)⁻¹)
      Filter.atTop (𝓝 (Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨m + 2, fun n hn => hn⟩] with n hn
      set A := n / (m + 2)
      set B := n / (m + 1)
      have hA1 : 1 ≤ A := Nat.div_pos hn (by omega)
      have hAB : A ≤ B := Nat.div_le_div_left (by omega) (by omega)
      have htele : ∑ k ∈ Finset.Ioc A B, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
          Real.log (((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) := by
        rw [sum_Ioc_sub_right (fun k => Real.log (k : ℝ)) hAB,
          Real.log_div (by positivity) (by positivity)]
      rw [← htele]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := le_trans hA1 (Nat.le_of_lt (Finset.mem_Ioc.mp hk).1)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
          Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
        (Real.log_div (by positivity) hk_pos.ne').symm
      rw [hstep]
      have hbound := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
      have hsimp : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
        push_cast
        field_simp [hk_pos.ne']
        ring
      linarith
    · filter_upwards [Filter.eventually_atTop.mpr ⟨m + 2, fun n hn => hn⟩] with n hn
      set A := n / (m + 2)
      set B := n / (m + 1)
      have hA1 : 1 ≤ A := Nat.div_pos hn (by omega)
      have hAB : A ≤ B := Nat.div_le_div_left (by omega) (by omega)
      have htele : ∑ k ∈ Finset.Ioc A B, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
          Real.log ((B : ℕ) : ℝ) / ((1 : ℝ)) - Real.log ((A : ℕ) : ℝ) := by
        rw [sum_Ioc_sub_left (fun k => Real.log (k : ℝ)) hAB, div_one]
      have hdiv_log : Real.log (((B : ℕ) : ℝ) / ((A : ℕ) : ℝ)) =
          Real.log ((B : ℕ) : ℝ) - Real.log ((A : ℕ) : ℝ) :=
        Real.log_div (by exact_mod_cast (show 0 < B by omega).ne')
          (by exact_mod_cast (show 0 < A by omega).ne')
      rw [hdiv_log, ← div_one (Real.log (B : ℝ)), ← htele]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hstep : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) =
          Real.log ((k - 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
        Real.log_div hk1_pos.ne' hk_pos.ne'
      have hbound := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / (k : ℝ))
      have hsimp : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(k : ℝ)⁻¹ := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hk_pos.ne']
        ring
      linarith
  have hg := hsum.const_mul (((m + 1).factorial : ℝ))⁻¹
  simpa [g, L, mul_comm] using hg

private lemma summable_L : Summable L := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) summable_bound
  · dsimp [L]
    have hlog : 0 ≤ Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  · have hlog : Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) ≤ 2 := by
      have h1 : Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hb := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ)⁻¹)
        linarith
      have h2 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
      linarith
    calc L m = Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * (((m + 1).factorial : ℝ))⁻¹ := rfl
      _ ≤ 2 * (((m + 1).factorial : ℝ))⁻¹ := by gcongr

private noncomputable def c : ℝ := ∑' m : ℕ, L m

private lemma log_one_add_inv_bounds {r K : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (r : ℝ) + 1)) ^ (2 * k + 1)) ≤
      Real.log (1 + (r : ℝ)⁻¹) ∧
    Real.log (1 + (r : ℝ)⁻¹) ≤
      (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (r : ℝ) + 1)) ^ (2 * k + 1)) +
        (2 : ℝ) / ((2 * (K : ℝ) + 1) * (1 - (1 / (2 * (r : ℝ) + 1)) ^ 2)) *
          (1 / (2 * (r : ℝ) + 1)) ^ (2 * K + 1) := by
  set q : ℝ := 1 / (2 * (r : ℝ) + 1)
  let u : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * q ^ (2 * k + 1)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity)]
    linarith
  have hu : HasSum u (Real.log (1 + (r : ℝ)⁻¹)) := by
    convert Real.hasSum_log_one_add_inv hr_pos using 1
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k => by dsimp [u]; positivity
  constructor
  · rw [← hu.tsum_eq]
    exact hu.summable.sum_le_tsum (Finset.range K) (fun k _ => hu_nonneg k)
  · have hsplit : Real.log (1 + (r : ℝ)⁻¹) = (∑ k ∈ Finset.range K, u k) + ∑' j : ℕ, u (j + K) := by
      rw [← hu.tsum_eq, ← hu.summable.sum_add_tsum_nat_add K]
    rw [hsplit]
    gcongr
    set C : ℝ := (2 : ℝ) * (1 / (2 * (K : ℝ) + 1)) * q ^ (2 * K + 1)
    have hgeom : HasSum (fun j : ℕ => C * (q ^ 2) ^ j) (C * (1 - q ^ 2)⁻¹) := by
      refine (hasSum_geometric_of_lt_one (by positivity) ?_).mul_left C
      nlinarith
    have hle_term : ∀ j : ℕ, u (j + K) ≤ C * (q ^ 2) ^ j := by
      intro j
      dsimp [u, C]
      have hden : 1 / (2 * ((j + K : ℕ) : ℝ) + 1) ≤ 1 / (2 * (K : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
      have hpow : q ^ (2 * (j + K) + 1) = q ^ (2 * K + 1) * (q ^ 2) ^ j := by
        rw [show 2 * (j + K) + 1 = (2 * K + 1) + 2 * j by ring, pow_add, pow_mul]
      rw [hpow]
      calc (2 : ℝ) * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * (q ^ (2 * K + 1) * (q ^ 2) ^ j)
          ≤ (2 : ℝ) * (1 / (2 * (K : ℝ) + 1)) * (q ^ (2 * K + 1) * (q ^ 2) ^ j) := by
            gcongr
        _ = (2 : ℝ) * (1 / (2 * (K : ℝ) + 1)) * q ^ (2 * K + 1) * (q ^ 2) ^ j := by ring
    have hsum_tail : ∑' j : ℕ, u (j + K) ≤ C * (1 - q ^ 2)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact (hu.summable.comp_injective (add_left_injective K)).tsum_le_tsum hle_term hgeom.summable
    have hC_eq : C * (1 - q ^ 2)⁻¹ = (2 : ℝ) / ((2 * (K : ℝ) + 1) * (1 - q ^ 2)) * q ^ (2 * K + 1) := by
      have hq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
      dsimp [C]
      field_simp [hq2]
    linarith

private def KOf : ℕ → ℕ
  | 0 => 11
  | 1 => 7
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | _ => 1

private def logLoQ (r K : ℕ) : ℚ :=
  ∑ k ∈ Finset.range K,
    (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (1 / (2 * (r : ℚ) + 1)) ^ (2 * k + 1)

private def logHiQ (r K : ℕ) : ℚ :=
  logLoQ r K +
    (2 : ℚ) / ((2 * (K : ℚ) + 1) * (1 - (1 / (2 * (r : ℚ) + 1)) ^ 2)) *
      (1 / (2 * (r : ℚ) + 1)) ^ (2 * K + 1)

private def loTermQ (m : ℕ) : ℚ := logLoQ (m + 1) (KOf m) / ((m + 1).factorial : ℚ)

private def hiTermQ (m : ℕ) : ℚ := logHiQ (m + 1) (KOf m) / ((m + 1).factorial : ℚ)

private lemma loTermQ_le_L (m : ℕ) : ((loTermQ m : ℚ) : ℝ) ≤ L m := by
  have hb := (log_one_add_inv_bounds (r := m + 1) (K := KOf m) (by omega)).1
  have hcast : ((logLoQ (m + 1) (KOf m) : ℚ) : ℝ) =
      ∑ k ∈ Finset.range (KOf m),
        (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ (2 * k + 1) := by
    simp only [logLoQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_pow]
  rw [loTermQ, Rat.cast_div, Rat.cast_natCast, div_eq_mul_inv]
  dsimp [L]
  gcongr
  rwa [hcast]

private lemma L_le_hiTermQ (m : ℕ) : L m ≤ ((hiTermQ m : ℚ) : ℝ) := by
  have hb := (log_one_add_inv_bounds (r := m + 1) (K := KOf m) (by omega)).2
  have hcast_lo : ((logLoQ (m + 1) (KOf m) : ℚ) : ℝ) =
      ∑ k ∈ Finset.range (KOf m),
        (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ (2 * k + 1) := by
    simp only [logLoQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_pow]
  have hcast : ((logHiQ (m + 1) (KOf m) : ℚ) : ℝ) =
      (∑ k ∈ Finset.range (KOf m),
        (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ (2 * k + 1)) +
        (2 : ℝ) / ((2 * ((KOf m : ℕ) : ℝ) + 1) * (1 - (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2)) *
          (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ (2 * KOf m + 1) := by
    simp only [logHiQ, Rat.cast_add, hcast_lo, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
  rw [hiTermQ, Rat.cast_div, Rat.cast_natCast, div_eq_mul_inv]
  dsimp [L]
  gcongr
  rwa [hcast]

private lemma factorial_add_thirteen_ge (k : ℕ) :
    (13 : ℕ).factorial * 14 ^ k ≤ (k + 13).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 13 = (k + 13) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc (13 : ℕ).factorial * (14 ^ k * 14)
        = 14 * ((13 : ℕ).factorial * 14 ^ k) := by ring
      _ ≤ (k + 13 + 1) * (k + 13).factorial := Nat.mul_le_mul (by omega) ih

private lemma tail_le :
    ∑' k : ℕ, L (k + 12) ≤ ((14 : ℚ) / (13 * 13 * Nat.factorial 13) : ℚ) := by
  let B : ℝ := ((13 * (13 : ℕ).factorial : ℕ) : ℝ)⁻¹
  have hgeom : HasSum (fun k : ℕ => B * ((1 / 14 : ℝ)) ^ k) (B * (1 - 1 / 14 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left B
  have hterm : ∀ k : ℕ, L (k + 12) ≤ B * ((1 / 14 : ℝ)) ^ k := by
    intro k
    have hlog : Real.log (1 + ((k + 12 + 1 : ℕ) : ℝ)⁻¹) ≤ (13 : ℝ)⁻¹ := by
      have h1 : Real.log (1 + ((k + 12 + 1 : ℕ) : ℝ)⁻¹) ≤ ((k + 12 + 1 : ℕ) : ℝ)⁻¹ := by
        have hb := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + ((k + 12 + 1 : ℕ) : ℝ)⁻¹)
        linarith
      have h2 : ((k + 12 + 1 : ℕ) : ℝ)⁻¹ ≤ (13 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 13 ≤ k + 12 + 1))
      linarith
    have hfac : (((13 : ℕ).factorial * 14 ^ k : ℕ) : ℝ) ≤ ((k + 12 + 1).factorial : ℝ) := by
      exact_mod_cast factorial_add_thirteen_ge k
    have hinv_fac : (((k + 12 + 1).factorial : ℝ))⁻¹ ≤ (((13 : ℕ).factorial : ℝ))⁻¹ * ((1 / 14 : ℝ)) ^ k := by
      have h1 : (((k + 12 + 1).factorial : ℝ))⁻¹ ≤ (((13 : ℕ).factorial * 14 ^ k : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hfac
      refine h1.trans_eq ?_
      push_cast
      rw [mul_inv, one_div, inv_pow]
    calc L (k + 12)
        = Real.log (1 + ((k + 12 + 1 : ℕ) : ℝ)⁻¹) * (((k + 12 + 1).factorial : ℝ))⁻¹ := rfl
      _ ≤ (13 : ℝ)⁻¹ * ((((13 : ℕ).factorial : ℝ))⁻¹ * ((1 / 14 : ℝ)) ^ k) := by
          refine mul_le_mul hlog hinv_fac (by positivity) (by positivity)
      _ = B * ((1 / 14 : ℝ)) ^ k := by
          dsimp [B]
          push_cast
          ring
  have hsum_le : ∑' k : ℕ, L (k + 12) ≤ B * (1 - 1 / 14 : ℝ)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact (summable_L.comp_injective (add_left_injective 12)).tsum_le_tsum hterm hgeom.summable
  have hB_eq : B * (1 - 1 / 14 : ℝ)⁻¹ = ((14 : ℚ) / (13 * 13 * Nat.factorial 13) : ℚ) := by
    dsimp [B]
    push_cast
    ring
  linarith

private lemma c_bounds : (0.95488757 : ℝ) ≤ c ∧ c ≤ (0.95488758 : ℝ) := by
  have hsplit : c = (∑ m ∈ Finset.range 12, L m) + ∑' k : ℕ, L (k + 12) := by
    dsimp [c]
    exact (summable_L.sum_add_tsum_nat_add 12).symm
  have htail_nonneg : 0 ≤ ∑' k : ℕ, L (k + 12) := by
    refine tsum_nonneg fun k => ?_
    dsimp [L]
    have hlog : 0 ≤ Real.log (1 + ((k + 12 + 1 : ℕ) : ℝ)⁻¹) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  have hlo_sum : ((∑ m ∈ Finset.range 12, loTermQ m : ℚ) : ℝ) ≤ ∑ m ∈ Finset.range 12, L m := by
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun m _ => loTermQ_le_L m
  have hhi_sum : ∑ m ∈ Finset.range 12, L m ≤ ((∑ m ∈ Finset.range 12, hiTermQ m : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun m _ => L_le_hiTermQ m
  have hlo_q : (95488757 / 10 ^ 8 : ℚ) ≤ ∑ m ∈ Finset.range 12, loTermQ m := by
    norm_num [Finset.sum_range_succ, loTermQ, logLoQ, KOf]
  have hhi_q : (∑ m ∈ Finset.range 12, hiTermQ m) + (14 : ℚ) / (13 * 13 * Nat.factorial 13) ≤
      (95488758 / 10 ^ 8 : ℚ) := by
    norm_num [Finset.sum_range_succ, hiTermQ, logHiQ, logLoQ, KOf]
  have hlo_r : (0.95488757 : ℝ) ≤ ((∑ m ∈ Finset.range 12, loTermQ m : ℚ) : ℝ) := by
    have : ((95488757 / 10 ^ 8 : ℚ) : ℝ) = (0.95488757 : ℝ) := by norm_num
    rw [← this]
    exact_mod_cast hlo_q
  have hhi_r : ((∑ m ∈ Finset.range 12, hiTermQ m +
      (14 : ℚ) / (13 * 13 * Nat.factorial 13) : ℚ) : ℝ) ≤ (0.95488758 : ℝ) := by
    have : ((95488758 / 10 ^ 8 : ℚ) : ℝ) = (0.95488758 : ℝ) := by norm_num
    rw [← this]
    exact_mod_cast hhi_q
  have hhi_r' : ((∑ m ∈ Finset.range 12, hiTermQ m : ℚ) : ℝ) +
      ((14 : ℚ) / (13 * 13 * Nat.factorial 13) : ℚ) ≤ (0.95488758 : ℝ) := by
    simpa [Rat.cast_add] using hhi_r
  constructor
  · linarith
  · have := tail_le
    linarith

private lemma tendsto_div_factorial_c :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n.factorial : ℝ)) Filter.atTop (𝓝 c) := by
  have hdom : Filter.Tendsto (fun n : ℕ => ∑' m : ℕ, g n m) Filter.atTop (𝓝 (∑' m : ℕ, L m)) :=
    tendsto_tsum_of_dominated_convergence summable_bound tendsto_g_atTop
      (Filter.Eventually.of_forall norm_g_le)
  refine hdom.congr' ?_
  filter_upwards with n
  exact (a_div_factorial_eq_tsum n).symm

end OEISA356015Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356015.main := by
  refine ⟨OEISA356015Proof.c, OEISA356015Proof.c_bounds.1, OEISA356015Proof.c_bounds.2, ?_⟩
  have hc_ne : OEISA356015Proof.c ≠ 0 := by linarith [OEISA356015Proof.c_bounds.1]
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Filter.Tendsto
      (fun n : ℕ => (OMA.S_oeis_a356015.a n : ℝ) / (n.factorial : ℝ) / OEISA356015Proof.c)
      Filter.atTop (nhds (OEISA356015Proof.c / OEISA356015Proof.c)) :=
    OEISA356015Proof.tendsto_div_factorial_c.div_const OEISA356015Proof.c
  rw [div_self hc_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards with n
  dsimp [Pi.div_def]
  ring
