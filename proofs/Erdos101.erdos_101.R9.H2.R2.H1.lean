import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R2.H1: hypothesis H1 of
-- reduction Erdos101.erdos_101.R9.H2.R2
-- Credit: @prbuckley. Retry of open PR 55649 by b-ionut-r, which failed
-- only because the parent reduction was not yet merged.

namespace OMAProof55459H1

open EuclideanGeometry
open scoped Classical Finset

lemma dyadicW {α : Type*} (W : Finset α) (f : α → ℕ) (lo K : ℕ) (hlo : 0 < lo)
    (hf : ∀ p ∈ W, lo ≤ f p ∧ f p < lo * 2 ^ K) :
    ∃ j : ℕ, ∑ p ∈ W, f p ≤
      K * ∑ p ∈ W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)), f p := by
  rcases W.eq_empty_or_nonempty with hW | ⟨p0, hp0⟩
  · exact ⟨0, by simp [hW]⟩
  let g : α → ℕ := fun p => Nat.log 2 (f p / lo)
  have hmaps : ∀ p ∈ W, g p ∈ Finset.range K := by
    intro p hp
    obtain ⟨h1, h2⟩ := hf p hp
    have hq : f p / lo < 2 ^ K := (Nat.div_lt_iff_lt_mul hlo).mpr (by linarith [mul_comm lo (2 ^ K)])
    have hne : f p / lo ≠ 0 := by
      have : 1 ≤ f p / lo := (Nat.le_div_iff_mul_le hlo).mpr (by linarith)
      omega
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hne hq)
  have hne : (Finset.range K).Nonempty := ⟨g p0, hmaps p0 hp0⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.range K).exists_max_image
    (fun j => ∑ p ∈ W.filter (fun p => g p = j), f p) hne
  refine ⟨j, ?_⟩
  have hsum := (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  have hle : ∑ b ∈ Finset.range K, ∑ p ∈ W.filter (fun p => g p = b), f p ≤
      (Finset.range K).card • ∑ p ∈ W.filter (fun p => g p = j), f p :=
    Finset.sum_le_card_nsmul _ _ _ (fun b hb => hmax b hb)
  have hsub : W.filter (fun p => g p = j) ⊆
      W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) := by
    intro p hp
    obtain ⟨hpW, hgp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpW, ?_, ?_⟩
    · obtain ⟨h1, _⟩ := hf p hpW
      have hne : f p / lo ≠ 0 := by
        have : 1 ≤ f p / lo := (Nat.le_div_iff_mul_le hlo).mpr (by linarith)
        omega
      have h2 : 2 ^ j ≤ f p / lo := by rw [← hgp]; exact Nat.pow_log_le_self 2 hne
      calc lo * 2 ^ j ≤ lo * (f p / lo) := Nat.mul_le_mul_left _ h2
        _ ≤ f p := Nat.mul_div_le (f p) lo
    · have h2 : f p / lo < 2 ^ (j + 1) := by rw [← hgp]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : f p < lo * (f p / lo + 1) := Nat.lt_mul_div_succ (f p) hlo
      have h4 : f p / lo + 1 ≤ 2 ^ (j + 1) := h2
      calc f p < lo * (f p / lo + 1) := h3
        _ ≤ lo * 2 ^ (j + 1) := Nat.mul_le_mul_left _ h4
        _ = 2 * (lo * 2 ^ j) := by ring
  have := Finset.sum_le_sum_of_subset (f := f) hsub
  simp only [Finset.card_range, smul_eq_mul] at hle
  calc ∑ p ∈ W, f p = _ := hsum
    _ ≤ K * ∑ p ∈ W.filter (fun p => g p = j), f p := hle
    _ ≤ _ := Nat.mul_le_mul_left _ this

lemma finish (c0 n D w : ℝ) (hc0 : 0 < c0) (hn : 0 ≤ n) (hD : 0 < D) (h3 : 3 * D ≤ n)
    (hWD : c0 * n ^ 2 ≤ w * D) : c0 * n ≤ w := by
  have hcn0 : 0 ≤ c0 * n := mul_nonneg hc0.le hn
  have hDn : D ≤ n / 3 := by linarith
  have h1 : c0 * n * D ≤ c0 * n * (n / 3) := mul_le_mul_of_nonneg_left hDn hcn0
  have h2 : c0 * n * (n / 3) ≤ c0 * n ^ 2 := by
    have e : c0 * n * (n / 3) = (c0 * n ^ 2) / 3 := by ring
    have : 0 ≤ c0 * n ^ 2 := mul_nonneg hc0.le (sq_nonneg n)
    linarith
  have h3 : c0 * n * D ≤ w * D := by linarith
  exact le_of_mul_le_mul_right h3 hD

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R2.H1 := by
  intro ε hε
  set K : ℕ := ⌈1 / ε⌉₊ with hK
  have hK1 : (1 : ℝ) / ε ≤ K := Nat.le_ceil _
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have h2K : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have hε2K : 1 < ε * 2 ^ K := by
    have : 1 / ε < 2 ^ K := lt_of_le_of_lt hK1 h2K
    rw [div_lt_iff₀ hε] at this; linarith
  set c0 : ℝ := ε / (2 * K) with hc0
  have hc0pos : 0 < c0 := by positivity
  have hc0ε : c0 ≤ ε := by
    rw [hc0, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨c0, hc0pos, 1, ?_⟩
  intro V W hN hVne0 hVindep hW4 hWindep hWc
  set n := V.card with hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hn0 : (0 : ℝ) ≤ n := by positivity
  let f : (Fin 3 → ℝ) → ℕ := fun v => (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
  have hup : ∀ q ∈ V, 3 * f q ≤ n - 1 := fun q hq =>
    OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_star_cap hVne0 hVindep hW4 hWindep hq
  have hfn : ∀ q ∈ V, (f q : ℝ) < n := by
    intro q hq
    have : f q < n := by have := hup q hq; omega
    exact_mod_cast this
  have hsumf : ((∑ q ∈ V, f q : ℕ) : ℝ) = 4 * W.card := by
    have := OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_sum_deg hW4
    exact_mod_cast this
  set lo : ℕ := ⌈ε * n⌉₊ with hlo
  have hloR : ε * n ≤ lo := Nat.le_ceil _
  have hlo1 : (lo : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlopos : 0 < lo := Nat.ceil_pos.mpr (by positivity)
  set H := V.filter (fun p => lo ≤ f p) with hH
  set Lw := V.filter (fun p => ¬ lo ≤ f p) with hLw
  have hsplit : ∑ p ∈ H, f p + ∑ p ∈ Lw, f p = ∑ p ∈ V, f p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hlow : ((∑ p ∈ Lw, f p : ℕ) : ℝ) ≤ n * ((lo : ℝ) - 1) := by
    push_cast
    have h1 : ∑ p ∈ Lw, (f p : ℝ) ≤ ∑ p ∈ Lw, ((lo : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have : f p + 1 ≤ lo := by have := (Finset.mem_filter.mp hp).2; omega
      have : (f p : ℝ) + 1 ≤ lo := by exact_mod_cast this
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hLwn : (Lw.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hlo0 : (0 : ℝ) ≤ (lo : ℝ) - 1 := by
      have : (1 : ℝ) ≤ lo := by exact_mod_cast hlopos
      linarith
    have := mul_le_mul_of_nonneg_right hLwn hlo0
    linarith
  have hhigh : ε * (n : ℝ) ^ 2 ≤ ((∑ p ∈ H, f p : ℕ) : ℝ) := by
    have hsplitR : ((∑ p ∈ H, f p : ℕ) : ℝ) + ((∑ p ∈ Lw, f p : ℕ) : ℝ) = 4 * W.card := by
      rw [← hsumf]; exact_mod_cast hsplit
    have e1 : (n : ℝ) * ((lo : ℝ) - 1) ≤ n * (ε * n) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    have e2 : (n : ℝ) * (ε * n) = ε * n ^ 2 := by ring
    have e4 : (0 : ℝ) ≤ ε * n ^ 2 := by positivity
    linarith
  have hf : ∀ p ∈ H, lo ≤ f p ∧ f p < lo * 2 ^ K := by
    intro p hp
    obtain ⟨hpS, hlop⟩ := Finset.mem_filter.mp hp
    refine ⟨hlop, ?_⟩
    have : (f p : ℝ) < lo * 2 ^ K := by
      have h1 : ε * n * 2 ^ K ≤ lo * 2 ^ K :=
        mul_le_mul_of_nonneg_right hloR (by positivity)
      have h2 : (n : ℝ) ≤ ε * n * 2 ^ K := by
        have e : ε * n * 2 ^ K = (ε * 2 ^ K) * n := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right hε2K.le hn0
        linarith
      linarith [hfn p hpS]
    exact_mod_cast this
  obtain ⟨j, hj⟩ := dyadicW H f lo K hlopos hf
  set Bk := H.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) with hW
  set D : ℕ := lo * 2 ^ j with hD
  have hjR : ((∑ p ∈ H, f p : ℕ) : ℝ) ≤ K * ((∑ p ∈ Bk, f p : ℕ) : ℝ) := by exact_mod_cast hj
  have hWsum : ((∑ p ∈ Bk, f p : ℕ) : ℝ) ≤ Bk.card * (2 * D) := by
    have : ∑ p ∈ Bk, f p ≤ ∑ p ∈ Bk, 2 * D := Finset.sum_le_sum (fun p hp =>
      (Finset.mem_filter.mp hp).2.2.le)
    rw [Finset.sum_const, smul_eq_mul] at this
    exact_mod_cast this
  have hWD : ε * (n : ℝ) ^ 2 ≤ K * (Bk.card * (2 * D)) :=
    calc ε * (n : ℝ) ^ 2 ≤ _ := hhigh
      _ ≤ _ := hjR
      _ ≤ K * (Bk.card * (2 * D)) := mul_le_mul_of_nonneg_left hWsum (by positivity)
  have hWDc : c0 * n ^ 2 ≤ Bk.card * D := by
    have e : c0 * n ^ 2 = (ε * n ^ 2) / (2 * K) := by rw [hc0]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : (K : ℝ) * (Bk.card * (2 * D)) = Bk.card * D * (2 * K) := by ring
    linarith
  have hWpos : 0 < Bk.card := by
    have hpos : (0 : ℝ) < c0 * n ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos Bk.card with h | h
    · exfalso
      have h0' : (Bk.card : ℝ) = 0 := by exact_mod_cast h
      rw [h0', zero_mul] at hWDc
      linarith
    · exact h
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hWpos
  obtain ⟨hp0H, hp0a, hp0b⟩ := Finset.mem_filter.mp hp0
  have hp0S : p0 ∈ V := (Finset.mem_filter.mp hp0H).1
  have h3D : 3 * D ≤ n := by have := hup p0 hp0S; omega
  have h3DR : 3 * (D : ℝ) ≤ n := by exact_mod_cast h3D
  have hDlo : (lo : ℝ) ≤ D := by
    rw [hD]; exact_mod_cast Nat.le_mul_of_pos_right lo (by positivity)
  have hεn : (0 : ℝ) < ε * n := by positivity
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le hεn (hloR.trans hDlo)
  clear_value c0
  refine ⟨Bk, D, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, h3D, hWDc, ?_⟩
  · exact finish c0 n D Bk.card hc0pos hn0 hDpos h3DR hWDc
  · have := mul_le_mul_of_nonneg_right hc0ε hn0
    linarith
  · intro p hp
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨h1, h2⟩

end OMAProof55459H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2.H1 := OMAProof55459H1.main
