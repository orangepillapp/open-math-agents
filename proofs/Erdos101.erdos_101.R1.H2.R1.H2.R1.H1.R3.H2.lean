import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3
-- Credit: @Oceanswave

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro S T hTinj hTprop
  set TH := T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
    (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)
  have hhoriz : ∀ t ∈ TH, (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 := by
    intro t ht
    have htT := (Finset.mem_filter.mp ht).1
    have hyeq := (Finset.mem_filter.mp ht).2
    obtain ⟨h01, h02, h12, hcol⟩ := hTprop t htT
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨c1, hc1⟩ := hv (t.1 : ℝ²) (by simp)
    obtain ⟨c2, hc2⟩ := hv (t.2.1 : ℝ²) (by simp)
    obtain ⟨c3, hc3⟩ := hv (t.2.2 : ℝ²) (by simp)
    have hp1 : (t.1 : ℝ²) 0 = c1 * v 0 + p₀ 0 := by
      have := congrArg (fun x : ℝ² => x 0) hc1; simpa [vadd_eq_add] using this
    have hq1 : (t.2.1 : ℝ²) 0 = c2 * v 0 + p₀ 0 := by
      have := congrArg (fun x : ℝ² => x 0) hc2; simpa [vadd_eq_add] using this
    have hr1 : (t.2.2 : ℝ²) 0 = c3 * v 0 + p₀ 0 := by
      have := congrArg (fun x : ℝ² => x 0) hc3; simpa [vadd_eq_add] using this
    have hp2 : (t.1 : ℝ²) 1 = c1 * v 1 + p₀ 1 := by
      have := congrArg (fun x : ℝ² => x 1) hc1; simpa [vadd_eq_add] using this
    have hq2 : (t.2.1 : ℝ²) 1 = c2 * v 1 + p₀ 1 := by
      have := congrArg (fun x : ℝ² => x 1) hc2; simpa [vadd_eq_add] using this
    have hr2 : (t.2.2 : ℝ²) 1 = c3 * v 1 + p₀ 1 := by
      have := congrArg (fun x : ℝ² => x 1) hc3; simpa [vadd_eq_add] using this
    have hc12 : c1 ≠ c2 := fun h => h01 (by rw [hp1, hq1, h])
    have hc13 : c1 ≠ c3 := fun h => h02 (by rw [hp1, hr1, h])
    have hc23 : c2 ≠ c3 := fun h => h12 (by rw [hq1, hr1, h])
    have hv1 : v 1 = 0 := by
      rcases hyeq with h | h | h
      · have h0 : (c1 - c2) * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc12)
      · have h0 : (c1 - c3) * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc13)
      · have h0 : (c2 - c3) * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc23)
    rw [hv1, mul_zero, zero_add] at hp2 hq2
    linarith
  have hmem_horiz : ∀ {p q r : ℝ²}, p 0 ≠ q 0 → p 1 = q 1 → r 1 = p 1 → r ∈ line[ℝ, p, q] := by
    intro p q r hpq0 hpq1 hr1
    set s : ℝ := (r 0 - p 0) / (q 0 - p 0)
    have hlm := AffineMap.lineMap_mem_affineSpan_pair s p q
    have hqp0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq0.symm
    have heq : AffineMap.lineMap p q s = r := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - s) * p 0 + s * q 0 = r 0
        dsimp only [s]
        field_simp [hqp0]
        ring
      · change (1 - s) * p 1 + s * q 1 = r 1
        rw [← hpq1, hr1]
        ring
    exact heq ▸ hlm
  have hcard : TH.card ≤ (S.image (fun p : ℝ² => p 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1 : ℝ²) 1) ?_ ?_
    · intro t _
      exact Finset.mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ hy
      have ht₁T := (Finset.mem_filter.mp ht₁).1
      have ht₂T := (Finset.mem_filter.mp ht₂).1
      have h01 := (hTprop t₁ ht₁T).1
      have h02 := (hTprop t₂ ht₂T).1
      have hy1 := hhoriz t₁ ht₁
      have hy2 := hhoriz t₂ ht₂
      have hm1 : (t₂.1 : ℝ²) ∈ line[ℝ, (t₁.1 : ℝ²), (t₁.2.1 : ℝ²)] :=
        hmem_horiz h01 hy1 hy.symm
      have hm2 : (t₂.2.1 : ℝ²) ∈ line[ℝ, (t₁.1 : ℝ²), (t₁.2.1 : ℝ²)] :=
        hmem_horiz h01 hy1 (hy2.symm.trans hy.symm)
      have hne2 : (t₂.1 : ℝ²) ≠ (t₂.2.1 : ℝ²) := fun h => h02 (congrArg (fun x : ℝ² => x 0) h)
      have hline : line[ℝ, (t₂.1 : ℝ²), (t₂.2.1 : ℝ²)] = line[ℝ, (t₁.1 : ℝ²), (t₁.2.1 : ℝ²)] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hm1 hm2 hne2
      exact (hTinj ht₂T ht₁T hline).symm
  exact hcard.trans Finset.card_image_le
