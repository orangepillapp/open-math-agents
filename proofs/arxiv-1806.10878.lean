import OMAStatements.S_arxiv_1806_10878
import Mathlib

open Set

namespace SuperballPacking

-- In units where -x+y+z = 1, write (x,y,z) = (t+s,t,1+s).
-- For fixed t the first contact equation is strictly increasing in s.
noncomputable def contact (p : ℝ) (u : unitInterval × unitInterval) : ℝ :=
  ((u.1 : ℝ) + (u.2 : ℝ)) ^ p + (u.1 : ℝ) ^ p + (1 + (u.2 : ℝ)) ^ p

theorem contactCurve {p : ℝ} (hp : 1 < p) :
    ∃ s : unitInterval → unitInterval, Continuous s ∧
      (∀ t, contact p (t, s t) = 3) ∧ s 1 = 0 := by
  have hp0 : 0 < p := by linarith
  have hF : Continuous (contact p) := by unfold contact; fun_prop (disch := positivity)
  have mono (t : unitInterval) : StrictMono (fun s : unitInterval => contact p (t,s)) := by
    intro a b hab
    have hab' : (a : ℝ) < (b : ℝ) := hab
    unfold contact
    dsimp only
    exact add_lt_add_of_lt_of_le
      (add_lt_add_left (Real.rpow_lt_rpow (add_nonneg t.2.1 a.2.1)
        (add_lt_add_right hab' _) hp0) _) (Real.rpow_le_rpow (add_nonneg zero_le_one a.2.1) (add_le_add_right hab'.le _) hp0.le)
  have low (t : unitInterval) : contact p (t,0) ≤ 3 := by
    simp [contact]
    have h := Real.rpow_le_rpow t.2.1 t.2.2 hp0.le
    rw [Real.one_rpow] at h
    linarith
  have high (t : unitInterval) : 3 ≤ contact p (t,1) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (by linarith [t.2.1] : 1 ≤ (t:ℝ) + 1) hp0.le
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp.le
    simp only [Real.one_rpow, Real.rpow_one] at h1 h2
    simp only [contact, Set.Icc.coe_one]
    norm_num only at *
    linarith [Real.rpow_nonneg t.2.1 p]
  have existsRoot (t : unitInterval) : ∃ s : unitInterval, contact p (t,s) = 3 := by
    have hc : Continuous (fun s : unitInterval => contact p (t,s)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0:unitInterval) ≤ 1)
      hc.continuousOn (show 3 ∈ Icc _ _ from ⟨low t, high t⟩)
    exact ⟨s, hs⟩
  choose s hs using existsRoot
  refine ⟨s, ?_, hs, (mono 1).injective ?_⟩
  · apply continuous_iff_isClosed.mpr
    intro K hK
    have he : s ⁻¹' K = Prod.fst '' ({u | contact p u = 3} ∩ Prod.snd ⁻¹' K) := by
      ext t
      constructor
      · intro h
        exact ⟨(t,s t), ⟨hs t,h⟩,rfl⟩
      · rintro ⟨⟨w,b⟩, ⟨hb,hK'⟩, rfl⟩
        have eq : s w = b := (mono w).injective ((hs w).trans hb.symm)
        simpa [eq] using hK'
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ ((isClosed_eq hF continuous_const).inter
      (hK.preimage continuous_snd))
  · rw [hs]
    norm_num [contact]

end SuperballPacking

open SuperballPacking

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10878.main := by
  intro p hlo hhi
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hsc, hs, hOne⟩ := contactCurve hp
  let g (t : unitInterval) : ℝ :=
    (s t : ℝ) ^ p + (1 - (t:ℝ)) ^ p + (1 + (t:ℝ) + (s t : ℝ)) ^ p
  have hg : Continuous g := by unfold g; fun_prop (disch := positivity)
  have g1 : g 1 ≤ 3 := by
    have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 3)).mp hhi
    simpa [g,hOne,Real.zero_rpow hp0.ne',show (1:ℝ)+1=2 by norm_num] using h
  have g0 : 3 ≤ g 0 := by
    have h := hs 0
    simp [contact,Real.zero_rpow hp0.ne'] at h
    simp [g]
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (zero_le_one : (0:unitInterval) ≤ 1)
    hg.continuousOn (show 3 ∈ Icc _ _ from ⟨g1,g0⟩)
  let c : ℝ := (1/3 : ℝ) ^ p⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcp : c ^ p = 1/3 := Real.rpow_inv_rpow (by norm_num) hp0.ne'
  let a : ℝ := t
  let b : ℝ := s t
  have ha : 0 ≤ a := t.2.1
  have ha' : a ≤ 1 := t.2.2
  have hb : 0 ≤ b := (s t).2.1
  have hF : (a+b)^p + a^p + (1+b)^p = 3 := hs t
  have hG : b^p + (1-a)^p + (1+a+b)^p = 3 := ht
  refine ⟨c*(a+b), c*a, c*(1+b), mul_nonneg hc ha,
    mul_le_mul_of_nonneg_left (by linarith) hc, mul_le_mul_of_nonneg_left (by linarith) hc, ?_, ?_, ?_⟩
  · rw [Real.mul_rpow hc (by positivity), Real.mul_rpow hc ha, Real.mul_rpow hc (by positivity), hcp]
    linarith
  · rw [show c*(a+b)-c*a = c*b by ring,
        show c*(1+b)-c*(a+b) = c*(1-a) by ring,
        show c*a+c*(1+b) = c*(1+a+b) by ring,
        Real.mul_rpow hc hb, Real.mul_rpow hc (by linarith), Real.mul_rpow hc (by positivity), hcp]
    linarith
  · rw [show -(c*(a+b))+c*a+c*(1+b) = c by ring,hcp]
    norm_num
