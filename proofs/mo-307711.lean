import OMAStatements.S_mo_307711

namespace OMA.S_mo_307711

private noncomputable def A_pts : Finset (ℝ × ℝ) :=
  {(0, 0), (4, 4), (2, 2), (3, 0)}

private noncomputable def B_pts : Finset (ℝ × ℝ) :=
  {(12, 0), (0, -12), (6, -6), (0, 6)}

private lemma disjoint_AB : Disjoint A_pts B_pts := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  simp only [A_pts, B_pts, Finset.mem_insert, Finset.mem_singleton] at hpA hpB
  rcases hpA with rfl | rfl | rfl | rfl <;>
    rcases hpB with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    norm_num at h

private lemma not_coll_A : ¬ Coll A_pts := by
  rintro ⟨a, b, c, hab, h⟩
  have h1 : a * 0 + b * 0 = c := h (0, 0) (by simp [A_pts])
  have h2 : a * 2 + b * 2 = c := h (2, 2) (by simp [A_pts])
  have h3 : a * 3 + b * 0 = c := h (3, 0) (by simp [A_pts])
  rcases hab with ha | hb
  · exact ha (by linarith)
  · exact hb (by linarith)

private lemma not_coll_B : ¬ Coll B_pts := by
  rintro ⟨a, b, c, hab, h⟩
  have h1 : a * 12 + b * 0 = c := h (12, 0) (by simp [B_pts])
  have h2 : a * 0 + b * (-12) = c := h (0, -12) (by simp [B_pts])
  have h3 : a * 0 + b * 6 = c := h (0, 6) (by simp [B_pts])
  rcases hab with ha | hb
  · exact ha (by linarith)
  · exact hb (by linarith)

private lemma no_line_A (a b c : ℝ)
    (hA : ExactlyTwo A_pts a b c) (hB : ∀ r ∈ B_pts, ¬ OnLine a b c r) : False := by
  rcases hA with ⟨p, hpA, q, hqA, hpq, hp, hq, huniq⟩
  simp only [A_pts, Finset.mem_insert, Finset.mem_singleton] at hpA hqA
  have hB1 : ¬ (a * 12 + b * 0 = c) := hB (12, 0) (by simp [B_pts])
  have hB2 : ¬ (a * 0 + b * (-12) = c) := hB (0, -12) (by simp [B_pts])
  have hB4 : ¬ (a * 0 + b * 6 = c) := hB (0, 6) (by simp [B_pts])
  have hA1 : (0, 0) ∈ A_pts := by simp [A_pts]
  have hA2 : (4, 4) ∈ A_pts := by simp [A_pts]
  have hA3 : (2, 2) ∈ A_pts := by simp [A_pts]
  rcases hpA with rfl | rfl | rfl | rfl <;>
    rcases hqA with rfl | rfl | rfl | rfl
  · exact hpq rfl
  · rcases huniq (2, 2) hA3 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · rcases huniq (4, 4) hA2 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hB1 (by unfold OnLine at hp hq; linarith)
  · rcases huniq (2, 2) hA3 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hpq rfl
  · rcases huniq (0, 0) hA1 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hB2 (by unfold OnLine at hp hq; linarith)
  · rcases huniq (4, 4) hA2 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · rcases huniq (0, 0) hA1 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hpq rfl
  · exact hB4 (by unfold OnLine at hp hq; linarith)
  · exact hB1 (by unfold OnLine at hp hq; linarith)
  · exact hB2 (by unfold OnLine at hp hq; linarith)
  · exact hB4 (by unfold OnLine at hp hq; linarith)
  · exact hpq rfl

private lemma no_line_B (a b c : ℝ)
    (hB : ExactlyTwo B_pts a b c) (hA : ∀ r ∈ A_pts, ¬ OnLine a b c r) : False := by
  rcases hB with ⟨p, hpB, q, hqB, hpq, hp, hq, huniq⟩
  simp only [B_pts, Finset.mem_insert, Finset.mem_singleton] at hpB hqB
  have hA1 : ¬ (a * 0 + b * 0 = c) := hA (0, 0) (by simp [A_pts])
  have hA2 : ¬ (a * 4 + b * 4 = c) := hA (4, 4) (by simp [A_pts])
  have hA4 : ¬ (a * 3 + b * 0 = c) := hA (3, 0) (by simp [A_pts])
  have hB1 : (12, 0) ∈ B_pts := by simp [B_pts]
  have hB2 : (0, -12) ∈ B_pts := by simp [B_pts]
  have hB3 : (6, -6) ∈ B_pts := by simp [B_pts]
  rcases hpB with rfl | rfl | rfl | rfl <;>
    rcases hqB with rfl | rfl | rfl | rfl
  · exact hpq rfl
  · rcases huniq (6, -6) hB3 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · rcases huniq (0, -12) hB2 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hA2 (by unfold OnLine at hp hq; linarith)
  · rcases huniq (6, -6) hB3 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hpq rfl
  · rcases huniq (12, 0) hB1 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hA1 (by unfold OnLine at hp hq; linarith)
  · rcases huniq (0, -12) hB2 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · rcases huniq (12, 0) hB1 (by unfold OnLine at hp hq ⊢; linarith) with h | h <;>
      (simp only [Prod.mk.injEq] at h; norm_num at h)
  · exact hpq rfl
  · exact hA4 (by unfold OnLine at hp hq; linarith)
  · exact hA2 (by unfold OnLine at hp hq; linarith)
  · exact hA1 (by unfold OnLine at hp hq; linarith)
  · exact hA4 (by unfold OnLine at hp hq; linarith)
  · exact hpq rfl

end OMA.S_mo_307711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307711.main) := by
  intro hmain
  rcases hmain OMA.S_mo_307711.A_pts OMA.S_mo_307711.B_pts
    OMA.S_mo_307711.disjoint_AB OMA.S_mo_307711.not_coll_A OMA.S_mo_307711.not_coll_B with
    ⟨a, b, c, _, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
  · exact OMA.S_mo_307711.no_line_A a b c hA hB
  · exact OMA.S_mo_307711.no_line_B a b c hB hA
