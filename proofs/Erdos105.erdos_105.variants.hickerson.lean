import FormalConjectures.ErdosProblems.«105»
open EuclideanGeometry

namespace OMA
noncomputable def pt (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ), (z.2 : ℝ)]
def A0 : Finset (ℤ × ℤ) :=
  {(168,0),(280,560),(280,140),(420,630),(360,240),(504,672),(280,-280),(420,0),(840,840),(0,-840)}
def B0 : Finset (ℤ × ℤ) :=
  {(0,420),(840,3360),(336,336),(280,0),(420,315),(-840,-2520),(1000000,0),(1000000,1)}
lemma all_ok : Disjoint A0 B0 ∧ A0.card = 10 ∧ B0.card = 8 ∧
    ((168,0) : ℤ × ℤ) ∈ A0 ∧ ((280,560) : ℤ × ℤ) ∈ A0 ∧ ((280,140) : ℤ × ℤ) ∈ A0 ∧
    ∀ p ∈ A0, ∀ q ∈ A0, p ≠ q → ∃ c ∈ B0, (q.1 - p.1) * (c.2 - p.2) = (q.2 - p.2) * (c.1 - p.1) := by
  decide +kernel
end OMA

theorem OMA.solution : type_of% @Erdos105.erdos_105.variants.hickerson := by
  intro h
  have pt_inj : Function.Injective OMA.pt := fun a b hab =>
    Prod.ext (by simpa [OMA.pt] using congrArg (· 0) hab) (by simpa [OMA.pt] using congrArg (· 1) hab)
  have ext2 : ∀ {u v : ℝ²}, u 0 = v 0 → u 1 = v 1 → u = v := fun h0 h1 => by ext i; fin_cases i <;> assumption
  obtain ⟨hdisj0, hA, hB0, m1, m2, m3, hkey⟩ := OMA.all_ok
  have hdisj : Disjoint (OMA.A0.image OMA.pt) (OMA.B0.image OMA.pt) := (Finset.disjoint_image pt_inj).mpr hdisj0
  have hcard : (OMA.A0.image OMA.pt).card = (OMA.B0.image OMA.pt).card + 2 := by
    rw [Finset.card_image_of_injective _ pt_inj, Finset.card_image_of_injective _ pt_inj, hA, hB0]
  have hnc : ¬ Collinear ℝ ((OMA.A0.image OMA.pt : Finset ℝ²) : Set ℝ²) := fun hcol => by
    have hmem := hcol.mem_affineSpan_of_mem_of_ne (by simpa using Finset.mem_image_of_mem OMA.pt m1)
      (by simpa using Finset.mem_image_of_mem OMA.pt m2) (by simpa using Finset.mem_image_of_mem OMA.pt m3)
      fun he => by have := pt_inj he; simp at this
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have h0 := congrArg (· 0) ht; have h1 := congrArg (· 1) ht
    simp only [OMA.pt, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    norm_num at h0 h1; linarith
  obtain ⟨p, hp, q, hq, hpq, hB⟩ := h _ _ hdisj hcard hnc
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨c, hc, hcross⟩ := hkey p0 hp0 q0 hq0 fun e => hpq (e ▸ rfl)
  have hcr : (OMA.pt q0 0 - OMA.pt p0 0) * (OMA.pt c 1 - OMA.pt p0 1) =
      (OMA.pt q0 1 - OMA.pt p0 1) * (OMA.pt c 0 - OMA.pt p0 0) := by
    simp only [OMA.pt, Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast hcross
  refine hB (OMA.pt c) (Finset.mem_image_of_mem _ hc) ?_
  by_cases hx : OMA.pt q0 0 - OMA.pt p0 0 = 0
  · have hy : OMA.pt q0 1 - OMA.pt p0 1 ≠ 0 := fun hy => hpq (ext2 (by linarith) (by linarith))
    have hc0 : OMA.pt c 0 - OMA.pt p0 0 = 0 := (mul_eq_zero.mp (by rw [hx, zero_mul] at hcr; exact hcr.symm)).resolve_left hy
    rw [ext2 (u := OMA.pt c) (v := AffineMap.lineMap (OMA.pt p0) (OMA.pt q0) ((OMA.pt c 1 - OMA.pt p0 1) / (OMA.pt q0 1 - OMA.pt p0 1)))
      (by simp [AffineMap.lineMap_apply_module', hx]; linarith)
      (by simp [AffineMap.lineMap_apply_module']; field_simp; ring)]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [ext2 (u := OMA.pt c) (v := AffineMap.lineMap (OMA.pt p0) (OMA.pt q0) ((OMA.pt c 0 - OMA.pt p0 0) / (OMA.pt q0 0 - OMA.pt p0 0)))
      (by simp [AffineMap.lineMap_apply_module']; field_simp; ring)
      (by simp [AffineMap.lineMap_apply_module']; field_simp; linear_combination hcr)]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
