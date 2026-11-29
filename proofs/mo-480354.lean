import OMAStatements.S_mo_480354
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Mo480354Proof

theorem main :
    (∀ (J : Type u) [Category.{v} J] [IsFiltered J] (F : J ⥤ TopCat.{u}),
      (∀ ⦃i j : J⦄ (f : i ⟶ j), IsOpenMap (F.map f)) →
      ∀ i : J, IsOpenMap (colimit.ι F i)) ∧
    (∃ F : ℕ ⥤ TopCat.{0},
      (∀ i, CompactSpace (F.obj i)) ∧ (∀ i, T2Space (F.obj i)) ∧
      (∀ ⦃i j : ℕ⦄ (f : i ⟶ j), IsClosedMap (F.map f)) ∧
      ¬ IsClosedMap (colimit.ι F 0)) := by
  constructor
  · intro J _ _ F hOpen i U hU
    apply (TopCat.colimit_isOpen_iff F _).2
    intro j
    have hCol := isColimitOfPreserves (forget TopCat) (colimit.isColimit F)
    have hEq (y : F.obj i) (x : F.obj j) :
        colimit.ι F i y = colimit.ι F j x ↔
          ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map f y = F.map g x :=
      Types.FilteredColimit.isColimit_eq_iff (F ⋙ forget TopCat) hCol
    have hPre : (colimit.ι F j) ⁻¹' ((colimit.ι F i) '' U) =
        ⋃ (k : J) (f : i ⟶ k) (g : j ⟶ k), (F.map g) ⁻¹' ((F.map f) '' U) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, hEq]
      constructor
      · rintro ⟨y, hy, k, f, g, hfg⟩
        exact ⟨k, f, g, y, hy, hfg⟩
      · rintro ⟨k, f, g, y, hy, hfg⟩
        exact ⟨y, hy, k, f, g, hfg⟩
    rw [hPre]
    exact isOpen_iUnion (fun k => isOpen_iUnion (fun f => isOpen_iUnion (fun g =>
      (hOpen f _ hU).preimage (F.map g).hom.continuous)))
  · let G : ℕ ⥤ TopCat.{0} :=
      { obj := fun _ => TopCat.of ℕ∞
        map := fun {i j} _ => TopCat.ofHom ⟨fun x => x - ((j - i : ℕ) : ℕ∞),
          continuous_id.enatSub continuous_const (fun _ => Or.inr (ENat.natCast_ne_top _))⟩
        map_id := fun i => by
          ext x
          change x - ((i - i : ℕ) : ℕ∞) = x
          simp
        map_comp := fun {i j k} f g => by
          ext x
          change x - ((k - i : ℕ) : ℕ∞) = x - ((j - i : ℕ) : ℕ∞) - ((k - j : ℕ) : ℕ∞)
          have hi : i ≤ j := leOfHom f
          have hj : j ≤ k := leOfHom g
          have hadd : j - i + (k - j) = k - i := by omega
          rw [tsub_tsub, ← Nat.cast_add, hadd] }
    refine ⟨G, fun _ => inferInstance, fun _ => inferInstance, ?_, ?_⟩
    · intro i j f s hs
      exact (hs.isCompact.image (G.map f).hom.continuous).isClosed
    · intro hClosed
      have hCol := isColimitOfPreserves (forget TopCat) (colimit.isColimit G)
      have hEq (x y : ℕ∞) : colimit.ι G 0 x = colimit.ι G 0 y ↔
          ∃ (k : ℕ) (f g : (0 : ℕ) ⟶ k), G.map f x = G.map g y :=
        Types.FilteredColimit.isColimit_eq_iff (G ⋙ forget TopCat) hCol
      have hFinite (n : ℕ) : colimit.ι G 0 (n : ℕ∞) = colimit.ι G 0 0 := by
        refine (hEq _ _).2 ⟨n, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _), ?_⟩
        change (n : ℕ∞) - ((n - 0 : ℕ) : ℕ∞) = 0 - ((n - 0 : ℕ) : ℕ∞)
        simp
      have hPreClosed : IsClosed ((colimit.ι G 0) ⁻¹' ((colimit.ι G 0) '' {0})) :=
        (hClosed _ isClosed_singleton).preimage (colimit.ι G 0).hom.continuous
      have hTop := hPreClosed.mem_of_tendsto ENat.tendsto_natCast_nhds_top
        (Filter.Eventually.of_forall fun n => ⟨0, rfl, (hFinite n).symm⟩)
      rcases hTop with ⟨x, hx, hxt⟩
      have hx0 : x = (0 : ℕ∞) := Set.mem_singleton_iff.mp hx
      subst x
      obtain ⟨k, f, g, he⟩ := (hEq 0 ⊤).1 hxt
      change (0 : ℕ∞) - ((k - 0 : ℕ) : ℕ∞) = ⊤ - ((k - 0 : ℕ) : ℕ∞) at he
      simp [ENat.top_sub_natCast] at he

end Mo480354Proof

theorem OMA.solution : type_of% @OMA.S_mo_480354.main := Mo480354Proof.main
