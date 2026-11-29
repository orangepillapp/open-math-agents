import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-!
# Wilf inequality in embedding dimension at most three

Every gap is a maximal gap minus a sporadic element. For three generators,
the maximal gaps give outer corners of a planar Apéry diagram. Two distinct
inner corners would give competing representatives on its coordinate axes.
-/

namespace WilfProof

open AddSubmonoid WilfNumericalSemigroupConjecture

private def atoms (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private theorem atom_induction {S : AddSubmonoid ℕ} {P : ℕ → Prop}
    (hz : P 0) (ha : ∀ x ∈ atoms S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) (x : ℕ) (hx : x ∈ S) : P x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz' : x = 0
    · simpa [hz'] using hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, hu, hv, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    exact ha x ⟨by omega, hx, hd⟩

theorem generator_cases {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (he : S.embeddingDim ≤ 3) :
    S.conductor = 0 ∨
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ S.embeddingDim = 2 ∧
      ∀ x ∈ S, ∃ k i : ℕ, x = k*a + i*b) ∨
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
      S.embeddingDim = 3 ∧ ∀ x ∈ S, ∃ k i j : ℕ, x = k*a + i*b + j*c) := by
  classical
  have hfin : (atoms S).Finite := by
    refine (Set.finite_Iio (2 * (S.conductor + 1))).subset ?_
    intro x hx
    change x < 2 * (S.conductor + 1)
    by_contra! h
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  change (atoms S).ncard ≤ 3 at he
  have nz : (atoms S).ncard ≠ 0 := by
    intro h
    have hn := (Set.ncard_eq_zero hfin).mp h
    have hh : S.conductor + 1 = 0 := atom_induction (P := fun x => x = 0) rfl
      (fun _ hx => by simp [hn] at hx) (by intros; omega) _
      (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (atoms S).ncard = 1 ∨ (atoms S).ncard = 2 ∨ (atoms S).ncard = 3 by omega)
    with h | h | h
  · left
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
    have hm : a ∈ atoms S := by simp [ha]
    have hd (x : ℕ) (hx : x ∈ S) : a ∣ x :=
      atom_induction (dvd_zero _) (fun t ht => by
        have : t = a := by simpa [ha] using ht
        simp [this]) (fun _ _ => dvd_add) x hx
    have h1 : a ∣ 1 := (Nat.dvd_add_iff_right
      (hd S.conductor (hS.mem_of_conductor_le le_rfl))).mpr
      (hd (S.conductor + 1) (hS.mem_of_conductor_le (by omega)))
    have ha1 := Nat.eq_one_of_dvd_one h1
    have hone : 1 ∈ S := ha1 ▸ hm.2.1
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    intro n _
    simpa using S.nsmul_mem hone n
  · right; left
    obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.mp h
    have ha : a ∈ atoms S := by simp [hab]
    have hb : b ∈ atoms S := by simp [hab]
    refine ⟨a, b, ha.1, hb.1, ha.2.1, hb.2.1, h, ?_⟩
    apply atom_induction (P := fun x => ∃ k i : ℕ, x = k*a + i*b)
    · exact ⟨0, 0, by simp⟩
    · intro x hx
      simp only [hab, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rintro _ _ ⟨k, i, rfl⟩ ⟨l, j, rfl⟩
      exact ⟨k+l, i+j, by ring⟩
  · right; right
    obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.mp h
    have ha : a ∈ atoms S := by simp [habc]
    have hb : b ∈ atoms S := by simp [habc]
    have hc : c ∈ atoms S := by simp [habc]
    refine ⟨a, b, c, ha.1, hb.1, hc.1, ha.2.1, hb.2.1, hc.2.1, h, ?_⟩
    apply atom_induction (P := fun x => ∃ k i j : ℕ, x = k*a + i*b + j*c)
    · exact ⟨0, 0, 0, by simp⟩
    · intro x hx
      simp only [habc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · rintro _ _ ⟨k, i, j, rfl⟩ ⟨l, u, v, rfl⟩
      exact ⟨k+l, i+u, j+v, by ring⟩

def peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private theorem reach_peak {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {g : ℕ} (hg : g ∉ S) :
    ∃ f s, peak S f ∧ s ∈ S ∧ s < S.conductor ∧ g = f - s := by
  classical
  let T := (Finset.range S.conductor).filter (fun s => s ∈ S ∧ g + s ∉ S)
  have bound (x : ℕ) (hx : x ∉ S) : x < S.conductor :=
    lt_of_not_ge (fun h => hx (hS.mem_of_conductor_le h))
  have hT : T.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bound g hg; omega),
      S.zero_mem, ?_⟩⟩
    simpa using hg
  let m := T.max' hT
  obtain ⟨hm, hmS, hgm⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  refine ⟨g + m, m, ⟨hgm, ?_⟩, hmS, Finset.mem_range.mp hm, by omega⟩
  intro s hs hpos
  by_contra hbad
  have hlt := bound _ hbad
  have hms : m + s ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), S.add_mem hmS hs, by simpa [Nat.add_assoc] using hbad⟩
  have hup : m + s ≤ m := T.le_max' _ hms
  omega

theorem count_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, peak S f → f ∈ P) :
    S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (fun x => x ∈ S)
  let B := (Finset.range S.conductor).filter (fun x => x ∉ S)
  have hcover : B ⊆ (P ×ˢ A).image (fun t => t.1 - t.2) := by
    intro g hg
    obtain ⟨f, s, hf, hs, hlt, heq⟩ := reach_peak hS (Finset.mem_filter.mp hg).2
    exact Finset.mem_image.mpr ⟨(f, s), Finset.mem_product.mpr
      ⟨hP _ hf, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs⟩⟩, heq.symm⟩
  have hcard : B.card ≤ P.card * A.card := (Finset.card_le_card hcover).trans
    (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa only [A, B, Finset.card_range] using
      (Finset.range S.conductor).card_filter_add_card_filter_not (fun x => x ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]
  omega

def corner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  D i j ∧ ¬ D (i+1) j ∧ ¬ D i (j+1)

def notch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ D (i+1) (j+1) ∧ D i (j+1) ∧ D (i+1) j

theorem corner_bound (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, notch D i j → notch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, corner D i j → (i,j) ∈ T := by
  classical
  have height {i j l} (h : corner D i j) (h' : corner D i l) : j = l := by
    rcases lt_trichotomy j l with hlt | heq | hgt
    · exact (h.2.2 (down le_rfl hlt h'.1)).elim
    · exact heq
    · exact (h'.2.2 (down le_rfl hgt h.1)).elim
  have step {i j k l} (h : corner D i j) (h' : corner D k l) (hlt : i < k) :
      ∃ u, notch D i u := by
    have hzero : D (i+1) 0 := down hlt (Nat.zero_le _) h'.1
    have hex : ∃ u, ¬ D (i+1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex := by
      by_contra! hn
      exact hf (by simpa [show Nat.find hex = 0 by omega] using hzero)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    refine ⟨u, ?_, down le_rfl (by omega : u+1 ≤ j) h.1, ?_⟩
    · simpa [hu] using hf
    · exact of_not_not (Nat.find_min hex (show u < Nat.find hex by omega))
  by_cases h : ∃ i j, corner D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ : ∃ j, corner D i j := Nat.find_spec h
    have hmin {k l} (hk : corner D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ corner D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : corner D t v)
          (hw : corner D s w) : s ≤ t := by
        by_contra! hts
        obtain ⟨u', hu'⟩ := step hv hw hts
        exact (Nat.ne_of_lt ht) (unique hu hu')
      refine ⟨{(i,j), (k,l)}, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · intro s w hw
        by_cases his : i = s
        · subst s
          simp [height hj hw]
        · have hs : i < s := lt_of_le_of_ne (hmin hw) his
          have hks := le_antisymm (last hs hw hl) (last hik hl hw)
          subst s
          simp [height hl hw]
    · refine ⟨{(i,j)}, by simp, ?_⟩
      intro s w hw
      have his : i = s := by
        by_contra hne
        exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s
      simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i,j,hj⟩).elim⟩

-- Pick the least weight in each residue class, breaking ties by the first coordinate.
private def standard (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i*b + j*c = t*a + u*b + v*c ∧ (0 < t ∨ u < i)

private theorem standard_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : standard a b c k l) : standard a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  apply h
  refine ⟨t, u+p, v+q, ?_, by omega⟩
  simp only [Nat.add_mul]
  omega

-- At an inner corner both single-coordinate cancellations are impossible.
private theorem notch_multiple {a b c i j : ℕ} (h : notch (standard a b c) i j) :
    ∃ t, (i+1)*b + (j+1)*c = t*a := by
  classical
  obtain ⟨hn, h₁, h₂⟩ := h
  unfold standard at hn
  obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.mp hn
  cases u with
  | succ u =>
    exfalso
    apply h₁
    refine ⟨t, u, v, ?_, by omega⟩
    simp only [Nat.succ_mul] at he
    simp only [Nat.succ_mul]
    omega
  | zero =>
    cases v with
    | zero => exact ⟨t, by simpa using he⟩
    | succ v =>
      exfalso
      apply h₂
      refine ⟨t, 0, v, ?_, by omega⟩
      simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢
      omega

private theorem notch_no_right {a b c i j k l : ℕ}
    (h : notch (standard a b c) i j) (h' : notch (standard a b c) k l)
    (hik : i < k) : False := by
  have hlj : l < j := by
    by_contra! hle
    exact h.1 (standard_down (by omega : i+1 ≤ k) (by omega : j+1 ≤ l+1) h'.2.1)
  obtain ⟨t, ht⟩ := notch_multiple h
  obtain ⟨s, hs⟩ := notch_multiple h'
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hik)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlj)
  have hbalance : x*b + t*a = y*c + s*a := by
    rw [hx] at hs
    rw [hy] at ht
    simp only [Nat.add_mul, Nat.one_mul] at ht hs
    omega
  have hxb : standard a b c x 0 := standard_down (by omega : x ≤ k) (Nat.zero_le _) h'.2.1
  have hyc : standard a b c 0 y := standard_down (Nat.zero_le _) (by omega : y ≤ j) h.2.2
  by_cases hts : t ≤ s
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
    rw [hd, Nat.add_mul] at hbalance
    exact hxb ⟨d, 0, y, by simpa only [Nat.zero_mul, Nat.add_zero] using
      (show x*b = d*a + y*c by omega), Or.inr (by omega)⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [hd, Nat.add_mul] at hbalance
    apply hyc
    exact ⟨d, x, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega,
      Or.inl (by omega)⟩

private theorem notch_unique {a b c i j k l : ℕ}
    (h : notch (standard a b c) i j) (h' : notch (standard a b c) k l) : i = k := by
  rcases lt_trichotomy i k with hlt | he | hgt
  · exact (notch_no_right h h' hlt).elim
  · exact he
  · exact (notch_no_right h' h hgt).elim

private theorem mul_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k*a ∈ S := by
  simpa using S.nsmul_mem ha k

private theorem gap_coeff_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f+a = k*a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_mul] at he
    exact (hf (show f ∈ S from (show f = k*a + z by omega) ▸ S.add_mem (mul_mem ha k) hz)).elim

-- A maximal gap f gives a corner representing f + a.
private theorem peak_corner {S : AddSubmonoid ℕ} {a b c f : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c)
    (gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k*a + i*b + j*c) (hf : peak S f) :
    ∃ i j, corner (standard a b c) i j ∧ f+a = i*b + j*c := by
  classical
  let R (i : ℕ) := ∃ j, f+a = i*b + j*c
  have hex : ∃ i, R i := by
    obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha ha')
    rw [Nat.add_assoc] at he
    have hk := gap_coeff_zero hf.1 ha (S.add_mem (mul_mem hb i) (mul_mem hc j)) he
    exact ⟨i, j, by simpa [hk] using he⟩
  let i := Nat.find hex
  obtain ⟨j, he⟩ : R i := Nat.find_spec hex
  refine ⟨i, j, ⟨?_, ?_, ?_⟩, he⟩
  · rintro ⟨t, u, v, eqn, ht⟩
    rw [Nat.add_assoc] at eqn
    have hz := gap_coeff_zero hf.1 ha (S.add_mem (mul_mem hb u) (mul_mem hc v)) (he.trans eqn)
    have hu : R u := ⟨v, by simpa [hz] using he.trans eqn⟩
    have hle : i ≤ u := Nat.find_min' hex hu
    omega
  · intro h
    obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hb hb')
    apply h
    refine ⟨t+1, u, v, ?_, Or.inl (by omega)⟩
    simp only [Nat.succ_mul]
    omega
  · intro h
    obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hc hc')
    apply h
    refine ⟨t+1, u, v, ?_, Or.inl (by omega)⟩
    simp only [Nat.succ_mul]
    omega

private theorem two_peak_unique {S : AddSubmonoid ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (ha' : 0 < a)
    (gen : ∀ x ∈ S, ∃ k i : ℕ, x = k*a + i*b) {f g : ℕ}
    (hf : peak S f) (hg : peak S g) : f = g := by
  have rep (x : ℕ) (h : peak S x) : ∃ i, x+a = i*b := by
    obtain ⟨k, i, he⟩ := gen _ (h.2 _ ha ha')
    have hz := gap_coeff_zero h.1 ha (mul_mem hb i) he
    exact ⟨i, by simpa [hz] using he⟩
  have compare (x y i j : ℕ) (h : peak S x) (h' : peak S y)
      (hx : x+a = i*b) (hy : y+a = j*b) (hle : i ≤ j) : x = y := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_mul] at hy
    by_contra hne
    have hm := h.2 _ (mul_mem hb d) (by omega)
    exact h'.1 ((show y = x + d*b by omega) ▸ hm)
  obtain ⟨i, hi⟩ := rep f hf
  obtain ⟨j, hj⟩ := rep g hg
  rcases le_total i j with hij | hji
  · exact compare f g i j hf hg hi hj hij
  · exact (compare g f j i hg hf hj hi hji).symm

private theorem two_generated {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (ha' : 0 < a)
    (gen : ∀ x ∈ S, ∃ k i : ℕ, x = k*a + i*b) :
    S.conductor ≤ 2 * sporadicCount S := by
  classical
  by_cases hex : ∃ f, peak S f
  · obtain ⟨f, hf⟩ := hex
    have h := count_peaks hS {f} fun g hg =>
      Finset.mem_singleton.mpr (two_peak_unique ha hb ha' gen hg hf)
    simpa using h
  · have h := count_peaks hS ∅ fun g hg => (hex ⟨g, hg⟩).elim
    simp only [Finset.card_empty, Nat.zero_add, Nat.one_mul] at h
    omega

private theorem three_generated {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c)
    (gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k*a + i*b + j*c) :
    S.conductor ≤ 3 * sporadicCount S := by
  classical
  obtain ⟨T, hcard, hT⟩ := corner_bound (standard a b c) standard_down notch_unique
  let value (p : ℕ × ℕ) := p.1*b + p.2*c - a
  have h := count_peaks hS (T.image value) fun f hf => by
    obtain ⟨i, j, hcorner, he⟩ := peak_corner ha hb hc ha' hb' hc' gen hf
    exact Finset.mem_image.mpr ⟨(i,j), hT i j hcorner, by dsimp [value]; omega⟩
  exact h.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := value); omega))

end WilfProof

open AddSubmonoid WilfNumericalSemigroupConjecture WilfProof

theorem OMA.solution :
    type_of% @WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three := by
  intro S hS he
  rcases generator_cases hS he with hz | h₂ | h₃
  · simp [hz]
  · obtain ⟨a, b, ha', _, ha, hb, hd, gen⟩ := h₂
    rw [hd]
    exact two_generated hS ha hb ha' gen
  · obtain ⟨a, b, c, ha', hb', hc', ha, hb, hc, hd, gen⟩ := h₃
    rw [hd]
    exact three_generated hS ha hb hc ha' hb' hc' gen
