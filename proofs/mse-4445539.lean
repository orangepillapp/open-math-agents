import OMAStatements.S_mse_4445539

/-!
A fixed positive radius works for every open set in the question. At each scale a
shorter box retains positive density around a suitable translate. The number of
samples grows exponentially in the stage index, while the side lengths decrease
faster. A finite walk through the samples therefore has length below one.
-/


/- A finite covering argument chooses one family of samples that works for every target in a finite net. -/
namespace MSE4445539

private lemma thinning_step (q : ℕ) (hq : 0 < q) :
    (1 - (q : ℝ)⁻¹) ^ q ≤ 1 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsmall : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have h₀ : 0 ≤ 1 - (q : ℝ)⁻¹ := sub_nonneg.mpr hsmall
  have h₁ : 0 ≤ 1 + (q : ℝ)⁻¹ := by positivity
  have hb : (2 : ℝ) ≤ (1 + (q : ℝ)⁻¹) ^ q := by
    have h := one_add_mul_le_pow (a := (q : ℝ)⁻¹) (by
      have hp : 0 ≤ (q:ℝ)⁻¹ := by positivity
      linarith) q
    simpa [ne_of_gt hqR, one_add_one_eq_two] using h
  have hprod : (1 - (q : ℝ)⁻¹) ^ q * (1 + (q : ℝ)⁻¹) ^ q ≤ 1 := by
    rw [← mul_pow]
    conv_rhs => rw [← one_pow q]
    apply pow_le_pow_left₀ (mul_nonneg h₀ h₁)
    nlinarith [sq_nonneg ((q : ℝ)⁻¹)]
  have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg h₀ q)
  linarith

theorem finite_hit {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (q k : ℕ) (hq : 0 < q) (hnet : Fintype.card β < 2 ^ k)
    (good : β → Finset α) (hfraction : ∀ b, Fintype.card α ≤ q * (good b).card) :
    ∃ p : Fin (q * k) → α, ∀ b : β, ∃ i, p i ∈ good b := by
  classical
  by_contra! h
  choose b hb using h
  let lifted (f : Fin (q * k) → α) :
      Σ b : β, Fin (q * k) → {a : α // a ∉ good b} :=
    ⟨b f, fun i => ⟨f i, hb f i⟩⟩
  have hinj : Function.Injective lifted := by
    intro f g eq
    exact congrArg (fun x : Σ b : β, Fin (q * k) → {a : α // a ∉ good b} =>
      fun i => (x.2 i).val) eq
  have hcnt := Fintype.card_le_of_injective lifted hinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma] at hcnt
  let N := Fintype.card α
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbad (b : β) :
      ((Fintype.card {a : α // a ∉ good b} : ℕ) : ℝ) ^ (q * k) ≤
        (N : ℝ) ^ (q * k) * (1 / 2 : ℝ) ^ k := by
    have hc : Fintype.card {a : α // a ∉ good b} = N - (good b).card := by
      simpa [N] using Fintype.card_subtype_compl (fun a : α => a ∈ good b)
    have hle : (good b).card ≤ N := Finset.card_le_univ _
    have hcut : (N : ℝ) ≤ q * ((good b).card : ℝ) := by exact_mod_cast hfraction b
    have hnum : (Fintype.card {a : α // a ∉ good b} : ℝ) ≤
        (N : ℝ) * (1 - (q : ℝ)⁻¹) := by
      rw [hc, Nat.cast_sub hle]
      have hdiv : (N : ℝ) / q ≤ ((good b).card : ℝ) :=
        (div_le_iff₀ hqR).2 (by simpa only [mul_comm] using hcut)
      rw [div_eq_mul_inv] at hdiv
      linarith [hdiv]
    have hpow := pow_le_pow_left₀ (by positivity) hnum (q * k)
    rw [mul_pow, pow_mul (1 - (q : ℝ)⁻¹)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq₁)) q)
        (thinning_step q hq) k) (by positivity))
  have hcntR : (N : ℝ) ^ (q * k) ≤
      ∑ b : β, (Fintype.card {a : α // a ∉ good b} : ℝ) ^ (q * k) := by
    exact_mod_cast hcnt
  have hlt : (Fintype.card β : ℝ) * (1 / 2) ^ k < 1 := by
    have hnetR : (Fintype.card β : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hnet
    calc
      _ < (2 : ℝ) ^ k * (1 / 2) ^ k := mul_lt_mul_of_pos_right hnetR (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hcomp := hcntR.trans (Finset.sum_le_sum fun b _ => hbad b)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcomp
  have hpos : 0 < (N : ℝ) ^ (q * k) := pow_pos hN _
  have hneg := mul_lt_mul_of_pos_right hlt hpos
  rw [one_mul] at hneg
  linarith [hcomp, hneg]

end MSE4445539

/- Half-open boxes split exactly. A small change in their origins loses only the boundary strip. -/
namespace MSE4445539

open MeasureTheory Set
open scoped ENNReal Function

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def box (l : ℝ) (p : Plane) : Set Plane :=
  {z | ∀ i, p i ≤ z i ∧ z i < p i + l}

lemma measurable_box (l : ℝ) (p : Plane) : MeasurableSet (box l p) := by
  have he : box l p = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Set.Ico (p i) (p i + l) := by
    ext z
    simp [box]
  rw [he]
  exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable measurableSet_Ico

lemma box_volume {l : ℝ} (hl : 0 ≤ l) (p : Plane) :
    volume (box l p) = ENNReal.ofReal (l ^ 2) := by
  let q : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun i => Set.Ico (p i) (p i + l))
  have hq : MeasurableSet q := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico
  have he : box l p = WithLp.ofLp ⁻¹' q := by
    ext z
    simp [q, box]
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hq.nullMeasurableSet]
  simp only [q, volume_pi_pi, Real.volume_Ico, add_sub_cancel_left, Fin.prod_univ_two,
    pow_two, ENNReal.ofReal_mul hl]

def offset {n : ℕ} (l : ℝ) (z : Fin 2 → Fin n) : Plane :=
  WithLp.toLp 2 (fun i => (z i : ℕ) * l)

@[simp] lemma offset_apply {n : ℕ} (l : ℝ) (z : Fin 2 → Fin n) (i : Fin 2) :
    offset l z i = (z i : ℕ) * l := rfl

lemma coord_floor {v l : ℝ} {n : ℕ} (hl : 0 < l)
    (hv : 0 ≤ v) (hv' : v < n * l) :
    ∃ j : Fin n, (j : ℕ) * l ≤ v ∧ v < ((j : ℕ) + 1 : ℝ) * l := by
  have hx : 0 ≤ v / l := div_nonneg hv hl.le
  have hxn : v / l < n := (div_lt_iff₀ hl).2 hv'
  let j : Fin n := ⟨⌊v / l⌋₊, (Nat.floor_lt hx).2 hxn⟩
  have h1 : ((j : ℕ) : ℝ) ≤ v / l := Nat.floor_le hx
  have h2 : v / l < ((j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨j, (le_div_iff₀ hl).1 h1, (div_lt_iff₀ hl).1 h2⟩

lemma box_split (n : ℕ) {l : ℝ} (hl : 0 < l) (p : Plane) :
    box ((n : ℝ) * l) p = ⋃ z : Fin 2 → Fin n, box l (p + offset l z) := by
  ext w
  constructor
  · intro hw
    have hh (i : Fin 2) : ∃ j : Fin n,
        (j : ℕ) * l ≤ w i - p i ∧ w i - p i < ((j : ℕ) + 1 : ℝ) * l := by
      have h := hw i
      exact coord_floor hl (sub_nonneg.mpr h.1) (by linarith [h.2])
    choose z hz using hh
    refine Set.mem_iUnion.mpr ⟨z, fun i => ?_⟩
    have h := hz i
    change p i + offset l z i ≤ w i ∧ w i < p i + offset l z i + l
    simp only [offset_apply]
    constructor <;> linarith
  · intro hw i
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hw
    have h := hz i
    change p i + offset l z i ≤ w i ∧ w i < p i + offset l z i + l at h
    simp only [offset_apply] at h
    have hn : ((z i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (z i).isLt
    have hmul := mul_le_mul_of_nonneg_right hn hl.le
    have hnu : 0 ≤ ((z i : ℕ) : ℝ) * l := by positivity
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma boxes_disjoint (n : ℕ) {l : ℝ} (hl : 0 < l) (p : Plane) :
    Pairwise (Disjoint on fun z : Fin 2 → Fin n => box l (p + offset l z)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun w hwa hwb => ?_
  have hne : ∃ i : Fin 2, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i, hi⟩ := hne
  have h1 := hwa i
  have h2 := hwb i
  change p i + offset l a i ≤ w i ∧ w i < p i + offset l a i + l at h1
  change p i + offset l b i ≤ w i ∧ w i < p i + offset l b i + l at h2
  simp only [offset_apply] at h1 h2
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hle : ((a i : ℕ) : ℝ) + 1 ≤ (b i : ℕ) := by
      exact_mod_cast (show (a i : ℕ) < (b i : ℕ) from hlt)
    linarith [mul_le_mul_of_nonneg_right hle hl.le, h1.2, h2.1]
  · have hle : ((b i : ℕ) : ℝ) + 1 ≤ (a i : ℕ) := by
      exact_mod_cast (show (b i : ℕ) < (a i : ℕ) from hlt)
    linarith [mul_le_mul_of_nonneg_right hle hl.le, h1.1, h2.2]

lemma box_inter_finite (K : Set Plane) {l : ℝ} (hl : 0 ≤ l) (p : Plane) :
    volume (K ∩ box l p) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [box_volume hl]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right)

noncomputable def density (K : Set Plane) (l : ℝ) (p x : Plane) : ℝ :=
  (volume (K ∩ box l (x - p))).toReal / l ^ 2

lemma density_bounds (K : Set Plane) {l : ℝ} (hl : 0 < l) (p x : Plane) :
    0 ≤ density K l p x ∧ density K l p x ≤ 1 := by
  refine ⟨by unfold density; positivity, ?_⟩
  rw [density, div_le_iff₀ (sq_pos_of_pos hl), one_mul]
  have hm := ENNReal.toReal_mono (by
    rw [box_volume hl.le]
    exact ENNReal.ofReal_ne_top) (measure_mono (Set.inter_subset_right : K ∩ box l (x-p) ⊆ _))
  simpa [box_volume hl.le, ENNReal.toReal_ofReal (sq_nonneg l)] using hm

lemma density_split {K : Set Plane} (hK : MeasurableSet K)
    {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l) (p x : Plane) :
    ∑ z : Fin 2 → Fin n, density K l (p - offset l z) x =
      (n : ℝ) ^ 2 * density K ((n : ℝ) * l) p x := by
  unfold density
  have he : K ∩ box ((n : ℝ) * l) (x-p) =
      ⋃ z : Fin 2 → Fin n, K ∩ box l (x - (p - offset l z)) := by
    rw [box_split n hl, Set.inter_iUnion]
    congr 1
    funext z
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
  have hd : Pairwise (Disjoint on fun z : Fin 2 → Fin n => K ∩ box l (x - (p - offset l z))) := by
    intro a b hab
    have h := boxes_disjoint n hl (x-p) hab
    rw [Function.onFun] at h
    exact (by
      simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using
        h.mono Set.inter_subset_right Set.inter_subset_right)
  have hv : volume (K ∩ box ((n : ℝ) * l) (x-p)) =
      ∑ z : Fin 2 → Fin n, volume (K ∩ box l (x - (p - offset l z))) := by
    rw [he, measure_iUnion hd (fun z => hK.inter (measurable_box l _)), tsum_fintype]
  have hsum := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_sum (fun z _ => box_inter_finite K hl.le _)] at hsum
  rw [← Finset.sum_div, ← hsum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hl.ne', hnR]


def diagonal (a : ℝ) : Plane := WithLp.toLp 2 (fun _ => a)

@[simp] lemma diagonal_apply (a : ℝ) (i : Fin 2) : diagonal a i = a := rfl

lemma dist_bound {x y : Plane} {l : ℝ} (hl : 0 ≤ l) (h : ∀ i, |x i - y i| ≤ l) :
    dist x y ≤ 2 * l := by
  rw [PiLp.dist_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq (i : Fin 2) : dist (x i) (y i) ^ 2 ≤ l ^ 2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [Fin.sum_univ_two]
  nlinarith [hsq 0, hsq 1, sq_nonneg l]

lemma dist_box_le {x p : Plane} {l : ℝ} (hl : 0 ≤ l) (hx : x ∈ box l p) :
    dist x p ≤ 2 * l :=
  dist_bound hl fun i => by
    have h := hx i
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]

lemma offset_dist_le {n : ℕ} {l : ℝ} (hl : 0 ≤ l) (p : Plane) (z : Fin 2 → Fin n) :
    dist p (p - offset l z) ≤ 2 * (n * l) := by
  apply dist_bound (by positivity)
  intro i
  have hz : ((z i : ℕ) : ℝ) ≤ n := by exact_mod_cast (z i).isLt.le
  change |p i - (p i - offset l z i)| ≤ n * l
  rw [sub_sub_cancel, offset_apply, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hz hl

lemma density_stable (K : Set Plane) {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a)
    (hal : 2 * a ≤ l) (p x y : Plane) (hxy : ∀ i, |x i - y i| ≤ a) :
    density K l p x - 4 * a / l ≤ density K l p y := by
  let P := box l (x - p)
  let Q := box l (y - p)
  let R := box (l - 2 * a) (x - p + diagonal a)
  have hR : 0 ≤ l - 2 * a := sub_nonneg.mpr hal
  have hRP : R ⊆ P := by
    intro z hz i
    have h := hz i
    change (x i - p i) + a ≤ z i ∧ z i < (x i - p i) + a + (l - 2 * a) at h
    change x i - p i ≤ z i ∧ z i < x i - p i + l
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hRQ : R ⊆ Q := by
    intro z hz i
    have h := hz i
    have hb := abs_le.mp (hxy i)
    change (x i - p i) + a ≤ z i ∧ z i < (x i - p i) + a + (l - 2 * a) at h
    change y i - p i ≤ z i ∧ z i < y i - p i + l
    exact ⟨by linarith [h.1, hb.1], by linarith [h.2, hb.2]⟩
  have hsub : K ∩ P ⊆ (K ∩ Q) ∪ (P \ R) := by
    intro z hz
    by_cases h : z ∈ R
    · exact Or.inl ⟨hz.1, hRQ h⟩
    · exact Or.inr ⟨hz.2, h⟩
  have hPn : volume P ≠ ⊤ := by
    dsimp [P]
    rw [box_volume hl.le]
    exact ENNReal.ofReal_ne_top
  have hRn : volume R ≠ ⊤ := ne_top_of_le_ne_top hPn (measure_mono hRP)
  have hdn : volume (P \ R) ≠ ⊤ :=
    ne_top_of_le_ne_top hPn (measure_mono Set.sdiff_subset)
  have hKn : volume (K ∩ Q) ≠ ⊤ := box_inter_finite K hl.le _
  have hmeasure : volume (K ∩ P) ≤ volume (K ∩ Q) + volume (P \ R) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKn, hdn⟩) hmeasure
  rw [ENNReal.toReal_add hKn hdn] at hreal
  have hboundary := congrArg ENNReal.toReal
    (measure_sdiff_add_inter (μ := volume) P (measurable_box (l - 2*a) (x-p+diagonal a)))
  change (volume (P \ R) + volume (P ∩ R)).toReal = (volume P).toReal at hboundary
  rw [Set.inter_eq_right.mpr hRP, ENNReal.toReal_add hdn hRn] at hboundary
  have hPvol : (volume P).toReal = l ^ 2 := by
    dsimp [P]
    rw [box_volume hl.le, ENNReal.toReal_ofReal (sq_nonneg l)]
  have hRvol : (volume R).toReal = (l - 2*a) ^ 2 := by
    dsimp [R]
    rw [box_volume hR, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [hPvol, hRvol] at hboundary
  have hleft : (volume (K ∩ P)).toReal ≤ (volume (K ∩ Q)).toReal + 4 * a * l := by
    nlinarith [sq_nonneg a]
  unfold density
  change (volume (K ∩ P)).toReal / l^2 - 4*a/l ≤ (volume (K ∩ Q)).toReal / l^2
  have haeq : 4*a/l = (4*a*l)/l^2 := by field_simp
  rw [haeq, sub_le_iff_le_add, ← add_div]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hl)).2
  simpa [mul_assoc] using hleft

end MSE4445539

/- Each old walk point is responsible for the net points whose boxes have enough compact mass. -/
namespace MSE4445539

open MeasureTheory Set
open scoped ENNReal

private lemma fraction_good {α : Type} [Fintype α] (q : ℕ) (hq : 0 < q)
    (d : α → ℝ) (δ : ℝ) (hδ : 1 / (q : ℝ) ≤ δ)
    (havg : (Fintype.card α : ℝ) * δ ≤ ∑ z, d z) (hd : ∀ z, d z ≤ 1) :
    Fintype.card α ≤ q * ((Finset.univ : Finset α).filter fun z =>
      δ - 1 / (q : ℝ) ≤ d z).card := by
  classical
  let t : ℝ := δ - 1 / (q : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr hδ
  have hsum : ∑ z, d z ≤
      ∑ z, ((if t ≤ d z then (1 : ℝ) else 0) + t) := by
    apply Finset.sum_le_sum
    intro z _
    split_ifs with hz
    · linarith [hd z]
    · have hzt : d z < t := lt_of_not_ge hz
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hle : (Fintype.card α : ℝ) / q ≤
      (((Finset.univ : Finset α).filter fun z => t ≤ d z).card : ℝ) := by
    dsimp [t] at hsum ⊢
    rw [show (Fintype.card α : ℝ) / q = (Fintype.card α : ℝ) * (1/(q:ℝ)) by ring]
    exact (by nlinarith only [havg.trans hsum])
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hm := (div_le_iff₀ hqR).1 hle
  rw [mul_comm] at hm
  exact_mod_cast hm

private lemma point_net {s a : ℝ} {D : ℕ} (ha : 0 < a)
    (hs : (D : ℝ) * a = s) (c x : Plane) (hx : x ∈ box s c) :
    ∃ v : Fin 2 → Fin D, ∀ i, |(c + offset a v) i - x i| ≤ a := by
  have h_i (i : Fin 2) : ∃ j : Fin D,
      (j : ℕ) * a ≤ x i - c i ∧ x i - c i < ((j : ℕ) + 1 : ℝ) * a :=
    coord_floor ha (sub_nonneg.mpr (hx i).1) (by rw [hs]; linarith [(hx i).2])
  choose v hv using h_i
  refine ⟨v, fun i => ?_⟩
  change |c i + (v i : ℕ) * a - x i| ≤ a
  rw [abs_le]
  constructor <;> linarith [(hv i).1, (hv i).2]

private lemma point_net_mem {s a : ℝ} {D : ℕ} (ha : 0 < a)
    (hs : (D : ℝ) * a = s) (c : Plane) (v : Fin 2 → Fin D) :
    c + offset a v ∈ box s c := by
  intro i
  change c i ≤ c i + (v i : ℕ) * a ∧ c i + (v i : ℕ) * a < c i + s
  have h0 : 0 ≤ ((v i : ℕ) : ℝ) * a := by positivity
  have hv : ((v i : ℕ) : ℝ) < D := by exact_mod_cast (v i).isLt
  have h1 := mul_lt_mul_of_pos_right hv ha
  rw [hs] at h1
  exact ⟨by linarith, by linarith⟩

/-- Choose the same offsets for all the fine-grid points which currently use a given parent. -/
lemma stage_children (K : Set Plane) (hK : MeasurableSet K) {s l a : ℝ}
    {n D q k : ℕ} (hn : 0 < n) (hq : 0 < q) (hl : 0 < l)
    (ha : 0 < a) (hs : (D : ℝ) * a = s)
    (haq : 4 * a / l ≤ 1 / (q : ℝ))
    (hal : 2 * a ≤ l)
    (hnet : D ^ 2 < 2 ^ k)
    (δ : ℝ) (hδ : 1 / (q : ℝ) ≤ δ)
    (c : Plane) (ps : List Plane)
    (hold : ∀ x ∈ box s c, ∃ p ∈ ps, δ ≤ density K (n * l) p x) :
    ∃ children : Plane → List Plane,
      (∀ p, (children p).length = q*k) ∧
      (∀ p r, r ∈ children p → dist p r ≤ 2 * (n * l)) ∧
      (∀ x ∈ box s c, ∃ p ∈ ps, ∃ r ∈ children p,
        δ - 2 / (q : ℝ) ≤ density K l r x) := by
  classical
  let α := Fin 2 → Fin n
  let N := Fin 2 → Fin D
  let xnet (v : N) : Plane := c + offset a v
  haveI : Nonempty α := ⟨fun _ => ⟨0, hn⟩⟩
  have hcα : Fintype.card α = n^2 := by simp [α]
  have hcN : Fintype.card N = D^2 := by simp [N]
  have select (p : Plane) : ∃ chosen : Fin (q*k) → α,
      ∀ v : N, δ ≤ density K (n*l) p (xnet v) →
        ∃ i, δ - 1 / (q : ℝ) ≤ density K l (p - offset l (chosen i)) (xnet v) := by
    let B := {v : N // δ ≤ density K (n*l) p (xnet v)}
    let good (v : B) : Finset α := Finset.univ.filter fun z =>
      δ - 1 / (q : ℝ) ≤ density K l (p - offset l z) (xnet v.1)
    have hB : Fintype.card B < 2^k :=
      (Fintype.card_subtype_le _).trans_lt (by rw [hcN]; exact hnet)
    have hgood (v : B) : Fintype.card α ≤ q * (good v).card := by
      apply fraction_good q hq _ δ hδ
      · rw [density_split hK hn hl, hcα, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left v.property (by positivity)
      · intro z
        exact (density_bounds K hl _ _).2
    obtain ⟨f, hf⟩ := finite_hit q k hq hB good hgood
    refine ⟨f, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := hf ⟨v, hv⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  choose chosen hchosen using select
  let children (p : Plane) : List Plane := List.ofFn fun i => p - offset l (chosen p i)
  refine ⟨children, fun p => List.length_ofFn, ?_, ?_⟩
  · intro p r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact offset_dist_le hl.le _ _
  · intro x hx
    obtain ⟨v, hv⟩ := point_net ha hs c x hx
    obtain ⟨p, hp, hgood⟩ := hold (xnet v) (point_net_mem ha hs c v)
    obtain ⟨i, hi⟩ := hchosen p v hgood
    let r := p - offset l (chosen p i)
    refine ⟨p, hp, r, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    have hs := density_stable K hl ha.le hal r (xnet v) x hv
    change δ - 1 / (q:ℝ) ≤ density K l r (xnet v) at hi
    linarith [hs, hi, haq, show (2:ℝ)/q = 2*(1/(q:ℝ)) by ring]

end MSE4445539

/- The scales shrink fast enough to pay for all detours, while the total loss of density is bounded. -/
namespace MSE4445539

def tiles : ℕ := 2^50
noncomputable def width : ℝ := 2 / tiles

lemma width_pos : 0 < width := by norm_num [width, tiles]

lemma tiles_width : (tiles : ℝ) * width = 2 := by norm_num [width, tiles]

def subdivisions (j : ℕ) : ℕ := 2^(3072 * 4^j)

lemma subdivisions_pos (j : ℕ) : 0 < subdivisions j := by unfold subdivisions; positivity

def exponent : ℕ → ℕ
  | 0 => 0
  | j+1 => exponent j + 3072 * 4^j

lemma exponent_eq (j : ℕ) : exponent j + 1024 = 1024 * 4^j := by
  induction j with
  | zero => norm_num [exponent]
  | succ j ih =>
    rw [exponent, pow_succ]
    omega

noncomputable def scale (j : ℕ) : ℝ := 2*width / (2:ℝ)^(exponent j)

lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; have h := width_pos; positivity

lemma scale_zero : scale 0 = 2 * width := by simp [scale, exponent]

lemma scale_step (j : ℕ) : (subdivisions j : ℝ) * scale (j+1) = scale j := by
  rw [scale, scale, exponent, pow_add, subdivisions, Nat.cast_pow]
  have hn : (2:ℝ) ^ (3072 * 4^j) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

def blocks (j : ℕ) : ℕ := 2^(j+20)
def trials (j : ℕ) : ℕ := 2^(2*j+20)
def netSize (j : ℕ) : ℕ := 2^(exponent (j+1)+j+21)
def multiplier (j : ℕ) : ℕ := 2^(3*j+42)

lemma blocks_pos (j : ℕ) : 0 < blocks j := by unfold blocks; positivity

lemma blocks_one_le (j : ℕ) : (1 : ℝ) ≤ blocks j := by
  exact_mod_cast Nat.succ_le_of_lt (blocks_pos j)

lemma product_bound (j : ℕ) : 4 * (blocks j * trials j) ≤ multiplier j := by
  unfold blocks trials multiplier
  rw [← pow_add]
  rw [show (4:ℕ) = 2^2 by decide]
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

lemma length_bound (j : ℕ) : 2 * (blocks j * trials j) + 1 ≤ multiplier j := by
  have h := product_bound j
  have hp : 0 < trials j := by unfold trials; positivity
  have hqp : 0 < blocks j * trials j := Nat.mul_pos (blocks_pos j) hp
  omega

lemma stage_index_le (j : ℕ) : j+1 ≤ 4^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

lemma net_bound (j : ℕ) : netSize j ^ 2 < 2 ^ trials j := by
  unfold netSize trials
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have he := exponent_eq (j+1)
  rw [pow_succ] at he
  have h4 := stage_index_le j
  have hpos : 0 < 4^j := by positivity
  have hpow : 2^(2*j+20) = 1048576 * 4^j := by
    rw [pow_add, pow_mul]
    norm_num
    omega
  rw [hpow]
  omega

noncomputable def mesh (j : ℕ) : ℝ := scale (j+1) / (4 * blocks j)

lemma mesh_pos (j : ℕ) : 0 < mesh j := by
  unfold mesh
  have hp : (0:ℝ) < blocks j := by exact_mod_cast blocks_pos j
  have h := scale_pos (j+1)
  positivity

lemma net_mesh (j : ℕ) : (netSize j : ℝ) * mesh j = width := by
  unfold netSize mesh scale blocks
  push_cast
  rw [show exponent (j + 1) + j + 21 = exponent (j + 1) + (j+20) + 1 by omega,
    pow_add, pow_add, pow_one]
  have hp : (2:ℝ) ^ exponent (j+1) ≠ 0 := by positivity
  have hq : (2:ℝ) ^ (j+20) ≠ 0 := by positivity
  field_simp
  ring

lemma mesh_loss (j : ℕ) : 4 * mesh j / scale (j+1) = 1 / (blocks j : ℝ) := by
  unfold mesh
  have hp : scale (j+1) ≠ 0 := (scale_pos _).ne'
  have hq : (blocks j : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos j).ne'
  field_simp

lemma mesh_small (j : ℕ) : 2 * mesh j ≤ scale (j+1) := by
  unfold mesh
  have hq := blocks_one_le j
  have hs := scale_pos (j+1)
  have hpos : 0 < 4 * (blocks j : ℝ) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  nlinarith

noncomputable def loss (j : ℕ) : ℝ := 1 / (blocks j : ℝ)
noncomputable def threshold (j : ℕ) : ℝ := 1/4000 - 4 * (loss 0 - loss j)

lemma loss_pos (j : ℕ) : 0 < loss j := by
  unfold loss
  have hp : (0:ℝ) < blocks j := by exact_mod_cast blocks_pos j
  positivity

lemma loss_step (j : ℕ) : loss (j+1) = loss j / 2 := by
  unfold loss blocks
  push_cast
  rw [show j+1+20 = j+20+1 by omega, pow_succ]
  ring

lemma loss_cap (j : ℕ) : loss j ≤ loss 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [loss_step]
    linarith [loss_pos j]

lemma threshold_zero : threshold 0 = 1/4000 := by simp [threshold]

lemma threshold_step (j : ℕ) : threshold (j+1) = threshold j - 2/(blocks j : ℝ) := by
  unfold threshold
  rw [loss_step, show (2:ℝ)/(blocks j:ℝ) = 2*loss j by unfold loss; ring]
  ring

lemma threshold_pos (j : ℕ) : 0 < threshold j := by
  have h : 4 * loss 0 < (1:ℝ)/4000 := by norm_num [loss, blocks]
  unfold threshold
  linarith [loss_pos j]

lemma loss_le_threshold (j : ℕ) : 1/(blocks j : ℝ) ≤ threshold j := by
  change loss j ≤ threshold j
  have h : 4 * loss 0 < (1:ℝ)/4000 := by norm_num [loss, blocks]
  unfold threshold
  linarith [loss_pos j]

def capacity : ℕ → ℕ
  | 0 => 1
  | j+1 => capacity j * multiplier j

noncomputable def stepCost (j : ℕ) : ℝ := scale j * capacity (j+1)

private lemma multiplier_grid (j : ℕ) : 2 * multiplier (j+1) ≤ subdivisions j := by
  unfold multiplier subdivisions
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have hj := stage_index_le j
  omega

private lemma scalar_cost_step {l l' n b c : ℝ} (hl' : 0 ≤ l') (hn : 0 ≤ n)
    (hb : 2 * b ≤ c) (hscale : c*l' = l) :
    l' * (n*b) ≤ (l*n)/2 := by
  have h := mul_le_mul_of_nonneg_right hb (mul_nonneg hl' hn)
  nlinarith only [h, congrArg (fun x : ℝ => x*n) hscale]

lemma cost_step (j : ℕ) : stepCost (j+1) ≤ stepCost j / 2 := by
  have hm : (((2 * multiplier (j+1) : ℕ) : ℝ)) ≤ (subdivisions j:ℝ) :=
    Nat.cast_le.mpr (multiplier_grid j)
  push_cast at hm
  change scale (j+1) * (capacity (j+1+1):ℝ) ≤
    (scale j * (capacity (j+1):ℝ))/2
  rw [show capacity (j+1+1) = capacity (j+1) * multiplier (j+1) from rfl, Nat.cast_mul]
  exact scalar_cost_step (scale_pos _).le (Nat.cast_nonneg' (capacity (j+1))) hm (scale_step j)
lemma cost_cap (j : ℕ) : stepCost j ≤ stepCost 0 * (1/2:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    linarith [cost_step j]

lemma cost_initial_pos : 0 < stepCost 0 := by norm_num [stepCost, scale, width, tiles, exponent, capacity, multiplier]

lemma cost_total_small : 2 * stepCost 0 < 1 := by
  norm_num [stepCost, scale, width, tiles, exponent, capacity, multiplier]

lemma scale_half (j : ℕ) : scale (j+1) ≤ scale j/2 := by
  have hn : (2:ℝ) ≤ subdivisions j := by
    exact_mod_cast (show 2 ≤ subdivisions j by
      unfold subdivisions
      have hj := stage_index_le j
      calc
        2 = (2:ℕ)^1 := by decide
        _ ≤ (2:ℕ)^(3072*4^j) := Nat.pow_le_pow_right (by decide) (by omega))
  have h := mul_le_mul_of_nonneg_right hn (scale_pos (j+1)).le
  rw [scale_step j] at h
  linarith

lemma scale_cap (j : ℕ) : scale j ≤ scale 0 * (1/2:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    linarith [scale_half j]

lemma exists_scale_small {η : ℝ} (hη : 0 < η) : ∃ j, 2 * scale j < η := by
  have hs : 0 < 2 * scale 0 := by have h := scale_pos 0; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hη hs) (show (1/2:ℝ) < 1 by norm_num)
  have hj' := (lt_div_iff₀ hs).1 hj
  exact ⟨j, by linarith [scale_cap j, hj']⟩

end MSE4445539

/- One tile has enough measure, and inner regularity gives a compact subset with uniform room inside the open set. -/
namespace MSE4445539

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Some tile of side `s` has enough compact mass to lie inside every translated
box of side `2*s` indexed by that tile. -/
theorem exists_dense_tile {A : Set Plane} (hA : IsOpen A) (hbounded : A ⊆ box 2 0)
    (hvolume : (1 : ENNReal) / 100 < volume A) {M : ℕ} {s : ℝ} (hs : 0 < s)
    (hMs : (M : ℝ) * s = 2) :
    ∃ c : Plane, ∃ K : Set Plane, IsCompact K ∧ K ⊆ A ∧
      ∀ x ∈ box s c, (1 : ℝ) / 4000 ≤ density K (2*s) (diagonal s) x := by
  classical
  have hboxFinite : volume (box 2 (0 : Plane)) ≠ ⊤ := by
    rw [box_volume (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_ne_top
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hboxFinite (measure_mono hbounded)
  obtain ⟨K, hKA, hK, hKvol⟩ := hA.measurableSet.exists_lt_isCompact_of_ne_top hAfin hvolume
  have hKbox := hKA.trans hbounded
  have hKfin : volume K ≠ ⊤ := ne_top_of_le_ne_top hboxFinite (measure_mono hKbox)
  have hKreal : (1 : ℝ)/100 < (volume K).toReal := by
    have h := (ENNReal.toReal_lt_toReal (by norm_num : (1 : ENNReal)/100 ≠ ⊤) hKfin).2 hKvol
    simpa [ENNReal.toReal_div] using h
  have hwhole : (1 : ℝ)/1000 < density K 2 0 0 := by
    unfold density
    rw [sub_zero, Set.inter_eq_left.mpr hKbox]
    norm_num
    linarith
  have hM : 0 < M := by
    by_contra hn
    have heq : M = 0 := Nat.eq_zero_of_not_pos hn
    simp [heq] at hMs
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have havg := density_split hK.isClosed.measurableSet hM hs (0 : Plane) (0 : Plane)
  rw [hMs] at havg
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → Fin M,
      (1 : ℝ)/1000 ≤ density K s (0 - offset s z) 0 := by
    by_contra hsome
    push Not at hsome
    have hub : (∑ z : Fin 2 → Fin M, density K s (0 - offset s z) 0) ≤
        ∑ _ : Fin 2 → Fin M, (1 : ℝ)/1000 :=
      Finset.sum_le_sum fun z _ => (hsome z).le
    rw [havg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hub
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hwhole (sq_pos_of_pos hMreal))) hub
  let c := offset s z
  refine ⟨c, K, hK, hKA, ?_⟩
  intro x hx
  have hsub : box s c ⊆ box (2*s) (x - diagonal s) := by
    intro y hy i
    have hy' := hy i
    have hx' := hx i
    change x i - s ≤ y i ∧ y i < x i - s + 2 * s
    exact ⟨by linarith [hx'.2, hy'.1], by linarith [hx'.1, hy'.2]⟩
  have hmass := ENNReal.toReal_mono (box_inter_finite K (by positivity : 0 ≤ 2*s) (x - diagonal s))
    (measure_mono (show K ∩ box s c ⊆ K ∩ box (2*s) (x - diagonal s) from
      fun y hy => ⟨hy.1, hsub hy.2⟩))
  have hz' : (1 : ℝ)/1000 * s^2 ≤ (volume (K ∩ box s c)).toReal := by
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mp
    simpa [density, c] using hz
  unfold density
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 2*s))).2
  nlinarith [hz', hmass]

end MSE4445539

/- Smooth transitions visit the points and use the unused length on a final segment. -/
open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace OMA.DenseTranslateCurve

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def gate (n i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * t - (i : ℝ))

private theorem gate_smooth (n i : ℕ) (k : ℕ∞) :
    ContDiff ℝ (k : WithTop ℕ∞) (gate n i) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem gate_one (n i : ℕ) : ContDiff ℝ 1 (gate n i) := by
  simpa using gate_smooth n i (1 : ℕ∞)

private theorem gate_deriv_nonneg (n i : ℕ) (t : ℝ) : 0 ≤ deriv (gate n i) t := by
  apply Monotone.deriv_nonneg
  intro a b hab
  exact Real.smoothTransition.monotone
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)) _)

private theorem gate_deriv_eq_zero_left (n i : ℕ) (t : ℝ)
    (h : (n : ℝ) * t - (i : ℝ) ≤ 0) : deriv (gate n i) t = 0 := by
  have hmin : IsLocalMin (gate n i) t := by
    apply Filter.Eventually.of_forall
    intro s
    exact (Real.smoothTransition.zero_of_nonpos h).trans_le (Real.smoothTransition.nonneg _)
  exact hmin.deriv_eq_zero

private theorem gate_deriv_eq_zero_right (n i : ℕ) (t : ℝ)
    (h : 1 ≤ (n : ℝ) * t - (i : ℝ)) : deriv (gate n i) t = 0 := by
  have hmax : IsLocalMax (gate n i) t := by
    apply Filter.Eventually.of_forall
    intro s
    exact (Real.smoothTransition.le_one _).trans_eq (Real.smoothTransition.one_of_one_le h).symm
  exact hmax.deriv_eq_zero

private theorem active_unique (n : ℕ) (t : ℝ) {i j : ℕ}
    (hi : deriv (gate n i) t ≠ 0) (hj : deriv (gate n j) t ≠ 0) : i = j := by
  have hi0 : 0 < (n : ℝ) * t - i := lt_of_not_ge fun h => hi (gate_deriv_eq_zero_left n i t h)
  have hi1 : (n : ℝ) * t - i < 1 := lt_of_not_ge fun h => hi (gate_deriv_eq_zero_right n i t h)
  have hj0 : 0 < (n : ℝ) * t - j := lt_of_not_ge fun h => hj (gate_deriv_eq_zero_left n j t h)
  have hj1 : (n : ℝ) * t - j < 1 := lt_of_not_ge fun h => hj (gate_deriv_eq_zero_right n j t h)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

private noncomputable def path (n : ℕ) (p : ℕ → V) (t : ℝ) : V :=
  p 0 + ∑ i ∈ Finset.range n, gate n i t • (p (i + 1) - p i)

private theorem path_smooth (n : ℕ) (p : ℕ → V) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (path n p) := by
  exact contDiff_const.add (ContDiff.sum fun i _ => (gate_smooth n i ⊤).smul contDiff_const)

private theorem path_deriv (n : ℕ) (p : ℕ → V) (t : ℝ) :
    deriv (path n p) t = ∑ i ∈ Finset.range n, deriv (gate n i) t • (p (i+1) - p i) := by
  have hd (i : ℕ) : HasDerivAt (gate n i) (deriv (gate n i) t) t :=
    ((gate_one n i).differentiable (by norm_num) t).hasDerivAt
  exact ((HasDerivAt.fun_sum (u := Finset.range n)
    (fun i _ => (hd i).smul_const (p (i+1)-p i))).const_add (p 0)).deriv

private theorem path_speed (n : ℕ) (p : ℕ → V) (t : ℝ) :
    ‖deriv (path n p) t‖ = ∑ i ∈ Finset.range n, ‖p (i+1)-p i‖ * deriv (gate n i) t := by
  rw [path_deriv]
  classical
  by_cases h : ∃ i ∈ Finset.range n, deriv (gate n i) t ≠ 0
  · obtain ⟨i, hi, hia⟩ := h
    have hz : ∀ j : ℕ, j ≠ i → deriv (gate n j) t = 0 := by
      intro j hne
      by_contra hj
      exact hne (active_unique n t hj hia)
    have hv : (∑ j ∈ Finset.range n, deriv (gate n j) t • (p (j+1)-p j)) =
        deriv (gate n i) t • (p (i+1)-p i) :=
      Finset.sum_eq_single i (fun j _ hne => by simp [hz j hne]) (fun hni => (hni hi).elim)
    have hs : (∑ j ∈ Finset.range n, ‖p (j+1)-p j‖ * deriv (gate n j) t) =
        ‖p (i+1)-p i‖ * deriv (gate n i) t :=
      Finset.sum_eq_single i (fun j _ hne => by simp [hz j hne]) (fun hni => (hni hi).elim)
    rw [hv, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (gate_deriv_nonneg n i t), mul_comm]
  · push Not at h
    have hv : (∑ j ∈ Finset.range n, deriv (gate n j) t • (p (j+1)-p j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [h j hj]
    have hs : (∑ j ∈ Finset.range n, ‖p (j+1)-p j‖ * deriv (gate n j) t) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [h j hj]
    rw [hv, hs, norm_zero]

private theorem path_length (n : ℕ) (p : ℕ → V) :
    (∫ t in (0 : ℝ)..1, ‖deriv (path n p) t‖) = ∑ i ∈ Finset.range n, ‖p (i+1)-p i‖ := by
  have heq : (fun t => ‖deriv (path n p) t‖) =
      fun t => ∑ i ∈ Finset.range n, ‖p (i+1)-p i‖ * deriv (gate n i) t :=
    funext (path_speed n p)
  rw [heq, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub]
    · have hi' : (i : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have h1 : gate n i 1 = 1 := by
        apply Real.smoothTransition.one_of_one_le
        linarith
      have h0 : gate n i 0 = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        simp
      simp [h1, h0]
    · exact fun t _ => (gate_one n i).differentiable (by norm_num) t
    · exact (gate_one n i).continuous_deriv_one.intervalIntegrable _ _
  · intro i _
    exact (continuous_const.mul (gate_one n i).continuous_deriv_one).intervalIntegrable _ _

private theorem path_hits {n : ℕ} (hn : 0 < n) (p : ℕ → V) {i : ℕ} (hi : i ≤ n) :
    path n p ((i : ℝ) / (n : ℝ)) = p i := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((i : ℝ) / (n : ℝ)) = i := by field_simp
  have hfilter : (Finset.range n).filter (fun j => j < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hi, h⟩⟩
  have telescoping (k : ℕ) : (∑ j ∈ Finset.range k, (p (j+1)-p j)) = p k-p 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; abel
  have hs : (∑ j ∈ Finset.range n, gate n j ((i : ℝ) / (n : ℝ)) • (p (j+1)-p j)) =
      ∑ j ∈ Finset.range i, (p (j+1)-p j) := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    unfold gate
    rw [hc]
    split_ifs with hj
    · have hj' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    · have hj' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_not_gt hj
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hj'), zero_smul]
  rw [path, hs, telescoping]
  abel

/-- A finite walk of chord length at most one is contained in the image of a smooth
unit-length curve on the unit interval. One final straight segment supplies any missing length. -/
theorem smooth_curve_through_walk (p : ℕ → V) (n : ℕ) (e : V) (he : ‖e‖ = 1)
    (hlen : (∑ i ∈ Finset.range n, ‖p (i+1)-p i‖) ≤ 1) :
    ∃ γ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) = 1 ∧
      ∀ i ≤ n, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = p i := by
  let L := ∑ i ∈ Finset.range n, ‖p (i+1)-p i‖
  let q (i : ℕ) := if i ≤ n then p i else p n + (1-L) • e
  have hq (i : ℕ) (hi : i ≤ n) : q i = p i := if_pos hi
  have hlast : q (n+1) - q n = (1-L) • e := by
    simp [q]
  have hsum : (∑ i ∈ Finset.range n, ‖q (i+1)-q i‖) = L := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hq _ (Nat.succ_le_of_lt hi'), hq _ hi'.le]
  refine ⟨path (n+1) q, path_smooth _ _, ?_, ?_⟩
  · rw [path_length, Finset.sum_range_succ, hsum, hlast, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlen), he, mul_one]
    ring
  · intro i hi
    have hnR : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    have hiR : (i : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast hi.trans (Nat.le_succ n)
    refine ⟨(i : ℝ) / ((n+1 : ℕ) : ℝ), ⟨by positivity, (div_le_one hnR).mpr hiR⟩, ?_⟩
    exact (path_hits (Nat.succ_pos _) q (hi.trans (Nat.le_succ _))).trans (hq i hi)

end OMA.DenseTranslateCurve

namespace MSE4445539

theorem smooth_visit {n : ℕ} (p : Fin (n+1) → EuclideanSpace ℝ (Fin 2))
    (h : (∑ i : Fin n, dist (p i.castSucc) (p i.succ)) < 1) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∫ t in (0:ℝ)..1, ‖deriv γ t‖) = 1 ∧
      ∀ i, ∃ t ∈ Set.Icc (0:ℝ) 1, γ t = p i := by
  let q (i : ℕ) := if hi : i < n+1 then p ⟨i,hi⟩ else p 0
  have hq (i : Fin (n+1)) : q i = p i := dif_pos i.isLt
  let e : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hsum : (∑ i ∈ Finset.range n, ‖q (i+1)-q i‖) =
      ∑ i : Fin n, dist (p i.castSucc) (p i.succ) := by
    calc
      _ = ∑ i : Fin n, ‖q ((i : ℕ)+1)-q i‖ :=
        (Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖q (i+1)-q i‖) n).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show q ((i : ℕ)+1) = p i.succ from hq i.succ,
          show q (i : ℕ) = p i.castSucc from hq i.castSucc,
          dist_comm, dist_eq_norm]
  obtain ⟨γ, hs, hl, hv⟩ := OMA.DenseTranslateCurve.smooth_curve_through_walk q n e he (hsum.trans_le h.le)
  refine ⟨γ, hs, hl, ?_⟩
  intro i
  obtain ⟨t, ht, heq⟩ := hv i (Nat.le_of_lt_succ i.isLt)
  exact ⟨t, ht, heq.trans (hq i)⟩

end MSE4445539

/- Detours return to the old walk so that earlier points and short edges are retained. -/
open scoped BigOperators ENNReal Topology

namespace MSE4445539

section MetricWalk

variable {V : Type*}

private noncomputable def fromCost [PseudoMetricSpace V] (p : V) : List V → ℝ
  | [] => 0
  | q :: qs => dist p q + fromCost q qs

noncomputable def chordLength [PseudoMetricSpace V] : List V → ℝ
  | [] => 0
  | p :: ps => fromCost p ps

private def detourTail (p : V) (children : List V) : List V :=
  children.flatMap (fun q => [q,p])

def detour (p : V) (children : List V) : List V := p :: detourTail p children

def refineWalk (ps : List V) (children : V → List V) : List V :=
  ps.flatMap (fun q => detour q (children q))

theorem mem_refineWalk_parent {ps : List V} {children : V → List V} {p : V}
    (hp : p ∈ ps) : p ∈ refineWalk ps children := by
  exact List.mem_flatMap.mpr ⟨p,hp,by simp [detour]⟩

theorem mem_refineWalk_child {ps : List V} {children : V → List V} {p q : V}
    (hp : p ∈ ps) (hq : q ∈ children p) : q ∈ refineWalk ps children := by
  refine List.mem_flatMap.mpr ⟨p,hp,List.mem_cons.mpr (Or.inr ?_)⟩
  exact List.mem_flatMap.mpr ⟨q,hq,by simp⟩

theorem refineWalk_ne_nil {ps : List V} (children : V → List V) (hs : ps ≠ []) :
    refineWalk ps children ≠ [] := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have hp := mem_refineWalk_parent (children := children) (List.mem_cons_self : p ∈ p :: ps)
    intro heq
    simp [heq] at hp

private theorem length_detourTail (p : V) (cs : List V) :
    (detourTail p cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    change (q :: p :: detourTail p cs).length = 2 * (q :: cs).length
    simp only [List.length_cons, ih]
    omega

theorem length_refineWalk_le (ps : List V) (children : V → List V) (k : ℕ)
    (hlen : ∀ p ∈ ps, (children p).length ≤ k) :
    (refineWalk ps children).length ≤ ps.length * (2*k+1) := by
  induction ps with
  | nil => simp [refineWalk]
  | cons p ps ih =>
    have hp := hlen p List.mem_cons_self
    have hrest := ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
    have hd : (detour p (children p)).length ≤ 2*k+1 := by
      simp only [detour, List.length_cons, length_detourTail]
      omega
    change (detour p (children p) ++ refineWalk ps children).length ≤ (ps.length+1) * (2*k+1)
    rw [List.length_append, Nat.add_mul, one_mul, add_comm (ps.length * (2*k+1))]
    exact add_le_add hd hrest

variable [PseudoMetricSpace V]

private theorem fromCost_detour_le (p : V) (xs ys : List V) (r : ℝ)
    (h : ∀ q ∈ xs, dist p q ≤ r) :
    fromCost p (detourTail p xs ++ ys) ≤ 2*(xs.length : ℝ)*r + fromCost p ys := by
  induction xs with
  | nil => simp [detourTail]
  | cons q xs ih =>
    have hq := h q List.mem_cons_self
    have hrest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change dist p q + (dist q p + fromCost p (detourTail p xs ++ ys)) ≤ _
    rw [dist_comm q p]
    simp only [List.length_cons, Nat.cast_succ]
    linarith

private theorem fromCost_refineWalk_le (start : V) (ps : List V) (children : V → List V)
    (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hlen : ∀ p ∈ ps, (children p).length ≤ k)
    (hedge : ∀ p ∈ ps, ∀ q ∈ children p, dist p q ≤ r) :
    fromCost start (refineWalk ps children) ≤ fromCost start ps + 2*(ps.length : ℝ)*(k : ℝ)*r := by
  induction ps generalizing start with
  | nil => simp [refineWalk]
  | cons p ps ih =>
    have hd := fromCost_detour_le p (children p) (refineWalk ps children) r
      (hedge p List.mem_cons_self)
    have hrest := ih p (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
      (fun q hq => hedge q (List.mem_cons_of_mem _ hq))
    have hk : ((children p).length : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hlen p (List.mem_cons_self : p ∈ p :: ps)
    have hbound : 2 * ((children p).length : ℝ) * r ≤ 2 * (k : ℝ) * r := by
      gcongr
    change dist start p + fromCost p (detourTail p (children p) ++ refineWalk ps children) ≤
      dist start p + fromCost p ps + 2 * (((p :: ps).length : ℕ) : ℝ) * (k : ℝ) * r
    simp only [List.length_cons, Nat.cast_succ]
    linarith

theorem chordLength_refineWalk_le (ps : List V) (children : V → List V)
    (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hlen : ∀ p ∈ ps, (children p).length ≤ k)
    (hedge : ∀ p ∈ ps, ∀ q ∈ children p, dist p q ≤ r) :
    chordLength (refineWalk ps children) ≤ chordLength ps + 2*(ps.length : ℝ)*(k : ℝ)*r := by
  cases ps with
  | nil => simp [refineWalk, chordLength]
  | cons p ps =>
    have hh := fromCost_refineWalk_le p (p :: ps) children k r hr hlen hedge
    simpa [refineWalk, detour, fromCost, chordLength] using hh

private theorem fromCost_eq_fin_sum (p : V) (ps : List V) :
    fromCost p ps = ∑ i : Fin ps.length,
      dist ((p :: ps).get i.castSucc) ((p :: ps).get i.succ) := by
  induction ps generalizing p with
  | nil => simp [fromCost]
  | cons q ps ih =>
    change fromCost p (q :: ps) = ∑ i : Fin (ps.length+1),
      dist ((p :: q :: ps).get i.castSucc) ((p :: q :: ps).get i.succ)
    rw [Fin.sum_univ_succ]
    change dist p q + fromCost q ps = dist p q + ∑ i : Fin ps.length,
      dist ((q :: ps).get i.castSucc) ((q :: ps).get i.succ)
    rw [ih]

end MetricWalk

theorem smooth_visit_list {ps : List (EuclideanSpace ℝ (Fin 2))}
    (hne : ps ≠ []) (hlen : chordLength ps < 1) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) = 1 ∧
      ∀ q ∈ ps, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = q := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have hsum : (∑ i : Fin ps.length, dist ((p :: ps).get i.castSucc) ((p :: ps).get i.succ)) < 1 :=
      (fromCost_eq_fin_sum p ps).symm.trans_lt hlen
    obtain ⟨γ, hs, hl, hv⟩ := smooth_visit (p :: ps).get hsum
    refine ⟨γ, hs, hl, ?_⟩
    intro q hq
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨t, ht, hv'⟩ := hv ⟨i,hi⟩
    exact ⟨t, ht, hv'.trans heq⟩

end MSE4445539

/- After finitely many stages the compact set's positive distance from the complement of the open set absorbs the last error. -/
namespace MSE4445539

open MeasureTheory Set
open scoped ENNReal

private lemma walks {K : Set Plane} (hK : MeasurableSet K) (c : Plane)
    (hstart : ∀ x ∈ box width c, (1:ℝ)/4000 ≤ density K (2*width) (diagonal width) x)
    (j : ℕ) :
    ∃ ps : List Plane, ps ≠ [] ∧ ps.length ≤ capacity j ∧
      chordLength ps ≤ 2 * stepCost 0 * (1-(1/2:ℝ)^j) ∧
      ∀ x ∈ box width c, ∃ p ∈ ps, threshold j ≤ density K (scale j) p x := by
  induction j with
  | zero =>
    refine ⟨[diagonal width], by simp, by simp [capacity], ?_, ?_⟩
    · change (0:ℝ) ≤ 2 * stepCost 0 * (1-(1/2:ℝ)^0)
      simp
    · intro x hx
      refine ⟨diagonal width, by simp, ?_⟩
      rw [threshold_zero, scale_zero]
      exact hstart x hx
  | succ j ih =>
    obtain ⟨ps, hps, hlen, hcost, hold⟩ := ih
    have hold' : ∀ x ∈ box width c, ∃ p ∈ ps,
        threshold j ≤ density K ((subdivisions j:ℝ)*scale (j+1)) p x := by
      rw [scale_step j]
      exact hold
    obtain ⟨cs, hcslen, hcsdist, hcshit⟩ :=
      stage_children K hK (subdivisions_pos j) (blocks_pos j) (scale_pos (j+1))
        (mesh_pos j) (net_mesh j) (mesh_loss j).le (mesh_small j) (net_bound j)
        (threshold j) (loss_le_threshold j) c ps hold'
    have Hlen : ∀ p ∈ ps, (cs p).length ≤ blocks j*trials j := fun p _ => (hcslen p).le
    refine ⟨refineWalk ps cs, refineWalk_ne_nil cs hps, ?_, ?_, ?_⟩
    · calc
        _ ≤ ps.length * (2*(blocks j * trials j)+1) :=
          length_refineWalk_le ps cs _ Hlen
        _ ≤ capacity j * multiplier j := Nat.mul_le_mul hlen (length_bound j)
        _ = capacity (j+1) := rfl
    · have hdist : ∀ p ∈ ps, ∀ q ∈ cs p, dist p q ≤ 2*scale j := by
        intro p _ q hq
        simpa only [scale_step j] using hcsdist p q hq
      have hs := scale_pos j
      have hstep := chordLength_refineWalk_le ps cs (blocks j*trials j) (2*scale j)
        (by positivity) Hlen hdist
      have hlR : (ps.length:ℝ) ≤ capacity j := Nat.cast_le.mpr hlen
      have hmR : 4 * ((blocks j * trials j : ℕ) : ℝ) ≤ multiplier j := by
        have h : ((4 * (blocks j * trials j):ℕ):ℝ) ≤ (multiplier j:ℝ) :=
          Nat.cast_le.mpr (product_bound j)
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
      have hKnonneg : 0 ≤ 4 * ((blocks j * trials j:ℕ):ℝ) :=
        mul_nonneg (by norm_num) (Nat.cast_nonneg' _)
      have hmul := mul_le_mul hlR hmR hKnonneg (Nat.cast_nonneg' (capacity j))
      have hmul' := mul_le_mul_of_nonneg_right hmul hs.le
      have hinc : 2 * (ps.length:ℝ) * ((blocks j * trials j : ℕ):ℝ) * (2*scale j) ≤
          stepCost j := by
        unfold stepCost
        rw [show capacity (j+1) = capacity j * multiplier j from rfl]
        simp only [Nat.cast_mul] at hmul' ⊢
        nlinarith only [hmul']
      calc
        _ ≤ chordLength ps + stepCost j := hstep.trans (add_le_add_right hinc _)
        _ ≤ 2 * stepCost 0 * (1-(1/2:ℝ)^(j+1)) := by
          rw [pow_succ]
          linarith [cost_cap j]
    · intro x hx
      obtain ⟨p, hp, r, hr, hd⟩ := hcshit x hx
      exact ⟨r, mem_refineWalk_child hp hr, by rwa [threshold_step j]⟩

private lemma ball_in_box (c : Plane) {s : ℝ} (hs : 0 < s) :
    Metric.ball (c + diagonal (s/2)) (s/4) ⊆ box s c := by
  intro x hx i
  have h := (PiLp.dist_apply_le x (c + diagonal (s/2)) i).trans_lt (Metric.mem_ball.mp hx)
  rw [Real.dist_eq] at h
  change |x i - (c i + s/2)| < s/4 at h
  have h' := abs_lt.mp h
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

private lemma positive_density_witness {K : Set Plane} {l : ℝ} {p x : Plane}
    (h : 0 < density K l p x) : (K ∩ box l (x-p)).Nonempty := by
  by_contra! hc
  have he : K ∩ box l (x-p) = ∅ := by
    simpa only [Set.not_nonempty_iff_eq_empty] using hc
  simp [density, he] at h

theorem dense_translates {A : Set Plane} (hA : IsOpen A) (hbounded : A ⊆ box 2 0)
    (hvolume : (1:ENNReal)/100 < volume A) :
    ∃ (γ : ℝ → Plane) (c : Plane), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∫ t in (0:ℝ)..1, ‖deriv γ t‖) = 1 ∧
      Metric.ball c (width/4) ⊆
        {x | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ a ∈ A, x = γ t + a} := by
  obtain ⟨c, K, hK, hKA, hstart⟩ := exists_dense_tile hA hbounded hvolume width_pos tiles_width
  obtain ⟨η, hη, hthick⟩ := hK.exists_thickening_subset_open hA hKA
  obtain ⟨j, hj⟩ := exists_scale_small hη
  obtain ⟨ps, hps, _, hcost, hhit⟩ := walks hK.isClosed.measurableSet c hstart j
  have hchord : chordLength ps < 1 := by
    refine hcost.trans_lt (lt_of_le_of_lt ?_ cost_total_small)
    have hp : 0 ≤ (1/2:ℝ)^j := by positivity
    nlinarith only [hp, cost_initial_pos, mul_nonneg hp cost_initial_pos.le]
  obtain ⟨γ, hγ, hlength, hvisit⟩ := smooth_visit_list hps hchord
  refine ⟨γ, c + diagonal (width/2), hγ, hlength, fun x hx => ?_⟩
  obtain ⟨p, hp, hd⟩ := hhit x (ball_in_box c width_pos hx)
  obtain ⟨k, hk, hbox⟩ := positive_density_witness ((threshold_pos j).trans_le hd)
  have ht : x-p ∈ Metric.thickening η K :=
    Metric.mem_thickening_iff.mpr ⟨k, hk,
      by rw [dist_comm]; exact (dist_box_le (scale_pos j).le hbox).trans_lt hj⟩
  obtain ⟨t, ht', hγt⟩ := hvisit p hp
  refine ⟨t, ht', x-p, hthick ht, ?_⟩
  rw [hγt]
  abel

end MSE4445539


open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4445539.main) := by
  intro h
  obtain ⟨A, hA, hsubset, hvolume, havoid⟩ :=
    h (MSE4445539.width / 4) (div_pos MSE4445539.width_pos (by norm_num))
  have hbounded : A ⊆ MSE4445539.box 2 0 := by
    intro x hx i
    have hs := hsubset hx
    change (x 0 ∈ Set.Icc (0:ℝ) 1) ∧ (x 1 ∈ Set.Icc (0:ℝ) 1) at hs
    fin_cases i
    · change 0 ≤ x 0 ∧ x 0 < 0 + 2
      exact ⟨hs.1.1, by linarith [hs.1.2]⟩
    · change 0 ≤ x 1 ∧ x 1 < 0 + 2
      exact ⟨hs.2.1, by linarith [hs.2.2]⟩
  obtain ⟨γ, c, hγ, hlength, hcenter⟩ :=
    MSE4445539.dense_translates hA hbounded hvolume
  exact (havoid γ hγ hlength c) hcenter
