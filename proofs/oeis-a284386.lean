import OMAStatements.S_oeis_a284386
import Mathlib

open OMA.S_oeis_a284386

noncomputable def mo284d (w : List Bool) : ℝ :=
  (w.count false : ℝ) - (5 - Real.sqrt 13) / 6 * w.length

theorem a284_morph_cons (x : Bool) (w : List Bool) : morph (x :: w) = tile x ++ morph w := by
  simp [morph, List.flatMap_cons]

theorem a284_morph_append (u w : List Bool) : morph (u ++ w) = morph u ++ morph w := by
  simp [morph, List.flatMap_append]

theorem a284_counts (w : List Bool) :
    (morph w).count false = w.count true ∧
    (morph w).count true = 3 * w.count true + w.count false ∧
    (morph w).length = 4 * w.count true + w.count false := by
  induction w with
  | nil => simp [morph]
  | cons x w ih =>
    rw [a284_morph_cons]
    cases x <;> simp [tile, List.count_cons, ih.1, ih.2.1, ih.2.2] <;> omega

theorem a284_len (w : List Bool) : w.length = w.count true + w.count false := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.count_cons, List.count_cons, List.length_cons, ih]
    cases x <;> simp <;> omega

theorem a284_d_append (u w : List Bool) : mo284d (u ++ w) = mo284d u + mo284d w := by
  simp only [mo284d, List.count_append, List.length_append]; push_cast; ring

theorem a284_d_morph (w : List Bool) :
    mo284d (morph w) = (3 - Real.sqrt 13) / 2 * mo284d w := by
  have hq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, -, h3⟩ := a284_counts w
  have hl := a284_len w
  simp only [mo284d, h1, h3, hl]
  push_cast
  linear_combination ((w.count true : ℝ) / 12 + (w.count false : ℝ) / 12) * hq

theorem a284_decomp : ∀ (w a : List Bool) (c : Bool) (z : List Bool), morph w = a ++ c :: z →
    ∃ w1 d w2 tp tz, w = w1 ++ d :: w2 ∧ a = morph w1 ++ tp ∧ tile d = tp ++ c :: tz := by
  intro w
  induction w with
  | nil => intro a c z h; simp [morph] at h
  | cons x w ih =>
    intro a c z h
    rw [a284_morph_cons] at h
    rcases List.append_eq_append_iff.mp h.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rcases a' with _ | ⟨c0, a''⟩
      · simp only [List.append_nil, List.nil_append] at h1 h2
        obtain ⟨w1, d, w2, tp, tz, e1, e2, e3⟩ := ih [] c z h2.symm
        refine ⟨x :: w1, d, w2, tp, tz, by rw [e1]; rfl, ?_, e3⟩
        rw [a284_morph_cons, ← h1, List.append_assoc, ← e2, List.append_nil]
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact ⟨[], x, w, a, a'', rfl, by simp [morph], h1⟩
    · obtain ⟨w1, d, w2, tp, tz, e1, e2, e3⟩ := ih c' c z h2
      refine ⟨x :: w1, d, w2, tp, tz, by rw [e1]; rfl, ?_, e3⟩
      rw [h1, e2, a284_morph_cons, List.append_assoc]

theorem a284_inv : ∀ (t : ℕ) (a : List Bool) (c : Bool) (z : List Bool), iter t = a ++ c :: z →
    (c = true → -37/100 ≤ mo284d a ∧ mo284d a ≤ 42/100) ∧
    (c = false → -60/100 ≤ mo284d a ∧ mo284d a ≤ -35/100) := by
  have hq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hlo : 36055/10000 < Real.sqrt 13 := by nlinarith
  have hhi : Real.sqrt 13 < 36056/10000 := by nlinarith
  intro t
  induction t with
  | zero =>
    intro a c z h
    rcases a with _ | ⟨x, a⟩
    · simp only [iter, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      norm_num [mo284d]
    · simp [iter] at h
  | succ t ih =>
    intro a c z h
    obtain ⟨w1, d, w2, tp, tz, e1, e2, e3⟩ := a284_decomp _ a c z h
    have hI := ih w1 d w2 e1
    rw [e2, a284_d_append, a284_d_morph]
    set q := Real.sqrt 13 with hqdef
    set e := mo284d w1 with hedef
    cases d
    · have hb := hI.2 rfl
      rcases tp with _ | ⟨x1, tp⟩
      · simp only [tile, List.nil_append, List.cons.injEq] at e3
        obtain ⟨rfl, -⟩ := e3
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [mo284d, List.count_nil, List.length_nil]
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le)]
      · simp [tile] at e3
    · have hb := hI.1 rfl
      rcases tp with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, tp⟩⟩⟩⟩
      all_goals simp only [tile, List.nil_append, List.cons_append, List.cons.injEq] at e3
      · obtain ⟨rfl, -⟩ := e3
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [mo284d, List.count_nil, List.length_nil]
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le)]
      · obtain ⟨rfl, rfl, -⟩ := e3
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [mo284d, List.count_cons, List.count_nil, List.length_cons, List.length_nil]
        norm_num
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le)]
      · obtain ⟨rfl, rfl, rfl, -⟩ := e3
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        simp only [mo284d, List.count_cons, List.count_nil, List.length_cons, List.length_nil]
        norm_num
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le)]
      · obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e3
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [mo284d, List.count_cons, List.count_nil, List.length_cons, List.length_nil]
        norm_num
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
          mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le)]
      · simp at e3

theorem a284_prefix (t : ℕ) : ∃ y, iter (t + 1) = iter t ++ y := by
  induction t with
  | zero => exact ⟨[true, false, true], rfl⟩
  | succ t ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨morph y, ?_⟩
    show morph (iter (t + 1)) = morph (iter t) ++ morph y
    rw [hy, a284_morph_append]

theorem a284_prefix_le (t1 t2 : ℕ) (h : t1 ≤ t2) : ∃ y, iter t2 = iter t1 ++ y := by
  induction t2 with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ t ih =>
    rcases Nat.lt_or_ge t1 (t + 1) with h' | h'
    · obtain ⟨y, hy⟩ := ih (by omega)
      obtain ⟨y', hy'⟩ := a284_prefix t
      exact ⟨y ++ y', by rw [hy', hy, List.append_assoc]⟩
    · exact ⟨[], by rw [show t1 = t + 1 by omega]; simp⟩

theorem a284_grow (t : ℕ) : t + 1 ≤ (iter t).count true ∧ t ≤ (iter t).count false := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    obtain ⟨h1, h2, -⟩ := a284_counts (iter t)
    show t + 1 + 1 ≤ (morph (iter t)).count true ∧ t + 1 ≤ (morph (iter t)).count false
    rw [h1, h2]; omega

theorem a284_occ : ∀ (l : List Bool) (b : Bool) (j : ℕ), 1 ≤ j → j ≤ l.count b →
    ∃ a z, l = a ++ b :: z ∧ a.count b + 1 = j := by
  intro l
  induction l with
  | nil => intro b j h1 h2; simp at h2; omega
  | cons x l ih =>
    intro b j h1 h2
    by_cases hx : x = b
    · subst hx
      by_cases hj : j = 1
      · exact ⟨[], l, rfl, by simp [hj]⟩
      · rw [List.count_cons_self] at h2
        obtain ⟨a, z, e1, e2⟩ := ih x (j - 1) (by omega) (by omega)
        exact ⟨x :: a, z, by rw [e1]; rfl, by rw [List.count_cons_self]; omega⟩
    · rw [List.count_cons_of_ne hx] at h2
      obtain ⟨a, z, e1, e2⟩ := ih b j h1 h2
      exact ⟨x :: a, z, by rw [e1]; rfl, by rw [List.count_cons_of_ne hx]; omega⟩

theorem a284_uniq : ∀ (a1 a2 z1 z2 : List Bool) (b : Bool), a1 ++ b :: z1 = a2 ++ b :: z2 →
    a1.count b = a2.count b → a1 = a2 := by
  intro a1
  induction a1 with
  | nil =>
    intro a2 z1 z2 b h hc
    rcases a2 with _ | ⟨y, a2⟩
    · rfl
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hc
  | cons x a1 ih =>
    intro a2 z1 z2 b h hc
    rcases a2 with _ | ⟨y, a2⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hc
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih a2 z1 z2 b h (by simpa [List.count_cons] using hc)]

theorem OMA.solution : type_of% @OMA.S_oeis_a284386.main := by
  have hq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hlo : 36055/10000 < Real.sqrt 13 := by nlinarith
  have hhi : Real.sqrt 13 < 36056/10000 := by nlinarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h3hi : Real.sqrt 3 < 17321/10000 := by nlinarith
  have hp1 : prefixCount false 1 = 0 := by decide
  have hp3 : prefixCount true 3 = 2 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hp1]; simp only [printedR]; push_cast; linarith
  · rw [hp3]; simp only [s]; push_cast; linarith
  · have e1 : (297/1000 : ℝ) < 1 / printedR := by
      simp only [printedR]; rw [one_div_div, lt_div_iff₀ (by linarith)]; linarith
    have e2 : (767/1000 : ℝ) < 1 / s := by
      simp only [s]; rw [one_div_div, lt_div_iff₀ (by linarith)]; linarith
    intro h; linarith
  · simp only [r, s]
    have hA : 5 + Real.sqrt 13 ≠ 0 := by linarith
    have hB : Real.sqrt 13 - 1 ≠ 0 := by linarith
    rw [one_div_div, one_div_div, div_add_div _ _ hA hB, div_eq_one_iff_eq (mul_ne_zero hA hB)]
    linear_combination (-1 : ℝ) * hq
  · intro b j hj
    have hc : j ≤ (iter j).count b := by
      rcases b with _ | _
      · exact (a284_grow j).2
      · exact le_trans (Nat.le_succ j) (a284_grow j).1
    obtain ⟨a, z, e1, e2⟩ := a284_occ (iter j) b j hj hc
    refine ⟨a.length + 1, ⟨j, a, z, e1, e2, rfl⟩, ?_⟩
    rintro p ⟨t, a', z', e1', e2', rfl⟩
    obtain ⟨y1, hy1⟩ := a284_prefix_le j (max j t) (le_max_left _ _)
    obtain ⟨y2, hy2⟩ := a284_prefix_le t (max j t) (le_max_right _ _)
    rw [e1, List.append_assoc, List.cons_append] at hy1
    rw [e1', List.append_assoc, List.cons_append] at hy2
    have he := a284_uniq a' a (z' ++ y2) (z ++ y1) b (hy2.symm.trans hy1) (by omega)
    rw [he]
  · rintro j u v ⟨t, a, z, e1, e2, e3⟩ ⟨t', a', z', e1', e2', e3'⟩
    have hb := (a284_inv t a false z e1).2 rfl
    have hb' := (a284_inv t' a' true z' e1').1 rfl
    have hl := a284_len a
    have hl' := a284_len a'
    have hj : (j : ℝ) = (a.count false : ℝ) + 1 := by rw [← e2]; push_cast; ring
    have hu : (u : ℝ) = (a.length : ℝ) + 1 := by rw [← e3]; push_cast; ring
    have hj' : (j : ℝ) = (a'.count true : ℝ) + 1 := by rw [← e2']; push_cast; ring
    have hv : (v : ℝ) = (a'.length : ℝ) + 1 := by rw [← e3']; push_cast; ring
    have k1 : (j : ℝ) * r - u = (mo284d a + 1) * ((5 + Real.sqrt 13) / 2) - 1 := by
      simp only [mo284d, r]; rw [hj, hu]
      linear_combination (-(a.length : ℝ) / 12) * hq
    have k2 : (j : ℝ) * s - v = (Real.sqrt 13 - 3) / 2 - (Real.sqrt 13 - 1) / 2 * mo284d a' := by
      simp only [mo284d, s]; rw [hj', hv]
      have hl'' : (a'.length : ℝ) = (a'.count true : ℝ) + (a'.count false : ℝ) := by
        rw [hl']; push_cast; ring
      rw [hl'']
      linear_combination (((a'.count true : ℝ) + (a'.count false : ℝ)) / 12) * hq
    rw [k1, k2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hhi.le),
        mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hlo.le),
        mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hlo.le),
        mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hhi.le),
        mul_nonneg (sub_nonneg.mpr hb'.1) (sub_nonneg.mpr hhi.le),
        mul_nonneg (sub_nonneg.mpr hb'.2) (sub_nonneg.mpr hlo.le),
        mul_nonneg (sub_nonneg.mpr hb'.1) (sub_nonneg.mpr hlo.le),
        mul_nonneg (sub_nonneg.mpr hb'.2) (sub_nonneg.mpr hhi.le)]
