import OMAReductions.R_oeis_a282986_R1_H1_R1
import Mathlib

-- Step oeis-a282986.R1.H1.R1.H2: the finite leaf of the reduction, settled by running Rule 541.
-- A bit-sliced simulator of the quadrant 0 ≤ x, y ≤ 108 (each row is a natural number, one bit per cell)
-- is proved equal to `cell` for t ≤ 108, using the lemmas `succ_nat`, `cell_background` and `cell_neg_fst`
-- of the reduction file. The four tables of the step are then checked by the kernel on the simulated
-- states, all 109 of them computed once.

namespace OMAa282986H2

open OMA.S_oeis_a282986 OMA.R_oeis_a282986_R1_H1_R1

/-- The simulated quadrant is `0 ≤ x, y ≤ W`. -/
def W : ℕ := 108

def MASK : ℕ := 2 ^ (W + 1) - 1

/-- Rule 541 applied bitwise: bit `i` of the result is the new state of a cell whose state is bit `i` of
`c` and whose four neighbours are bit `i` of `a`, `b`, `d`, `e` (an adder for the neighbour count, then
the rule: an OFF cell turns ON iff at most two neighbours are ON, an ON cell stays ON iff exactly one or
all four are ON). -/
def rule (c a b d e : ℕ) : ℕ :=
  let p1 := a ^^^ b
  let c1 := a &&& b
  let p2 := d ^^^ e
  let c2 := d &&& e
  let s0 := p1 ^^^ p2
  let k := p1 &&& p2
  let s1 := c1 ^^^ c2 ^^^ k
  let s2 := (c1 &&& c2) ||| (c1 &&& k) ||| (c2 &&& k)
  ((c ^^^ MASK) &&& (s2 ^^^ MASK) &&& ((s1 &&& s0) ^^^ MASK)) |||
    (c &&& ((s0 &&& (s1 ^^^ MASK) &&& (s2 ^^^ MASK)) ||| (s2 &&& (s1 ^^^ MASK) &&& (s0 ^^^ MASK))))

/-- The next state of row `c`, with row `d` above and row `e` below; `bg` is the background state, read
for the neighbour of column `W` outside the quadrant; column 0 reflects onto column 1. -/
def newRow (bg : Bool) (c d e : ℕ) : ℕ :=
  rule c ((c >>> 1) ||| (if bg then 2 ^ W else 0)) (((c <<< 1) ||| ((c >>> 1) &&& 1)) &&& MASK) d e
    &&& MASK

def bgRow (bg : Bool) : ℕ := if bg then MASK else 0

/-- New rows for `cur :: rest`, where `prev` is the row below `cur`; the row above the last is background. -/
def walk (bg : Bool) : ℕ → ℕ → List ℕ → List ℕ
  | prev, cur, [] => [newRow bg cur (bgRow bg) prev]
  | prev, cur, nxt :: rest => newRow bg cur nxt prev :: walk bg cur nxt rest

/-- One step of the automaton on the rows `0..W`; row 0 reflects onto row 1. -/
def step (bg : Bool) : List ℕ → List ℕ
  | r0 :: r1 :: rest => newRow bg r0 r1 r1 :: walk bg r0 r1 rest
  | rows => rows

def init : List ℕ := (List.range (W + 1)).map fun y => if y = 0 then 1 else 0

/-- `trace t` lists the states at times `t, t - 1, ..., 0`. -/
def trace : ℕ → List (List ℕ)
  | 0 => [init]
  | t + 1 =>
    match trace t with
    | [] => []
    | s :: rest => step (decide (t ≠ 0)) s :: s :: rest

/-- The simulated rows at time `t`. -/
def states (t : ℕ) : List ℕ := (trace t).headD []

theorem trace_cons (t : ℕ) : ∃ s rest, trace t = s :: rest := by
  induction t with
  | zero => exact ⟨init, [], rfl⟩
  | succ t ih =>
    obtain ⟨s, rest, h⟩ := ih
    exact ⟨_, _, by rw [trace, h]⟩

theorem trace_succ (t : ℕ) : trace (t + 1) = step (decide (t ≠ 0)) (states t) :: trace t := by
  obtain ⟨s, rest, h⟩ := trace_cons t
  rw [trace, h, states, h]
  rfl

theorem states_zero : states 0 = init := rfl

theorem states_succ (t : ℕ) : states (t + 1) = step (decide (t ≠ 0)) (states t) := by
  rw [states, trace_succ]
  rfl

theorem trace_getD : ∀ n t : ℕ, t ≤ n → (trace n).getD (n - t) [] = states t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : t = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    intro t ht
    rw [trace_succ]
    by_cases h : t = n + 1
    · subst h
      rw [Nat.sub_self, List.getD_cons_zero, states_succ]
    · rw [show n + 1 - t = (n - t) + 1 by omega, List.getD_cons_succ, ih t (by omega)]

theorem mask_bit {i : ℕ} (hi : i ≤ W) : MASK.testBit i = true := by
  simp only [MASK, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem one_bit (x : ℕ) : Nat.testBit 1 x = decide (x = 0) := by
  cases x with
  | zero => rfl
  | succ k =>
    rw [Nat.testBit_lt_two_pow (by
      calc 1 < 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2)]
    simp

theorem rule_bit (c a b d e i : ℕ) (hi : i ≤ W) :
    (rule c a b d e).testBit i = Nat.testBit 541 ((c.testBit i).toNat + 2 * ((a.testBit i).toNat +
      (b.testBit i).toNat + (d.testBit i).toNat + (e.testBit i).toNat)) := by
  simp only [rule, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, mask_bit hi]
  cases c.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases d.testBit i <;>
    cases e.testBit i <;> decide

theorem getD_map_range (f : ℕ → ℕ) {n y : ℕ} (hy : y < n) :
    ((List.range n).map f).getD y 0 = f y := by
  simp [hy]

theorem walk_length (bg : Bool) : ∀ (rest : List ℕ) (prev cur : ℕ),
    (walk bg prev cur rest).length = rest.length + 1 := by
  intro rest
  induction rest with
  | nil => intro prev cur; rfl
  | cons nxt rest ih =>
    intro prev cur
    simp [walk, ih]

theorem walk_getD (bg : Bool) : ∀ (rest : List ℕ) (prev cur k : ℕ), k ≤ rest.length →
    (walk bg prev cur rest).getD k 0 = newRow bg ((cur :: rest).getD k 0)
      (if k = rest.length then bgRow bg else (cur :: rest).getD (k + 1) 0)
      ((prev :: cur :: rest).getD k 0) := by
  intro rest
  induction rest with
  | nil =>
    intro prev cur k hk
    have : k = 0 := by simpa using hk
    subst this
    rfl
  | cons nxt rest ih =>
    intro prev cur k hk
    cases k with
    | zero =>
      simp [walk]
    | succ k =>
      simp only [walk, List.getD_cons_succ, List.length_cons]
      rw [ih cur nxt k (by simpa using hk)]
      simp

theorem init_length : init.length = W + 1 := by simp [init]

theorem states_length (t : ℕ) : (states t).length = W + 1 := by
  induction t with
  | zero => rw [states_zero, init_length]
  | succ t ih =>
    rw [states_succ]
    match h : states t, ih with
    | r0 :: r1 :: rest, ih =>
      simp only [step, List.length_cons, walk_length]
      simp only [List.length_cons] at ih
      omega
    | [], ih => simp at ih
    | [r0], ih => simp [W] at ih

theorem step_getD (bg : Bool) (rows : List ℕ) (hlen : rows.length = W + 1) (y : ℕ) (hy : y ≤ W) :
    (step bg rows).getD y 0 = newRow bg (rows.getD y 0)
      (if y = W then bgRow bg else rows.getD (y + 1) 0)
      (if y = 0 then rows.getD 1 0 else rows.getD (y - 1) 0) := by
  match rows, hlen with
  | r0 :: r1 :: rest, hlen =>
    simp only [List.length_cons] at hlen
    cases y with
    | zero =>
      simp [step, W]
    | succ k =>
      simp only [step, List.getD_cons_succ]
      rw [walk_getD bg rest r0 r1 k (by omega)]
      have e1 : (k = rest.length) ↔ (k + 1 = W) := by omega
      by_cases hk : k + 1 = W
      · rw [if_pos (e1.2 hk), if_pos hk]
        simp
      · rw [if_neg (fun h => hk (e1.1 h)), if_neg hk]
        simp
  | [], hlen => simp at hlen
  | [r0], hlen => simp [W] at hlen

theorem states_high (t y i : ℕ) (hi : W < i) : ((states t).getD y 0).testBit i = false := by
  by_cases hy : y < W + 1
  · cases t with
    | zero =>
      rw [states_zero, init, getD_map_range _ hy]
      split_ifs
      · rw [one_bit]
        simp only [decide_eq_false_iff_not]
        omega
      · simp
    | succ t =>
      rw [states_succ, step_getD _ _ (states_length t) y (by omega), newRow, Nat.testBit_and]
      simp only [MASK, Nat.testBit_two_pow_sub_one, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      omega
  · rw [List.getD_eq_default _ _ (by rw [states_length]; omega)]
    simp

/-- Outside the quadrant, at column or row `W + 1`, the automaton is in the background state. -/
theorem bg_cell (t y : ℕ) (ht : t ≤ 107) :
    cell 541 t ((W + 1 : ℕ) : ℤ) (y : ℤ) = decide (t ≠ 0) ∧
      cell 541 t (y : ℤ) ((W + 1 : ℕ) : ℤ) = decide (t ≠ 0) := by
  cases t with
  | zero =>
    constructor <;> rw [cell_zero] <;> simp [W]
  | succ t =>
    have hw : ((W + 1 : ℕ) : ℤ) = 109 := by simp [W]
    have hy := abs_nonneg (y : ℤ)
    have h109 : |(109 : ℤ)| = 109 := abs_of_nonneg (by norm_num)
    constructor
    · rw [cell_background t ((W + 1 : ℕ) : ℤ) (y : ℤ) (by rw [hw, h109]; omega)]
      simp
    · rw [cell_background t (y : ℤ) ((W + 1 : ℕ) : ℤ) (by rw [hw, h109]; omega)]
      simp

theorem newRow_bit (bg : Bool) (c d e x : ℕ) (hx : x ≤ W) :
    (newRow bg c d e).testBit x = Nat.testBit 541 ((c.testBit x).toNat + 2 * (
      (c.testBit (1 + x) || (bg && decide (W = x))).toNat +
      ((decide (x ≥ 1) && c.testBit (x - 1)) || (c.testBit (1 + x) && decide (x = 0))).toNat +
      (d.testBit x).toNat + (e.testBit x).toNat)) := by
  have hA : ((c >>> 1) ||| (if bg then 2 ^ W else 0)).testBit x =
      (c.testBit (1 + x) || (bg && decide (W = x))) := by
    rw [Nat.testBit_or, Nat.testBit_shiftRight]
    cases bg <;> simp [Nat.testBit_two_pow]
  have hB : (((c <<< 1) ||| ((c >>> 1) &&& 1)) &&& MASK).testBit x =
      ((decide (x ≥ 1) && c.testBit (x - 1)) || (c.testBit (1 + x) && decide (x = 0))) := by
    rw [Nat.testBit_and, mask_bit hx, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_shiftRight, one_bit]
  rw [newRow, Nat.testBit_and, mask_bit hx, Bool.and_true, rule_bit _ _ _ _ _ _ hx, hA, hB]

theorem states_correct : ∀ t, t ≤ 108 → ∀ x y : ℕ, x ≤ W → y ≤ W →
    cell 541 t (x : ℤ) (y : ℤ) = ((states t).getD y 0).testBit x := by
  intro t
  induction t with
  | zero =>
    intro _ x y hx hy
    rw [cell_zero, states_zero, init, getD_map_range _ (by omega : y < W + 1)]
    by_cases hy0 : y = 0
    · subst hy0
      rw [if_pos rfl, one_bit]
      by_cases hx0 : x = 0
      · subst hx0
        rfl
      · have hx0' : (x : ℤ) ≠ 0 := by exact_mod_cast hx0
        simp [hx0, hx0']
    · rw [if_neg hy0, Nat.zero_testBit]
      have hy0' : (y : ℤ) ≠ 0 := by exact_mod_cast hy0
      simp [hy0, hy0']
  | succ t ih =>
    intro ht x y hx hy
    have ih' := ih (by omega)
    rw [succ_nat, states_succ, step_getD _ _ (states_length t) y hy, newRow_bit _ _ _ _ _ hx]
    have hc : cell 541 t (x : ℤ) (y : ℤ) = ((states t).getD y 0).testBit x := ih' x y hx hy
    have hA : cell 541 t ((x + 1 : ℕ) : ℤ) (y : ℤ) =
        (((states t).getD y 0).testBit (1 + x) || (decide (t ≠ 0) && decide (W = x))) := by
      by_cases hxW : x = W
      · subst hxW
        rw [states_high t y (1 + W) (by omega), (bg_cell t y (by omega)).1]
        simp
      · rw [show 1 + x = x + 1 by omega, ih' (x + 1) y (by omega) hy]
        have : decide (W = x) = false := by simp; omega
        rw [this]
        simp
    have hB : cell 541 t ((if x = 0 then 1 else x - 1 : ℕ) : ℤ) (y : ℤ) =
        ((decide (x ≥ 1) && ((states t).getD y 0).testBit (x - 1)) ||
          (((states t).getD y 0).testBit (1 + x) && decide (x = 0))) := by
      by_cases hx0 : x = 0
      · subst hx0
        rw [if_pos rfl, ih' 1 y (by simp [W]) hy]
        simp
      · rw [if_neg hx0, ih' (x - 1) y (by omega) hy]
        have h1 : decide (x ≥ 1) = true := by simp; omega
        have h2 : decide (x = 0) = false := by simp [hx0]
        rw [h1, h2]
        simp
    have hD : cell 541 t (x : ℤ) ((y + 1 : ℕ) : ℤ) =
        (if y = W then bgRow (decide (t ≠ 0)) else (states t).getD (y + 1) 0).testBit x := by
      by_cases hyW : y = W
      · subst hyW
        rw [if_pos rfl, (bg_cell t x (by omega)).2, bgRow]
        cases decide (t ≠ 0)
        · simp
        · simp [mask_bit hx]
      · rw [if_neg hyW, ih' x (y + 1) hx (by omega)]
    have hE : cell 541 t (x : ℤ) ((if y = 0 then 1 else y - 1 : ℕ) : ℤ) =
        (if y = 0 then (states t).getD 1 0 else (states t).getD (y - 1) 0).testBit x := by
      by_cases hy0 : y = 0
      · subst hy0
        rw [if_pos rfl, if_pos rfl, ih' x 1 hx (by simp [W])]
      · rw [if_neg hy0, if_neg hy0, ih' x (y - 1) hx (by omega)]
    rw [hc, hA, hB, hD, hE]

/-- All four tables, on the list `L` of states at times `108, 107, ..., 0`. -/
def allChk (L : List (List ℕ)) : Bool :=
  ((List.range 74).all fun i =>
    (List.range 14).all (fun j =>
      ((L.getD (74 - i) []).getD 0 0).testBit j == ((L.getD (78 - i) []).getD 0 0).testBit j) &&
    (List.range (i + 21)).all (fun k =>
      ((L.getD (74 - i) []).getD 0 0).testBit (k + 14) ==
        ((L.getD (78 - i) []).getD 0 0).testBit (k + 10))) &&
  ((List.range 6).all fun y => (List.range 12).all fun x =>
    ((L.getD 4 []).getD y 0).testBit x ==
      Nat.testBit 38670320681349892004762190609873926347521366966156266901396490554489933392218142495763787350370236596091086311282380 (x + 16 * y)) &&
  ((List.range 6).all fun y => (List.range 72).all fun k =>
    ((L.getD 4 []).getD y 0).testBit (k + 12) ==
      Nat.testBit 74295188225020415089080004725 ((k + 12) % 4 + 4 * y)) &&
  ((List.range 14).all fun y => (List.range 27).all fun u =>
    !(decide (y ≤ 5 → u ≤ 20) && decide (6 ≤ y → u + y ≤ 26)) ||
      (((L.getD 4 []).getD y 0).testBit (104 - u) ==
        Nat.testBit 178396057115178988571422695724553743351033940539859320677422809407704288917455604985798131175593892268774949768517278614741524962296289169095180166615231271685914862345324778813140367985885688945799567000244046507964279515926257943611623433026761887529047423901318588611211137224710295035789382378867164180548233370047734424720469013133082594494476051403448216613073284710053478192524841714074790222281308459734892337693093356871783731461538900677073245048336718296218632262117380059203863694990240107672345358806128768205132454729727874153 (u + 32 * y)))

theorem allChk_true : allChk (trace 108) = true := by decide +kernel

end OMAa282986H2

open OMAa282986H2 in
theorem OMA.solution : OMA.R_oeis_a282986_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a282986_R1_H1_R1.H2
  have h := allChk_true
  unfold allChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have at4 : (trace 108).getD 4 [] = states 104 := trace_getD 108 104 (by norm_num)
  have row0 : ∀ s j : ℕ, s ≤ 108 → j ≤ W →
      OMA.S_oeis_a282986.cell 541 s (-(j : ℤ)) 0 = ((states s).getD 0 0).testBit j := by
    intro s j hs hj
    rw [OMA.R_oeis_a282986_R1_H1_R1.cell_neg_fst, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      states_correct s hs j 0 hj (by simp [W])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht1 ht2
    rw [List.all_eq_true] at h1
    have hi := h1 (t - 30) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hi
    obtain ⟨hA, hB⟩ := hi
    have e1 : (trace 108).getD (74 - (t - 30)) [] = states (t + 4) := by
      rw [show 74 - (t - 30) = 108 - (t + 4) by omega]
      exact trace_getD 108 (t + 4) (by omega)
    have e2 : (trace 108).getD (78 - (t - 30)) [] = states t := by
      rw [show 78 - (t - 30) = 108 - t by omega]
      exact trace_getD 108 t (by omega)
    constructor
    · intro j hj
      rw [row0 _ _ (by omega) (by simp only [W]; omega), row0 _ _ (by omega) (by simp only [W]; omega)]
      have := hA j (List.mem_range.2 hj)
      rw [e1, e2] at this
      exact beq_iff_eq.mp this
    · intro j hj1 hj2
      rw [row0 _ _ (by omega) (by simp only [W]; omega), row0 _ _ (by omega) (by simp only [W]; omega)]
      have := hB (j - 14) (List.mem_range.2 (by omega))
      rw [e1, e2, show j - 14 + 14 = j by omega, show j - 14 + 10 = j - 4 by omega] at this
      exact beq_iff_eq.mp this
  · intro x y hy hx
    rw [states_correct 104 (by norm_num) x y (by simp only [W]; omega) (by simp only [W]; omega)]
    rw [List.all_eq_true] at h2
    have h' := h2 y (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h'
    have := h' x (List.mem_range.2 (by omega))
    rw [at4] at this
    exact beq_iff_eq.mp this
  · intro x y hy hx1 hx2
    rw [states_correct 104 (by norm_num) x y (by simp only [W]; omega) (by simp only [W]; omega)]
    rw [List.all_eq_true] at h3
    have h' := h3 y (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h'
    have := h' (x - 12) (List.mem_range.2 (by omega))
    rw [at4, show x - 12 + 12 = x by omega] at this
    exact beq_iff_eq.mp this
  · intro u y hy hu1 hu2
    have hu : u ≤ 26 := by omega
    rw [states_correct 104 (by norm_num) (104 - u) y (by simp only [W]; omega)
      (by simp only [W]; omega)]
    rw [List.all_eq_true] at h4
    have h' := h4 y (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h'
    have := h' u (List.mem_range.2 (by omega))
    have hc : (decide (y ≤ 5 → u ≤ 20) && decide (6 ≤ y → u + y ≤ 26)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hu1, hu2⟩
    rw [hc, Bool.not_true, Bool.false_or, at4] at this
    exact beq_iff_eq.mp this
