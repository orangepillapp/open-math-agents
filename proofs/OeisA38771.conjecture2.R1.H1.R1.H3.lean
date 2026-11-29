import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

/- The Pocklington verifier is adapted from the Apache-2.0 sibling H1 proof by LostBee, PR 44922. -/
namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771

namespace A38771H3Cert

def n106_30 : ℕ := 0x11712019f328accb20b70b6dc8165568b5
def n106_29 : ℕ := 0x17c33c698a9062c56f2eb88cad4227ee8b7f107
def n106_28 : ℕ := 0x579bf0fa093a25f772d299122976e5b009b01ee882f
def n106_27 : ℕ := 0x175b52fea8f5c09f385ca54ee003ed45a1cafc063a8d97
def n106_26 : ℕ := 0x591ab87bb21bb049c073b763f059161a110b6876a255227eed6c6913
def n106_25 : ℕ := 0x69cfbb12e380e157948969c6ad6a177881c1c962a7683feb5206623c7
def n106_24 : ℕ := 0x11483dbe05c87cce1df2b196c332e44be54a6d036e8e22be3e25a3b40625
def n106_23 : ℕ := 0x33d8b93a1159766a59d814c44998ad0df7a8d87c5277c33c38bd2fed17d5
def n106_22 : ℕ := 0xe3a38d42f42ccbeaf278bb2dd32257b39e58a01501ad900f254bea6a9d25e9
def n106_21 : ℕ := 0x1dc42d8f6594d8cede0253954a29ff4cea5960e958fd4928bf906918a71d67380d7
def n106_20 : ℕ := 0x25443217daf97b03ea3948d95fb712987cf9447c31c401f89fc26691a8768e989b3961fa914af
def n106_19 : ℕ := 0xaf1103e16975b36139e5252f58003220208d8985d78dd162d97951e55a8ae359af08f38a413eb24e3b02733
def n106_18 : ℕ := 0x15b034a211e7a3dc0083224e507fee35b8e868d483c7450f3af152bd94f3d0dab7255a606d2f40257b524f838bf
def n106_17 : ℕ := 0x1f2d4ba8f9bcfb8c40bc815093b7e66d39ce16b17d6e73ee1c37dcf0fd8a17b6d183d13bdfd0cd0f4622b64cbe5b
def n106_16 : ℕ := 0x1c1231cff5b4b9b2abff8ffec50422762a541581c38d8c6b2b2c60898016524082b446cd297c36aa3fd09e2c5e7152591bed5d
def n106_15 : ℕ := 0x6b055de8d8c103f92fbe54fb4f1fc362816091feb98ba75894987ff6a87bb07b02d53692b116b537d1de49c12d04152aaf60291
def n106_14 : ℕ := 0x138e944e21e183d8044e56d4b4b4519f435ba10b06fd0095297524b1e4724bd8e836627a2238fd68fec09710bcfd6a03c719a64ff95f6e852d
def n106_13 : ℕ := 0x1fc7b0fef70e763f06ff4d19a5a504a2cd74e5b1eb5b20f2635e5ba1152bbb90824b22e1aa9e19539c7e8e5752ea77da1659c20ad2bd5fb7c35
def n106_12 : ℕ := 0x29b022dd7474a87c8d5dc55334998724cf22e78e738b7a27f4f936923da24e8abe83e8a20cab6c52429b1e98815adc095c6689c3b76c5f4b78db4b
def n106_11 : ℕ := 0x89edc35ab44df97417b93fde4b07f622c9547c20504a792a33848b8dd9eaa8ed2701ccde61baaad229eb851f8fb6570e45ff149c3355ebec115107f3
def n106_10 : ℕ := 0x50092a9fcc55ce880bcd628eaf201fa1da4b048f7493c07d59cfb9ee300f88327e2366864143c0b25447601ecea9b737bc9a7da20d9212291b47577d9891325
def n106_9 : ℕ := 0xbdf98d024d6083bef95115c36eb718d619f698997cc6d7e97750f2623096c4022a7f146f0b8d54ab51ff2cfc8bd157ef93877655fac60016d34409365dd204a776107c4d
def n106_8 : ℕ := 0x1cca0ecdeed0d5c71351392fcf49b03c060c3e2d1688341d49cc5cd3404400f12207a53818feefdbfc2232a9d1b02ee15f2af38dbe10c1c0c05978af3999dec1c0b61c26be64b
def n106_7 : ℕ := 0x5b07dfcd19cfef285a953a27e49e1ba3af3cc1e2bf9ad0772c1506604d1dbb3cb0459cc72a6d8ff27934a5bcbd6ee25044677fcccf3e82c2b5f0ed53891d49489d334be76381ca7dbdb
def n106_6 : ℕ := 0x16c96ae3b2dccd93ba8eac323c8baf35232dd6a55cd849e19425e0e32a218c2cc7312c68aa83da730ca7ae017995de8e176a9d7cca9cc341c26a487d2e3c71dc8de3304ea8012334187815355a8d
def n106_5 : ℕ := 0x8071558179329ac7b492349f2b475c98854b60e61a572872861182a0767b192066ca2d51f9253868ad74fd85e204c1c461f88ee3f51ad5ce07f97b7a504467f804eedc250d928661f8a92f1b27acc1
def n106_4 : ℕ := 0x3730b2bda213be81cf96d29c6498a9c9894663a2df517361359b8620f2e8e4cbec2adf79390dfe3d294dc9ce652819807eb3a705fe95ed49c88ac9a65861e7e5b3b3df75878b3cf034e3d3d9c0727b0cd
def n106_3 : ℕ := 0xcef69e471fca0a66ca7595ca793c7cb3c2c7f5a2c57170ac890736fb8ee959fcb5a0c60695f4796557d596bae78039626c6143ae8cd7f4ef6b175725d9e2fb3818cde9d4ae98b60a82a2e6b72317e31355
def n106_2 : ℕ := 0x2e525a74d3316c4bf99849428d1a75b90bbc590e2a48dfc3ddbb49625580624ffb76b7d24157f39b9a9e32a0a1d8f4d027ff357a95777c5f4ff2860c4cd00f61792f2717dee7a2eb1323a1b25ab9af2a3d8e2b
def n106_1 : ℕ := 0x1ab9f02ee1cb745ce5665e976ac769688075fe5a307f5797e76ade5f6bb6e1112f3207d7545401673c6b2dbeff56b51638f8d3fa88c9813ebb6b6e028ac3e2ddcbb0222cc0b1279a8b4304ec8512bcc48ba10091087555c65
def n106_0 : ℕ := 0xa236df27ce837183a415632e5822e9b0af0115c04dd7bf9c10d54addbdabcc86e541c82f995a1d1d5e4d0b38554cf4771e3c966c66556a7c117c7819b6105b98e7e51e6bd61e07f33d8e4310ca385d12de289c722f7886179a7080bbd
def n107_26 : ℕ := 0x15a6237160ce01d72c596bb633d57f951
def n107_25 : ℕ := 0x423e7fe3c721836cf159d74c2ded07fb88cc4bad
def n107_24 : ℕ := 0x23fcae2739b9b08e6f3c3487ae86fbe7db3a25e6a428b3a1
def n107_23 : ℕ := 0x60271857fd3dbb04ecfab9940fce0b236550742efa51eef9698557863caaed4d
def n107_22 : ℕ := 0x1e7ddb09e3ff523c93bef4e974df900f80b94da1ce6f4ab58b99d8d037e2c738abe0be5
def n107_21 : ℕ := 0xbeee128eeea7bff15124b791d6d3e311130899489e43f98a4532eeea9e226667429f027ab
def n107_20 : ℕ := 0x1140011a29f064cd1425b38ae8d14c8da1cc4af618ac53a5e16a179a4dd8d9677324c41354e379d
def n107_19 : ℕ := 0x6d9d9fece39db1bf9e26c24e52d7a87a628b7a06bfb120083a1e3f0f95c7ffda96448669271a99754a21353
def n107_18 : ℕ := 0xe2f0080484f3033845032f2a56e6eacd7754562eb288ae9c880facf63af5f6310a3d7a72816094841a764cbd154a4234c9
def n107_17 : ℕ := 0x38bc0201213cc0ce1140cbca95b9bab35dd5158baca22ba725a2ca688df921c8c96599521bd1187454714ea5e76b4f364af
def n107_16 : ℕ := 0x1c2db0e6dba812aad925b4b7c0595d30b22ca3517d6013ba667cbd903af1778ea5b5e3b78ef23a770dc186126b0d424185b7e07
def n107_15 : ℕ := 0x1a6044b6175b32792b81eb487f6ba5dab4c7085f26fb0e775a2e7f8aadd76ff5ea5760cb943a904de99897b3b23ff9acb70031547d
def n107_14 : ℕ := 0x14a4871088531fb64eabce8631f89d2a44aebb9a5b91789e2abe3f7144f11df9686640bfaf22c3e41e5f18eb5035cfd2519bf062233b379
def n107_13 : ℕ := 0x537867c4f1bd5e33048ce6d0d0fff24272492bc6605371624f85d838d99f973bc2782557a3202c3177738f74e5c24759eea07cf2c638e6c5975
def n107_12 : ℕ := 0x1f3d2cddfdf4be1419f0f7962067f9db8c2390690326da8c2a00f876eebca019425ede81441e260d5ce0ac4ae52c2f1b5109ae3fe9f733b51ebf021
def n107_11 : ℕ := 0x842bb474bd1a1eb6cc41a5870ddbeb03054bf85e4d75c36a47375b3e32d5e6e7528527167b783c787fd0e2058cd35cba27f988bf2de7e379dd4e78ddb1
def n107_10 : ℕ := 0x2486d44aeaf203b552e79cfebc446940497670c116644a76d065e3c6c3913861a065c327c13bc1198d00d929ee412f5dff7919766e31725ab574bad0b8a5754dbd63e18db3d805d5ab
def n107_9 : ℕ := 0x2985435129111a371d3d47759001c3a41381a22b7c7400a50ee3d1eaf04e1316f953acd62fe3ae36b9d61d199657350be8e15d8201eb9f67dea80cc823bbafd7a8c492b11d51a4dac9bb
def n107_8 : ℕ := 0xceef2bcccaed7817fea37cb4a2c1041ec2dacf94467b20669e1890a36fdc69f209011ebb55fa9c93de325f7e5e896ee238d4c63e9439203b0518c9cb24436c07efde82c749bd25b2287e6e129d
def n107_7 : ℕ := 0x175e8ab24e32086a0c85bf648aa90c53ab74f3224c07703e513687f44a879f244339ee657622e248377ae8ba309841dbae2b10aaaa41f4293a91b14124308b87713c06a3de274c97bb5d6707bcc7a3172ef
def n107_6 : ℕ := 0x7c2640d33f69ccb3628688c620a2117c7edd4ba633e7844b0f71b241cbf07d70a523c27b0399521fa5d05cfc156b3ac9d3f3e689217e592612dd882b301cc2218cd9208d6304506171ea5a9920914098f57d
def n107_5 : ℕ := 0xf84c81a67ed39966c50d118c414422f8fdba974c67cf08961ee3648397e0fae14a4784f60732a43f4ca0bb986d39cb2144bc88ce0e2a47b8187633197e1b866650425c6a756dd132882e493136a300827ed5
def n107_4 : ℕ := 0x558cdb25219f4f90efc95d51691e3605362acda0521dcdfb3a2f349a1380a2ec86a7d58485119fa573ba733fce74d6be3fc9f4ec89d73daf4fdeb859144bb99aad03f46ab5b5443f694f15e9d51040b7480367419
def n107_3 : ℕ := 0x2381b5f429345ec5e78552fb09e0c9eba9bb43d7ca14debd84e61794f298239eaae3285e403a90826b48226f210917b37b5632ef9b87aedeee9fb305f3e00c163cecd84177ab45dc93efa3f91f4ca9d3c92eafd20909
def n107_2 : ℕ := 0x283b1448c3f65cddaac8e965375e34254c985aa27b35bb2913ab13cbd930e1fb74be8c82e5a22bd9e134abb2edff6623447fad1efcab339f3d38539cc26e8fd4d5b1d0c0e51346b4e06fada1d84dbeeb2c40d7570ed1b016664f
def n107_1 : ℕ := 0x16a234567bbcd0c10eac9404134743ebddbc7cea161b93a3911e64d534a8cefbe7ef1164a6952585fe01c20a8c42b19dbee6ec26712a32d57e6b6278e83bb86ae259e6a634e3ee5646f19c58555d946f7f2debaddb00ea88412629f61
def n107_0 : ℕ := 0x21ed5c6579e337c7bf4bc3303ad8d56934e4bb9b50ab0eb6d0f5b803d1fb21217c39ec89a82ef59ae18fa919991eb1e46e7928ae250e8c7cc8c96a27bda193851cd50087e731580cce350df83530b94eff67c3593dcaf90870aa5823de029f
def n108_23 : ℕ := 0x74857f53babeba5e6a53705a64a51b5efbbd991
def n108_22 : ℕ := 0xeffe907cce7ec31fa41b3ab2c4af3bb77e6f855e0487
def n108_21 : ℕ := 0x633ad80baa7d077b60214626d97b023f8dab23aad7b46d91
def n108_20 : ℕ := 0x31903368a856fa20fe716d7dfc955e032eb7cafb626847f010759351
def n108_19 : ℕ := 0x90f80eddf5a1a6cbd13a3489a871c484e08c67a3490cf4a53c52530b8c79
def n108_18 : ℕ := 0x19235e35bdaa3366459cda222cebc28e98d90d20214c99543d37eb85a4edd86b561
def n108_17 : ℕ := 0x2b3383209541e6b32b740df3a978ee6c357a1c2b4cb90258ae98a1860eac79043a620e5
def n108_16 : ℕ := 0xb79aed4a7a58147978ad3b4b9041f54be345e47a72b56e3964378bca9e30aca071a3334d
def n108_15 : ℕ := 0x226d0c7df6f083d6c6a07b1e2b0c5dfe3a9d40c1e37cc2ec98367e01cd4f5636d3b33928d
def n108_14 : ℕ := 0x696df641c44093c1c04b790c63d5dfda9381a6e890cbc8315f862a8eaf9baf96bba0e4d98f
def n108_13 : ℕ := 0x1d7748614659c99fb876a3f0384ac93ee065ee4c2941aeda9d93c485f882b2503bd61b1b7137c59
def n108_12 : ℕ := 0x55c45cb0c4133d236dca07ae55eddfbc53a9cb5c38d5d1ea47127bb0c07f8a5f5b57ce517af00d6b5a8c0f
def n108_11 : ℕ := 0x6133af17c4f2ae84cdc2521730b2c30e2111fce2ff608c9710e6b5fccdd2c1f70978d7e2dd3c4e3abd720072e06f0659709f21993bd
def n108_10 : ℕ := 0x2d3a093ee23e1e9d80b0a32c14439ceba9f91b972a6ccf4a25f828be6669b92b81ad85e58a7e456e4b6bd6b3469f1e763a8a93edfba1943
def n108_9 : ℕ := 0x1630e5e156ca32cd8fd0ab4ff4c15cd2b19a36459fd4fb8585b94f1dce59edd94ad3d001244e8d984ff56a770f28f75ab0991084a610f92b2d5
def n108_8 : ℕ := 0x29841b12434ee86b733e737fe5f680986d2471e8e1b5854f1cdd5f73d33b829247e0c82625f63a2543eec82d8161c0095c1b3869b1659a1169ed311
def n108_7 : ℕ := 0x2ded5b4ff80da647d1debd9b237d21002797fb130a4fcb330a835397c8d3968d3cbbaf0e9de89f3d5414f0f107eec1a8ea235192c5ef0550ed547b26c037205e96bf1e9c569
def n108_6 : ℕ := 0x66b6330f655f98a388b5431dc85cedded8d49f507a3a9eeb6f537c5bddec3ae15abe462ca5c57f0878f59ecacc23e57a19df0cc5492f88ab6e2a13ac82e2f8f00996b2bf842f57b9ec94127
def n108_5 : ℕ := 0x65865a3178e405474d6ee865ac5224766a87ced2ef7809612f79b7b30b6849fd6bf6852badd15972932b88c2bdf07642d67412dcd65084b17b0eade6882b4d5463dfb7a73f313da2acb6c39da72d
def n108_4 : ℕ := 0x495e439887d26cb4494457d1ff33d7bd82eff311d98a078bbf697a85a39cb275c36405786adf65af2bbe363bc43c412aea2888ea3059d819bc9ddb9479363164e58fcd86616b612a697cd599c10b86543
def n108_3 : ℕ := 0xdf1991260aa2276945610746c53efaa16ebdfdc5e487dc84c96045ca3ed36867067932cb2ed2a03f440a422291d0702d08548221e968cb4e6ee018bd0943687b4e0f6a9b7b6ae52085c8089da047e839d0849ac091adb
def n108_2 : ℕ := 0x193635a51a879f1027751d00815e43f6aa31bc6392f9526d8979bf2300e587f6547d463b72049157e64260c543ed7cc3007db41e8be0e041af7ff7e7d1a5efbd0afc03710cdd3cf708d99d149e1ebd580987981acac3f6b184c1
def n108_1 : ℕ := 0x158b1256d46b632b0db752882e8b4c9305edffba15d68b2f1938c813290421edbcb20bc34bad6731dc0138308fcc3dc44a7a033ad663850ec89b79c129d7701632e5d5078862c8c66798e4d8358cbed570ad2f37c59482be8942cff
def n108_0 : ℕ := 0x13bdee738257ba63c45ff4316cd6d4a9bbf9addb3877329ae2a2231e827222254ac509bdc866f174e27f5def4c84b70a267363e231fd8821a8ce93fd5d554abf418bb03e70b617d01b8b07d30702e8a478d86dbe93b35919239598dd5cea92a1737
def n109_29 : ℕ := 0x5ba886d8c3afd71e13862a972bfc0e642d2a5
def n109_28 : ℕ := 0x57902f527471abf1ab86d5a3aa33bb495c2ec1bd21
def n109_27 : ℕ := 0x179b929225fee9907ef3b13afebcd541c574041c54930f
def n109_26 : ℕ := 0x38a6e0969f15dbd533e6230998ce791d9b03f10caec78a5d2d
def n109_25 : ℕ := 0xd6aa7040e8728e283a8a14496e3b539b5eb881174eacf280e3c3931
def n109_24 : ℕ := 0xc19eef7ae970c824bca9e82389d4f3e0cda63e6a293e9ba80130df68d379
def n109_23 : ℕ := 0x788ef4449fe56c6ca8d54a75cdc89f8cb53a0359fbf23525191cfe7685962ceeb
def n109_22 : ℕ := 0x44e61ff4047fc5f0a4321a9465169f1edcfa242ab7761a68064b1a16bb63f987cd2305ee191d183782d109
def n109_21 : ℕ := 0x561fa7f1059fb76ccd3ea1397e5c46e69438ad35655301e0e36c3aa3b547a2141b7d92b4716088f32d311dd
def n109_20 : ℕ := 0x747ca70565cc4b76a006c2cea461cd41a4e03c7e2580eb2954d8b6bf8429db16e21c6a83a2a8161498b9f370966d
def n109_19 : ℕ := 0x5a10e38183aac7848044353c0ebb974ffc60412ea8fc59e6b52e2b565b9f3bc64da59107ea4e4796397587c9626ca18e0b
def n109_18 : ℕ := 0x1a4df43f29deaba117fd65b27fb5363285d74b58f9f5a2a4528183d2c617f2ff40634e26c6305af46d7c5d629f6e70f2a3993673
def n109_17 : ℕ := 0x36942a2fc19b3859ed05f6ad708714329522522809622dbdc612e63b3364193812be584f6fe7e8b204af43941b2cc9e63e9d6a8a62fbc966eba1
def n109_16 : ℕ := 0x384c34c3e2a42bd0420cf6c246e255456cf4b6de6c2dd54e901fde9b70b21f3b690f3dbe91a18017fb6e955c6833c502419ea2dcdecc76454ca01e99
def n109_15 : ℕ := 0x3bd0f81020ce6e8d462dc62e6b507a99c3c4024c52f0b2a37921dc8527bd1f2c6c7b686023d7b8fd7566eed372a1fbc34bd4f6764a3fe10c5fa31a2c3
def n109_14 : ℕ := 0xef43e0408339ba3518b718b9ad41ea670f1009314bc2ca8de48772149ef439079295b778f35578685a337d35f3eb2943ad79ca0a96dae375d2be227e7
def n109_13 : ℕ := 0x1a95f8c0eb14c012ba59083d51a25cfda78a76257c3d0ae5b82e94cb0e917ef7a69b6852bb829b9688760719cb34b6de16042d57dd2bc250174d25a355ba17
def n109_12 : ℕ := 0x254b6a278ee900f91a7a65664b47bd8d5587377fd163515570ff00ab7bbd5b31168dd1667f3d21eebb09f9de4cc3749e1f1dc2439560c9bc2c1fc7e2916bf30cde50b
def n109_11 : ℕ := 0x4991c46808e9a2eb653b7206ca8084ebcdb7bc7b240ceb718be70852471888e3d57e458d76f8d3087a9f8e7116465475f7871f1478f7190fc190e1eac09c69fc49d4561
def n109_10 : ℕ := 0x27ab13026f15bf409bef0aec17c446e39fa596c696dcc01b72d4f9e3729e036ff6515f8517a93d06c2068fce8c2f8eef8de0fa68e8bc62ccb8ba8dc87eaa41eaf1b40c84fc37
def n109_9 : ℕ := 0x134660fdfd223b04b8acc6288119ddfa7b1b05abc97eae23ee5b72966799bdb75379a0d7f6e851f88a5911613a495fdf5f1d733abc44bfd950fba56557dca9fad94a8e57ee4b6c866f
def n109_8 : ℕ := 0x1b645698fcc059fa297ba8ce7a59490e1d3bf6a4f96ded04801531597c102b0cdfe2d776df41cfd4f0cc90290047d4ddf67375f06f6996ba018d2d48be0e62de8246df576745d6102638a4d
def n109_7 : ℕ := 0x1e53fa75fde065632729d63b1fa42eeff2b7c7fd817b10973e828ee21539abf52eba915aa0f127015716d0e4486562e56988c680f8776056782ca2db1960749dac46fef5a8ac9da6a2089a733b11bb
def n109_6 : ℕ := 0xf0f796f96a82df2efd53dd9f4417dbdb03480b2386bc4e42e06f0ec7f94a77ef1125e311c6cbeabc32856b61e828b01e93e5d191ff7ffaf12c7b7369c88aa8fd4821976f535c7fa014e783da0c42e45c75
def n109_5 : ℕ := 0x11562019a3bcb8649673c7a2d45b236e4ac56fe527528e3569bb9d753d1c6e8ef020d4cd28686dbc583d5c1c430d7de7427479b9d6711196a21eb3be54b0945a062abfb443d35f14c484a1c16c870cc7e99877
def n109_4 : ℕ := 0x3273d9aa955730224901835e0d94dc8b6149b6100f82dd9420c055a54ca31a072f2e48e867401c69551e4f586f1929b24646e5545cfe223bd6bd067ce88ba6e170a59798d57f059d65c2b06669ffc158fee0ec55da8a4b3
def n109_3 : ℕ := 0xabaedcf64ac37a590af1d82872b348238284b63ad2e84f44691abcf0c7b31b37e67abe346628d72e26976dfc65fce544e29e96ff590ab4aee0ee1a41f8b1a31b7b0b50edfd138f6f7344b969babe50f6b45add4f68621befdff
def n109_2 : ℕ := 0x184046416afdb208f2ab8adfa918e7e44bf32a90451a0312c58f0a5577de2d74f131f253b4647f8fb77ef724419bc170ead65d672e1525e04db3808e009eae0992f74cccda2c00e2f3f609197d297f7681a58d5af3bbf0caf617fb14792445bd
def n109_1 : ℕ := 0x780dafcbb8f70769ebd2d5ec57cb1b775b3c37a553155556dda0acd83af61067fa4591effff5c2bc2612b8d5ac0a5f0e5300d0132e2eabca06fc6cd1ce547b1e7c32dc559b39592d5f28cd304e3febdfd1b9fd2ac400e7065d298e3b2e2ac90163b
def n109_0 : ℕ := 0x157bf305a509b503a483aae85b7608da4c03b6b545ee41559b8950ee720d28cf9b79932dc2fe2ae94b9039b3bcd99b22c0371c56649dc97789796b6b3c9466bd2e15a4282a921d556a87da08f20c57cf799a0247a8fe7cb857f54385ddb29016e4df7d
def n110_26 : ℕ := 0x3d0a402faf1c9d625da1f96dfccf9d22e05
def n110_25 : ℕ := 0xe323ee2323902b02ac0950ec46319386925b3b51a143b9
def n110_24 : ℕ := 0x26883581f9dee1f38b217d419e65dcb8090dafa1e807b2e2508bfee3
def n110_23 : ℕ := 0x1aad5b739dbba4553a3a4e9537272c455b098cc62f828e3752a66e1658e9
def n110_22 : ℕ := 0x37eb265a3d91fc48ca935dcbab81cc75305928beec5fd641c2cae89832befed3797
def n110_21 : ℕ := 0xdfac9968f647f1232a4d772eae0731d4bf3597f56adb5cafbcab1416583aecc5c0d
def n110_20 : ℕ := 0x3f4bc42652e3fc1bcc0f3d824f971914e0b709557380dc431fd80d2b8833c528f34503d4d
def n110_19 : ℕ := 0x336d8f5f23593cd695cc61f9e0aac460f694b754a3e22b0b98551555758f21cc651649617d
def n110_18 : ℕ := 0xb377902f9bbb059537e65a6a40315134182b8c69709871457aebf47c63edab2711e1502cac1f54f5
def n110_17 : ℕ := 0x59bbc817cddd82ca9bf32d352018a89a0c15c634ec18f754d87ecef56719974560af802a296273cd5
def n110_16 : ℕ := 0x80ec367b82bad2f31b0923c4c0554b7ea47249df1d930aeab596a7e4dbf6145c24bc1b5ec5eda487a6574b
def n110_15 : ℕ := 0x60bb5e446d6b8abcc34b5da3b2f06b4940e5129c1381736e74d35f6dc8b95eb3e7a331baff47fa930cf16b2a1760bc7
def n110_14 : ℕ := 0x60a27f1d39458d3e1171ef02daee015773b88bdc25ea331025b214434da272e3f2e279fa812c0376db5d227210f17f08b26c0d1
def n110_13 : ℕ := 0x36a76bb3d05329c22a104d826ff3da946d43cd6a922bebf8ea3ae2455ed55ff093282949e52f4e5d2164f95e59087f05f0f880120be41
def n110_12 : ℕ := 0xe32c61090a86b0763631c00090614f76caf3dfa3bc9f2ee7e3ee2dd3a1aa72be4a7f1a44fc3a0e857ec2b1057f8ab0edee7c1f616b3c1d285b9
def n110_11 : ℕ := 0x49cd300ffea48d6b4f092ec321da60a1215f8de8a036744804ee125cbb9001ec4deff7b10d852016f44ac105297f981b8c597dc0972c8579c6ace1f3914e033
def n110_10 : ℕ := 0x39dd503d3f6a6d2ada98e7e4b2c56bf758c8f3965f73b287db9cc5ff5bb78e1c44bd3911abdcb315747b0d339ef1aac1e9aa893178792dc74bf92c00462ac832f11be67
def n110_9 : ℕ := 0x12f15e28ca5332f4c7d45e4d8395b61bf804d7778da09446ad7519ba970b23f0d501b25dd8b39b83f2ce9e00744172ddb185564c4d229747b44b64f68aa830645aab59ca28b92fc7d8280ddb9
def n110_8 : ℕ := 0x95c450727fa1cadf4be70994d857a7cd20e6478937bd944ecb65d36b3a30142814156a35f94c04048d14210d518da2313577c5281c1ab5f3d245c60abbe66a57a7b102f400c36d04bf1cd2169807
def n110_7 : ℕ := 0x1acc03ed9375b945dfd516b96d05b7302e8251d9d34409330932bbda6941c1cdf83ca73bf44856511048710c9d66ec33beaa3b023ce52ba8ef6940a5ac0c39a4608ec1cbd5faa26071a8c132e11e65a65cd7
def n110_6 : ℕ := 0xbb941b7f083810e91ed39f11fb28025145903cf4c6dc4065406322f8e0cc4ca1c9a892a3adfa5c37707ace13cdb711c1955dc2d635b72c07d4605b751c2dbb996289fd7f17dcc676398ded9623e5c88f4949
def n110_5 : ℕ := 0x3d89e3d0a7d5413ccc1eedb5f75ebd891fc2dbdcf6fbeefae56659374c552ae41638aad02cac2320287dad351c5a6128bfa782aec148b4c2cc1d9d8a81b235020f42b6cabcfefbaf699053e8fd5316bfc8fd761f26f
def n110_4 : ℕ := 0x805888e12f70439f8face66f21a7a49d0a0bd512fb4d11ae158a489539a96587dbf592077c3a8f045277bdc0e29ef21d06c454338d422c065e3bda4bd0c0e5d0e516bb38cfa6ffb83b5a03da81dd73ae7a4607fdadfc3d35258103
def n110_3 : ℕ := 0x7b1feedfb6583c7f53fea7d7605328c4bea135da03a00113f69df67d579ee76c831ce6a4ba46d52eef74eac2c7e6db471128b021b220f4ac2e98fea4f8f06d178e710058feff08da18d40568751542c0778acabe3a144e6f8775548ef7
def n110_2 : ℕ := 0x74df4fbe5a15c16cdcbab951706eefb2c0f3061df170e105f317f0f8fa2bd5ac00746eee5cd13c5b8d4bfad6e3c0236d156cab9de9b4e7f0354f1d527bfee2834171f68e182137180ea248987df072fee3f2fc3ccc9c0e0827abd0527e6b
def n110_1 : ℕ := 0xd0bfdd2ebe675bbbb1408380b61225a2072212acfb7eddebe0728328b4d6cb6577cff7233f48b90e861ff5c8524aef47d680946be7e48d98086ef78b1514522ccd03cf99eb41ce88b2b382e614c5ee88fa81999f4ae56fdf04c582802161fee9
def n110_0 : ℕ := 0xab719367a3e06316e6533c0075886768525bbbd6918cf1c2f9160c382e85688c15a68cb8b2b979fc2da7bf9bc5960b04c24572872c62a18d13658313df1e4c9b3514d2dba9d163f27df4a27b64f6222e30cbdac93aceb733186da38c7d0da622ec9
def n111_36 : ℕ := 0xab4f00618cfb7cbabb22efc33ab82cf2683f
def n111_35 : ℕ := 0x71e02044c85c5d5f724f695322f434110f96d3a791686940b
def n111_34 : ℕ := 0xbee9f01950a859ca74748264127862f8812e13e0a2acafcffe85
def n111_33 : ℕ := 0x5043dbbb975eb5dd058fb823f504ddd1e6e13835f3796d745569c8a429bf1
def n111_32 : ℕ := 0x2c85539e323af181e338b29439c4be059172cecc592adf2bcde4b04e64c729755
def n111_31 : ℕ := 0x5d7274ab9ae4522ba5c2606c3864e0ecc64072f86c8a06051c31f42118dacead51b73
def n111_30 : ℕ := 0x1328d2d82592038dd2d8826749c399f93a9eae24d0edf4978bc43c98829459c435ebf35778ed916e9
def n111_29 : ℕ := 0x6dcd5556fa506c9e28f90e56309d1bca7212a3c2bc9583553e0056e1cd65f87a0fc7386d7673207dff05
def n111_28 : ℕ := 0x5fba73d6c45afdb22358a22fc481f8aa8f53a02556c5a8105947c88bdc641d992eb5d61226337d626524b8b
def n111_27 : ℕ := 0x3757caf829849aaafc6f3dc39d9b23c29adc5895962a51751c382624c62557b07c0719f126e02de905580b54d
def n111_26 : ℕ := 0xec4db9c1ceb613aee7ccb28687a8749662dda9b4e4a73c7ca37360e66bcce23d024ebd3b4b4defafd4026869be5df
def n111_25 : ℕ := 0x2620bf55aeac0736a3b244c5be90b8059e18d0c47107224e1133ba141cbfa502b272640636ea2a0a8f0cf175085d9ddaa0c05
def n111_24 : ℕ := 0x73028ca3e95c347a5e3436e4ccc78589249edcbcc1e76c6c122c97773b79de7306c7d9bf84c218819dff87920b6f4e13f3ce86ecd87b
def n111_23 : ℕ := 0x8742dc9006477702202dc53b3bdaec66e7c7af145d3d604c2996b8acea5882bdb16152a5ae428d863770f3d79a9ebdb3b142f8789c73991c9d
def n111_22 : ℕ := 0x7eceaec705e2ff91fe2ae8e7881d3da0794b342317698a4766fd4d221d2dd9151a786ea7d3261397acdeb5c12a80b5118bc71f458ac378e7043
def n111_21 : ℕ := 0xe75308d50fbd183752a846de5d4d576bbd44301c03b5874040e013b53bb4435a9846e20d753fae6333ad220729295d59923bdc8644e62b8f96f21
def n111_20 : ℕ := 0x5b11f1a596f944ec9e06a1b0c01701c83502fdacc7ad25050b49607fa6f5ec8248e21632950d754b36b21dced81d3a05282d0096eb7d0a9b2432395c7cc9665f2382b
def n111_19 : ℕ := 0x83e43cb690658091addc1aaaba3151d4b2c614e1fa2e015d0e188480df0ca845af0ebce2b567496b3d3cd4aeaeb441ccebf4bc02f81446a5c022e682ede2e603cd713451
def n111_18 : ℕ := 0x107c8796d20cb01235bb835557462a3a9658c29c3f45c02ba1c310901be19508b5e1f1c8c71589cbd2e06fa20b87f7d2a3d2de6b183453ce060ccd79e6733be5cb907be59
def n111_17 : ℕ := 0x1a886a36ba0c6b5d4e79c75d5874ebf649f6d93375d441463855eea7ecdf0bda04b7a08f82b7bca954deddea9d6f9b244d720290b5b906a8d93d8f85fe51ef18e4fe6825ed1
def n111_16 : ℕ := 0x6cbace53fdeebb3a9000cec0ff421b6df944fe5a47c95e7359c4d81c6f223b6775521e6dda23be06afee51053b037c5f5408f4e85e5a59e959ae72f3e5394d90d54f30e41ab1cabe479
def n111_15 : ℕ := 0x8ae29d8d495bf127cdf10818860d7109796720e551b237a557aa700c51f4b9e126dbe4de518f172a748445a212f5dba63240161214beb6f4bda799e13fe378e3abb3de5c9c438c62f4003
def n111_14 : ℕ := 0x2c0bbe573eb3d88acf9fe0c147036349313064beb9d8b505bfbd5d68e83dccb31782dca5417cee19c82c632e140a1b52d995712a0350f645bada16ab04c2aea6b019702fef341c332d3d65ab
def n111_13 : ℕ := 0xd2ffa9bc3c7b1fbf29a9e6866f593647634a7d7d9b9b5b33863bc50f5f57b075c581e11dcc763d11a5e0596ed97f26cd145e673d4ed61700df7eadda047a1e28b917d8ee018ab30ae34b53385f6bd25
def n111_12 : ℕ := 0x452eb3b728149eb8bdb92505b422503c081e3c855f35403734d338ecba52d06b9d7245bfb53a04a6086eb35be47b76b4a2781bfc38216292d3ff6df00b08a43ed68d02cab129ef236a7802f387737ed3a3
def n111_11 : ℕ := 0x1a36b218662fd023ffe3270729410066bf1374ee89132d54eb040891b29960f8c6a84c6da3aafbc2e8b38951b3538c8f4d5d429f94b453131901167bb77e6d513c0531d5e1cc4f714836c31cd7cbccf22caf
def n111_10 : ℕ := 0x25a5b76c8c9a00f4039a91e807de6b7c8fc1087a27fafba5a9f9edf28738c945a9066aaba2032acc9f44551fd84b48c9d06c2c4d7366fa6f15bf9701f74e765fcd04488c66d0396787010d12dce3e68a23c745ab
def n111_9 : ℕ := 0x1e09d045b23a8e71701ed76675f4bfcb08e0299f255dbb731b9cdf7873dd5318963273bd8d454d8337e24005d6743f998042d596a9718676a11dd828f2429fd03304b633dc5d904d6a5b56074052265348fbd117298361
def n111_8 : ℕ := 0x17f3933192bcf0d43386978092cdc76dc473bd3005ab5d17286475afeb62d9e1fac2fa898444e26e40ef474cad6898c05042cabb03e7ece29db7b1d66569661636f650b173fe0a65102ba9ebb76b102253154476674bef0e9b
def n111_7 : ℕ := 0x1c11707e17f56a38ac61b98aac0925b4a237a1b446a4d1172355b9ea27d7d754d1dc7d992700b9593418678ddbc191af8f97dd144cb903e1d7bacf94a31c99570cfde123f77b83f36f04a5b2798c214e8ee825c6eb635c77862f
def n111_6 : ℕ := 0x150d145e91f80faa81494b280106dc4779a9b94734fb9cd15a804b6f9de1e17f9d655e32dd408b02e7124daa64f4f29b2c61d9ab385d5037d01ac34f26b58fe0a8c7f84baa59b6ed46c36e440ae15a957bc996d1fb3e5204a3833
def n111_5 : ℕ := 0x103310acc653e40e357d66d5c8ca4783009f9b93cbc59fad1aa4ba0ce47ed287341f017d2442aaf93bd115c41fae7fd0db2980334d117e9603b751d710447a1b27c0ebc83ac947b4c2df376610d58393054f1e8c4c1f86b25825bbb
def n111_4 : ℕ := 0x466382625a3a201be55784c6c7573dbe2ec383e6af1811120e96e611690f37114def015e1b80561ab7733e0d90911c41b0abbe9d8eef4ba8c6e3899f7257348afa1d04cc71c90461fc1f2d76aac87400118c7e6ebf6115a83276794bd4f
def n111_3 : ℕ := 0x159e4feb74f61a1c915001278cf92b56891ccc62b986c43e2bbb186918e44c49b08f87cb87324a71f497c4eeea869156ae9e7ce8a39779d2b52f8a57290beb09f4eb29df0abe4c467cb336d58adb7635b8028eebeaf68a1bae30b3e11047c3
def n111_2 : ℕ := 0x2c2a6d4607f2c7585cde725bcd010b89ca1dd58db10652eb03573adeb5da67da8bb53a6ccd33be16ceb20f541920eaeceaac3179e787662abf10a45ebd04bfbcdf2bab08732cdeb498ff3c1ab7fd463cb9ddb89cee30a00687a49bd0bd3a16b5
def n111_1 : ℕ := 0x157517519873d29b353387338b6de85af021055cfc2fbc68236220cf0c3e257980a4dacbf4e469d3dce8e85c39cadafebd0467dd8f1837726a6be6d992217e7a3c1fcb0cdf8cffe2d7371e7d21bbcbb25e68ace0d0f54fd5355c4d7770cc7d5d47b1d
def n111_0 : ℕ := 0x1f580f3fc5a09d047f07a2c49381a4a965cfd3caa03cd2e4ccb2f4700334b037b16a9bf0dd0c978db21c87731f5e883c3b0b89087f02e4a0bb4a437a9340de2f6e89c1afce9fe385fff3183c3ae676b4d555443d6ec69adfe98e2a92029cffe13a8209e1845
def n112_27 : ℕ := 0x87584c08358700c5a0ded0c588dfd1af479
def n112_26 : ℕ := 0x88ce67b66e9ec2603c835ef96d27fd7a273c2d07e693e0c1b2b
def n112_25 : ℕ := 0x325fa447201085df32b5b565e6fbaf80e998978a72d2d65b84c3bac12c2fe5b83
def n112_24 : ℕ := 0x1529ea8b307e34a8a1e7f07130a2849b2292fd0741bda9eabb585e3949fbb98d5ea52fcb3db63
def n112_23 : ℕ := 0xe8f4b8528ccbc4648fa5395392c00fd466f68e2b09951f7d5eecaa900aa31bb84c7eee648cc6c84eb37
def n112_22 : ℕ := 0x8159699c6e0760632a3668ada47abe8a1acfa47e6b8e439645f56ddae46f693d6675974f3b00ba7eddbe21b
def n112_21 : ℕ := 0x1b3c9379278a5b41937c87c9cfb43548e92a20da5b6e6bd39dd66b6342efa8fd07aadb884ebbb49e473064aa75cb
def n112_20 : ℕ := 0x29b426e8fdcacad982d1b918c1c02446b5f9d42ec1272d182d4a15dfdaef0debe32864335e8dd91afb3672909c66c1779
def n112_19 : ℕ := 0x7852516fe16ffacb9e7726c4bff513babc4fbad70f0a7862ee3b903f8de891df7620a2d4c25e2da23cf8d92df45fa8cb924acab2d6a7
def n112_18 : ℕ := 0x9a478cebb4cfd55395f04775c721fe8c2ff53b5241092cdcd9f7dfbb2984c613c16a0359f246a1559c49db362b71258a92f5d32aae41e65
def n112_17 : ℕ := 0xf10fcc304a84bd529a476fa807251dbb0aef2cb0859e561914934d94bad2742b4b46b18a6050e23dcee4b158baf577fe4f85277d57a401929
def n112_16 : ℕ := 0xc85f3ac85f7dcaac2d506fd0e10cfd360f42a40504133ed62b8c0e65f03acebb2c38bcf48e93b9600d489327afc3587545103c4dc917a233e30bdad375
def n112_15 : ℕ := 0x4f75c4b67f1f493ff2a9cc918e4927c780c1fa3d85b7564c8c4da6e33489c02024a1ce3832e71de28e5b9cff580492649cf3849e1f6f81ccd5529fbbd63a2dd
def n112_14 : ℕ := 0x94fc399f6f0f8537ce35ab36cf57a1bbc65a9cbb7f5a66c1a77a2c6295b5b36e82915c9137f36f6e08b26fe49dcc09caec9b6608b7a30064719c4133e250ed844c1350628fed
def n112_13 : ℕ := 0x562d7504aca9a63aab93232d1026dc593157e1b0a4463677fbf3b7347640bdede81e3cde414efaf3527f1e0b8f5ccb4ec3196b37af4d1b3902f44d7597a30b34c3b2311c12d087c1
def n112_12 : ℕ := 0x147c7b3e6808ee0bf85998bba25401ef8cb9ae7eef24302aa8b7272a2ed8bada784700ab9c988ccb0f2cd17b01d7a07998428753cccad09ba12de4eefbe99ecea3c3ff0e3d390a5a014e9
def n112_11 : ℕ := 0x2dc794201ad744837bbfa78ffbe51e3b6146c6f1e341ac2ab3f9186301a38cbd481b1a7d7df5b77c44742f4603bf02f812360ae24c6b1fa40b92c7f898791c5acb680887fdc1229535e343601
def n112_10 : ℕ := 0x110684be69ab8dbde8d8d1dfe9febd268cbb36b3615220f789c786d3a0270ae392e710b5c58410b75a64bedaa7655e9487ba3afc8075850f1f12864e0234f26f67b90e725bc462becd3cf177947c469
def n112_9 : ℕ := 0xa1277d78016410b5b8045e00be767412e6530972c78e4d8051ac17d91f89ce77bcbf19112e4761e220f4e9fab7898ca0b8c87fc19ba62191c2f1239d18351cf8d7ed220626cdcdfc7569789327be02a38e9
def n112_8 : ℕ := 0x6263e82e607963e3b2154a945c48b9e5f9f6fa68bfadf57933dd1d9f63ad56ba42907c01e94d3cd6db3bded3de5771d1a63258883403944bfbba905ba06e7869298a4354a2c21e64ab27d04b6a648b9f7001f87
def n112_7 : ℕ := 0x25aa3ee1c0ee783d2a2c268ccb53d72a09b08bdc196097f865daa55704285b334d7b4f78bb4f914a3fecd0abc7c27190f435b0363e5c965694bc300a4b58f95aa2eb5b7c12e1a58eae8d0409f3af7c0f0af0a468b
def n112_6 : ℕ := 0x862e80043f518c59e63d4955945aae85c284f2401a681d64eadaed05fecfc4e6c4074b1e1b4b759883bb916f4c116b10ef49d95635c4cad119c5ca5c3c9f6643c5735418f9bb01ff1020b186ec1e9959363b294043
def n112_5 : ℕ := 0x831e1ca2551563a1ac11c08dc277077eed3fe9f74d6c5ba907cccd05e4a7e0f98049294b360d16fe95808d6b5adcb17674ada71f7ca95dca361949bac742edd97a34b925cf8ef769a2f0d5017ae0a92986c4d66de2c591519
def n112_4 : ℕ := 0x3078c17d6c91e0c3bdc3a6ed1325c6d2211094c47dae7302b7ccd0f14e67b21206ffd45d7cfea85e979acd4431d543c2a799f07ec6d64089d7ba5f5796dd6df54a859a7f30e896249d48cb61f525b798c43b1a598e8f2c8e990f43f
def n112_3 : ℕ := 0x3c2e492100262cfa9e909475ab8c20b59f1fd56865d7b15891a1a9b17cfb9430cc532c931362af9c3343a916894bfbfc9108a4dbb5db85726175ff76395c8a25f2034d510953dfa8b82469b68293c0078383d6e98bbcf03b9b806a52f4d7
def n112_2 : ℕ := 0x35e520b10253e13e9ee866297d7193edbd949be35663992d0efbc2a6c881674cb528091c734faf81c3fa781f247b28b7ee9107243412e59782483fd2f26732c26956caaec3b42b4679c19abcbea993a7daae8baf8a0c5d447fd72a59be3895a11187
def n112_1 : ℕ := 0x100c933249eb11a7ed62c1351ca78f7ea88766044c78906bed915b2cb99eddce75059427917c0389c6c7a0df79156f45f6a9eefe556ab62375a4c08a12eba96f1635a2ce302fefedffa3dee28b8ed88a643e79caba930c454389f6fb187d2e5e0fbb6234d
def n112_0 : ℕ := 0x3d0fd809553c5d2ce92dbb18130583f3e53326245af2b57aa1df08e42a3a6fe7813b39ae8b85d576324b86123eaf8d5c307a8b0c159419a5c1c0033a256b2f3f23c47f2884d663e4b75611500f87e2af24b9234a848077e977408d9501dbc4354390982b3b7
def n113_37 : ℕ := 0x45178691c630f84d985540d8064ed999dd2112c9
def n113_36 : ℕ := 0x66b6a0e598b7b777e1b6b88d54475a26d12ca540385c1
def n113_35 : ℕ := 0x1218b0b9bc79493d38bc8aeea73a8252d0db585ad5ce6bcc71eeff
def n113_34 : ℕ := 0xa2de3687a0439326fea0e263e0f8bbbe2d3142c2cccbff068c24cd
def n113_33 : ℕ := 0x24785a002e9ed733c86ea46b3c3c3e4c392930fe60ac0521e02c1f94f2ed
def n113_32 : ℕ := 0x2bc32a7f17f139db731243eb6d5789fed998eaf9c55a783407bcafe3ea60e3d
def n113_31 : ℕ := 0x64a2a9bcc610e961823bf587f9fb97e8287f14db839dcdd146260f35a43586b72e88d
def n113_30 : ℕ := 0x452fd4b1c82ba073098938cd7bdcf86f9bda827fd3fbda1f500b92c8345147b46d2751
def n113_29 : ℕ := 0x298b507f2069f2401361dd93a2b8174d445da311ca87cdb141edd5326e5074597c46045cd5
def n113_28 : ℕ := 0x2372d463cee25b300058222c1ec71c61b9e66c9fa2553554df89a5023c13c9ae183aa8c48fd0ad91aa5df
def n113_27 : ℕ := 0x5c32244608726b6af1806c8156943b03e42c28aadd83f0df5d207bc885944528f54220c09c83c4359c51e86e31c7
def n113_26 : ℕ := 0x458d286b9740c1b3f23c9755f79aba853d1bad77760e9bee7ed132baa0671c24e879053e1fdc8d84961dbbce7e70726eea7
def n113_25 : ℕ := 0xcc4ea6bc0c4e39009791fc8c875683e763814d8eeacaea0c9344bfaa4aa5c42ba6373386c304b8d193e25dda0e9e982e4dad
def n113_24 : ℕ := 0x20319ab34d0644f1bcbc364bccf7eacd0b36891ddae00644a04f07a03716f3bc81b38e7f4c96de3048ff58b226cd7122564c8a73f787f1
def n113_23 : ℕ := 0x2bd38719165b08db156e37ea30877f2421c3bda92475f8886c3b95e1cfb093539008b1f8d872cb248d7f98d59bc0b5280e7d9b91ddaef8659
def n113_22 : ℕ := 0x310c12a4f740648b5f1425ae2f1712111e0a7b26fc2d45e31f5384d583a76fd94b032718d9840a19984ed875ca3d869be2e306d7c61909ade9ec9ea7
def n113_21 : ℕ := 0x2a8b88ec38b94b37252969ef67b8f31bf91ef773811f056f535c626975836b0fb5812b6e018dc94a83477f750580b1b29e83a3e7a3f9d59617cff22211f
def n113_20 : ℕ := 0x17c85d6a57944a2da1e64be19064cc624c31893466ae605d852979d3d6f0324d2ac3d40fe1e726c9037af8ad5845bacb327b497c06f189b8143368604cc00b82b
def n113_19 : ℕ := 0xd43a99485a3a09a2961e2745d2f9f6f981df37b7dad65e8db12f445ec0e950eeac25690968b4b5538c668bece1d92a62e5b69915f67bb9e873a7f64bdab3ea70525c99
def n113_18 : ℕ := 0x14b9b8f810cfaaf0e0a8f1d5d19a691e5daecc70f45eef3bd64d9dad40d6c8e74ecfa01ce07da64c47b67f1301c55fa50cc3ecd2dd4a061234642e4fcd4f397d7bcfd3c9
def n113_17 : ℕ := 0x1fa7a982e1ad2e15e722095d9322d68d6115fa40853cff6464508bd39e080cd9495f1936a64af2158fdff00638300fc8b42a0672e1069d23eb0370684c751c1c441080fead
def n113_16 : ℕ := 0xda8a88483d0a4bf697a172fa7bf74bdefc1460944542ac9f001647ca9b6546d6a479b401ef4fb09f7bc53b7a74d102aed03d7a43662f9fd92adcf4eff484294ed8fb02edfdca0727
def n113_15 : ℕ := 0xa18ee93f671fdca80b981a3fac2490d697da10659c338a1c8ad0789287609e9e2d16f85273e038b1cf4eb94f687bd10111d34d46021bd93ac70e02c32bab415766c466a1d18e5339b4f
def n113_14 : ℕ := 0x9c5a0e3b1c0d15cba13873671ed8632bad75495e55eae0e91f5740afce83c1819422fad1cbb2765947e122cbbab71ad1b9e15c8d96bcd48af82f0ef6c2465b5436f3dbd26d8b5db1c621b9
def n113_13 : ℕ := 0x9c5a0e3b1c0d15cba13873671ed8632bad75495e55eae0e91f5740afce83c1819422fad1cbb65e17e12402133c823103a7f054d77038b84c26cd6d334ecd94b4acbfaaf838ddf01d64ef939
def n113_12 : ℕ := 0x21a3270b4e1549dba8e6e8e23e259d7cbf0c67623288caf1d8d590a833a4521d6ef007172aa3238025e97d3354b275f418718ae09f5a2ce2b56793c897d0efe9b69f1e3657e01771a48f76504214d
def n113_11 : ℕ := 0xbc538093beef57c618fba6f7d5f61c61c0e7dbdc0b92160d77a137587b3afb7e4a91490e9fc6a4fcbe8b80fa41f9c1999f6f20fcdd298cd330bfef95416f5231bfaa7792f3f58194a5c6073cdc6dd8af3b
def n113_10 : ℕ := 0x178a701277ddeaf8c31f74defabec38c381cfb7b817242c1aef426eb0f675f6fc9522921d3f8d49f96499a8fb4736e28561fbd7fede0be1480bf1d549d26debb869da9217c42d1da900c2ab3d973f3040f7
def n113_9 : ℕ := 0x2efd55b4dd43f8068d7bca491682c854e401d9fb876313409c3959af33bf578022db001a861db06a8ccfd7aa27810cde631fbae10e10f1abe0b4d1b0fb7ad7939b517330dc363b6aae7fe871b9e2c79383119
def n113_8 : ℕ := 0x2efd55b4dd43f8068d7bca491682c854e401d9fb876313409c3959af33bf578022db001a861db06a8cdb1ca0d3ed63df6b5222f961819c1ba3c6fc27b6084754c8ea438b1aeb04c8d44200a48b2db233e9014d
def n113_7 : ℕ := 0x649b1131de03f7d537875b96ff9c3e1e10b31ece915bd54642faa1ce2690d8bd2da05676c9c92ca8005764dbf6f476d8f10f1b362b5a3ef0c3766d93fe7b4e850c896485d02ca468c33561cc38742fcb5aa23751d3
def n113_6 : ℕ := 0x17b3c87d0f9e4f536ba513c403187f62754f33320a9ef2af1da7ac3ee176001011cfd65edc6a3555549496ceefb76497c16ec02097ec246d4ba05c9c0ff23d9eb9f33ff0b5ec3fc84bf5ac97f6898c9baec7a866cf6cb
def n113_5 : ℕ := 0x586bacea894391ec3290d0bc378c63344b9e73fbad9ef35343a07f8e9313323bf27254b3e04034f552864e955937b7b81223159cab8257692492e6a305304798f5acfe56fb7d875bcb4662bc66dda30c456a48ec51f210d
def n113_4 : ℕ := 0xd9c5315fa310eae43a89aa178ecf42544c3dc0a75b1bfa48920eca28a53ac738a49e959d03ce226e33bfc88ae0fe03eb4356874777ba1a2326f38a9334b0267ca988e8f62259a3848747f31c3045e3aa89ee13ee14c0edf97d
def n113_3 : ℕ := 0x48f0e66a6b43cf946e2580ee1ba38ccfdfeec2a802faf24d88b7ee66b16412f78599008f3bd6e2d4ab72fa4dad6870cea15877f8dd0c17701b0099683c3a8db17077e33b20e9bedf9e74fe1964f01db3aaf200259fae636dc109a49da5
def n113_2 : ℕ := 0x20a695a432f3e2b3592e19ae95af3dd02d254872651584e664eb155f47f7e3dd7c7575181db13899629effbb355778453680961e5d8cea379501aebe4b80348e20707efe5e821ce82cb5fb2f350c20a5eabdc802dd7023ee0789d1b0112907
def n113_1 : ℕ := 0xd0d06bacb533d6834baabf78c070aa950bc9927e02de7a64890bb4211b10fab8942a8215fe7cec6bca67cdabce21fb51086204c2755c027739eb2fe980543b539559ed285d597e2664d0ecf28770b3d7cf3a6f1707af33cbc0ed9f8351fea733c43a1
def n113_0 : ℕ := 0x1bfa48c9381835c7ffe99cdef102a86eefc00e2367a8e8748bd7a42ea6851ea3ae8411056be4a35a3232b7efbaa29010dba85294fac4cb44a11be297bdf0c420a683a3df5bfdf64772c82b26d270ccaef319e1ec4e8643facf3079aca45e2f78599a5451d7
def n114_29 : ℕ := 0xb76cb4fbfa4a6ddd091fcf730f09b178459
def n114_28 : ℕ := 0x672d25cdbcc9ddcc56522059c9f248e43f1b
def n114_27 : ℕ := 0x1b47bfeed5da9fd4f713fe3cf47daf2a79cbf11
def n114_26 : ℕ := 0x4e3b6c322ebd54feb0aa3c479ec3cf5458733f62b851336d1
def n114_25 : ℕ := 0x70614f2f9df5b850718fea93ff517384b0311866d787e0351b7f77f
def n114_24 : ℕ := 0x254f758e46065426a098ecdc4d474ceaabb46ad823ffafcb419d154b87a1
def n114_23 : ℕ := 0x1e380645c35fb39bc8711d1060731383fe302d87190b2642c57105c435db25140305
def n114_22 : ℕ := 0x95855594159630baa3d18ac0012a0d38e32617dd03f92b588fdc2a4bfc54cdd1e24c0bf7cd
def n114_21 : ℕ := 0x1033cd690215dc02026251e1bd57cc240ee8f0489ec752f1f00b1d13a33c6df64013c34745fb16e5
def n114_20 : ℕ := 0x12ea256001e7fa48157dfcd43e0cbe67a92ae53fdae3438e8392b4b26e12e44f5612539396ab9a0904b65
def n114_19 : ℕ := 0x482b819c245cc8a8de919430e655dbde2ca8838f3227973ca03f66f556a03f70e6c063ef069c61ec45fefaf627d
def n114_18 : ℕ := 0x4fe9f53f2636052df4d7c594aa628501bfe8d7bc69c19ca339062cff407b187f11e154b371bc002a8e3447f2942cf54e9d3fc85
def n114_17 : ℕ := 0x16f1a4bb9c6fd60dd754d23acc2aede126a631b2acfb28f877cc9bcde7f523b5109d877d4c6b199c7b97b3714ebfb77448a94a9ef62e7
def n114_16 : ℕ := 0x1209d84378d843e1af42416d367aa337b29f0ad409b3d120c24d96a13cfd70840d3f7dcbf53a6ef51660faea817d0f024dca30a887127159c3
def n114_15 : ℕ := 0x4827610de3610f86bd0905b4d9ea8cdeca7c2b5026cf448309365a84e38e7d04759e85c60ef574ccd71b3a17455ecf9bc821436ff811a77f4b
def n114_14 : ℕ := 0xb14799d8c0fb5b8af9a16bf22f6b19ba7f01a0a5faca6d848f790b9f317a72b13756e7f158d03f6f8ed612938deba75afcedbfd912aaf75ec5422e5137
def n114_13 : ℕ := 0x21adad208a3a7aa4f926fee8cf589b94822823d55e916725c4f0ec1747f015a2e96be46eb8bb803ff03b8d7f2250028a12e5034ec8e5feb572faa86ce082c5f680509
def n114_12 : ℕ := 0x6090eca94e519e70a3342cccaa867a4bbedd0e834b2d29458ceef50c7eac9c14b77aa776a392f5d5cb7aa7e61814d14f10b33fdf8a7b92fd0292cfc275f27cbf6e5270bd809
def n114_11 : ℕ := 0x139d701263e8942ee126991992a350d762c4e6f2ab452c6220a089c689bb0fb43544e9efd6974789018d4a6ad8a03cd89edd3629e33d55af00a5c9768294af1a0b54b73ec4d87
def n114_10 : ℕ := 0x3363c1f4b51225b3d4b6651f5cb8a2ba10088da4abbcd82e0c41c49a5731ab4daad14f3ef9417d603d44a5ef3db088edc8f0bef4f2b97baacc5a023a6a0420d42c6c3d6aa019e611d4d3
def n114_9 : ℕ := 0x1013972f239d3b576fed47467dabaab821000cffa1d1c5c8f7c99b17208303ccfe0e16c07d4d642daffdf563670df69bc46ed7ae1555232e258d085d420b3ae8349a90549d088add7faf7d23
def n114_8 : ℕ := 0x5138f9f1c88e7faee11b69f9c32b2da403b9a1ac042d32a236e22fedf7e1eb53cc0c6e32c10edb9832977b64d4c78032fe551a497c4071dcb3b3ac41468cb7e3388271690e4be79d61861636f03
def n114_7 : ℕ := 0x144e3e7c72239febb846da7e70cacb6900ee686b010b4ca88db88bfb7df87ad4f3031b8cb043b702616dd2f215c3a1f33055e9750dad8b0b15c7a7d7ca487b7580e98e48a3bdc3073048535d704d
def n114_6 : ℕ := 0x3facaa64d0f33724adc8533af881c5760499099844ab82be083e1ef984712b2da4ac7b7fa6324c293afdfb00c9e0d12fe38a0344a3197b3d2cbdb286cf7e450e7ac5e426dc266fe62aa7bbdfb5ee7d81f
def n114_5 : ℕ := 0xaae8271324317fbb1d0918ebef0ac6472d5620b79cb82a1665fd1738c450b5f714f013c46a0dfe69962dc2af19e6bb97bdac5c5076d0e99343e8144d2954fa00651cdff6b97e074f81fc056b9494bcddace26d
def n114_4 : ℕ := 0x31b3cf584f2847a278f8ffcc8c8d68597ebf67e80d47a96dedf92cefe073e04c08c38a4458f07f1890bfc6d964176a9a220a8dc6dfef8e3471eacfb7ff682aa45c6ecdeb21a1064cce30e04128c598d18282559ace498d1e3
def n114_3 : ℕ := 0xfcd4ed7ef8aaa6663be0a33a45fa541141012a502d8dc99f73ccc8d73b8573bac794b21a2d6d6286b6538d475b5750dd09d024d6acfe7b66b9dc148500aea5dd24fa741974b91b4393a2d979b52a91c8fc9bb2e20df51512baf3
def n114_2 : ℕ := 0xf8e5ae056362f71fc03d2eb564ec51bd80294b304b840aa1f87ab0aaf62b223d8a8aab1538b3f77961f83eddf8195bfb8db5f9a428197d996f5d002be279f26c42d5859850afc58b12e37d8ed4238b5b4ef14cfe56538f9c7946b110b06f9d2d1
def n114_1 : ℕ := 0x11240fbb027a1f53749ecabe5d696be58fe61646630027e85672a4c5d1d813ce3e75ed27ca64d30684ad20d24844d26e61110265ecad0edc1ac08098b2ff97ad1c0571c027d7213dc932ee102792cbef2787efc7cd647766d4bac512fb5f96cae422c9691c5123
def n114_0 : ℕ := 0x55b44ea70c629ca14719f5b7d30f1b7bcf7e6f5fef00c789b03d37dd19386307384da1c6f3f81f209761a41b69581c27e5550c0d951c11bb05c8c81e3cca00b1be31c2406b43a321daaad17a8308a143f1d0d4f1e47a5592ccc66b466cb65a66276af873a47c8b
def n115_22 : ℕ := 0x1269274710a1e7c50b474b6c2ae375be77e4143d
def n115_21 : ℕ := 0x1ac78a4e5578ebb11e32786c71636bba65adf1fa6c46b89
def n115_20 : ℕ := 0x1e7e35fc325330602de2781f86170f14d1d80a2ccdbd31a223
def n115_19 : ℕ := 0x527abef3e27ec5ade0bdbae977d8caabb3bc8ecc1c4e7102fa0d8d615991444b
def n115_18 : ℕ := 0x82b26f932cfaa6dd58c8d97d29e82bd7eff483ac59ad5df731823068dfb447ec8809e1
def n115_17 : ℕ := 0x1c771fd7f468594eae61c28a481c0e68884565130d7ff4debbcb7dba64a26e7cb6235f721a3
def n115_16 : ℕ := 0x1af6757463485aef694e36a8a9d6de2898144488bb0a6ca27c4a604c8e8845602ec2f836b7d4c81fce4153
def n115_15 : ℕ := 0x1204f3b9bb98d5a77a0973f304f64bfa91561afcbffbe7ac3218487ab5971aa76c335664962d28abf5e9a7e215cd8e15
def n115_14 : ℕ := 0xb55afd41527a60f4d5c006cb71d5423ab52f8f73c38fe11fda8bab2221cdbe0998f78fa485d3411ebecad75cf824ad9379e99
def n115_13 : ℕ := 0x2134c2fd2609e59b8124da953dd73f7b07506152edf533b81114ff721de6af5deb62540a4fdbb7b0f951d06fa1db9ae8ef6a2b50d49
def n115_12 : ℕ := 0x11102166aaf46ab55deb7511674cf4273c6723fd28d70382489a05cf2158d4f559ff3f977a79c05aa106bee9d1bf93ee65880184957404d4eef9
def n115_11 : ℕ := 0x32ed34b07c9c1dbbefa0901741601d745ab795d9c5b43be908d032f684755260f89cc2904921fcbe92ea0264a6564755f001d87ab8f67fb2a4815f9
def n115_10 : ℕ := 0x88a10d33a5b66a145b2224101ae200c289c1c04943626e9046525e813aad0164fc9f3c603e00b4ee88c5db9da1bd35828d3bd5b273d507e7e61843ef29d2656e98d
def n115_9 : ℕ := 0x10cc8fa4c4f5aef3d16dc56fdce05bd40a76e8ae154094d2906869c3404dbe90b1d26488c20c9884d4498b2de30a5009911c633ea19686757e2bf5f8dd40b83b801fff87fd6bf
def n115_8 : ℕ := 0x186ecd4da11251a1e6bd60b914b96b4c746f7f0432e2bd6722a58d2d28ffe698851177260d1c379165eb4184414ad35864daf3fee2d3d9897d6c33e66cc57ef20dc390d82df474e34bb
def n115_7 : ℕ := 0x95b1a245bdca5ead4418c1e4911e8bd9c460b39f08c1c8a60749597dbb28eda3f694bbc552480b639f1e69859c71bf543b7f4e0b9533f752e57d86bea595b5389ea327bb5cdffbaf220979fb49
def n115_6 : ℕ := 0x1d849e0a9693b6b9548c8dc3cd29b0fdb9fc3d8b5d1f0e4bd531d3b88df6eb1433f08622c1e09ad43a03939757cdbccb81b62d02c27626fe878e54c5b308cf81fa9836a8f6154c6b5a0385891b8ab05
def n115_5 : ℕ := 0x5eed088ff576fa087837121da68289cbfc024cc0509ca8fcd3c44911278849004fcd86f1ae76f2f29ce1b7bcaae4e58916caa982cebae8462f46ba1bd0411255b6c8d6a953e2fcfb47a69fa8daed6e820b15
def n115_4 : ℕ := 0x12b893279415b7dd12c0b3109ac0d1e101527763c18288026db4e71db133d73caa03ac66f74355984504c8bf014709efd940fd8a09970cd83a04cd1eb429951ca27ebe3b01b1285e694ccddcc6aa91582107728e5dac85
def n115_3 : ℕ := 0x3abf8be1427ae93fb79e691506b839c190084ed55488b8d07fb3314b3da6e3f01a8c9ada5c81e1408835f88e506557c0c6997600da17fb5a1a3d10e05551c376040aab0518a204cb2e395ef56f1f2f965a31a052766a0f44fcc6d
def n115_2 : ℕ := 0x312a2aaeb35bf2f9d948921d7dc66ed64a1b0f31862772844c305efbd1d28671ae2444d0d0f67cd23a723b6709ef09c38c713f203474be3bdff40140c7df7673d333f6b985953f94754bbfe44fd6d58cc97ed2912266fbe7e3e0c1e458f01d8d19
def n115_1 : ℕ := 0x58d7dd8f1f76892b036786a1b0d7432bd57bb3cd93176a8d17996cb3f721f9188f19e426838b5a80f8c38a5deb506759d0ddb81357f8f95fbc660b2173faf161ef6e18fdf1d9070056483db988c58ff57a5d4a42d9c3371265391a51adde92d183ba459
def n115_0 : ℕ := 0x1707c22e0850460e08374005c11dc4a3b0a5702f905293ba1e08de396c4f832e2b31deeb6d2d8b9a575af7ca22f5dbc2ac18ce7337c9971301dd7f9093e186edff55139be673a87df3e8bf75bbb603ac08bc9785f08e2f3fa53caef58b44a169d0b0bae407661b56d
def n116_29 : ℕ := 0xdc8f683178893032355282330d139806ec0b
def n116_28 : ℕ := 0x1217c38c0ee340f41e58eb3f5b36c6f71f42d3
def n116_27 : ℕ := 0x79fba9dd10adaea161d81eab1e96be6f966e140b6c33
def n116_26 : ℕ := 0x1070bdc753dd866f7a0ff204cd54247741fea6d77623055ba3
def n116_25 : ℕ := 0xe9f45ca3867168145e00e90a57c8a1f25e9d305268478449cbbd
def n116_24 : ℕ := 0x17c2d1689ba78492118c17ab0ce0a18ba1647154fab6a8395d63a9
def n116_23 : ℕ := 0x93b66ff5315c052858ab8906aedee0dd275cf1df8017b0ad24b1e74fbb
def n116_22 : ℕ := 0x306681e4b2f21f9e002f6d4a82ac50e3fc994c8ec9570eff1db118b9aedafedbe3
def n116_21 : ℕ := 0xf2bdc0e1ed0d1b470dd08a0370f9071f75d6768582cb60dad6cb37fd96e1b878c2fd218b4da6eded
def n116_20 : ℕ := 0xf2bdc0e1ed0d1b470dd08a0370f9071f75d6768583e2a1592a981e1ae98b251bbe4775c1c00a988c9
def n116_19 : ℕ := 0xd2c107ab27945522dcda8313a4e1f6532c8b47bf43e55e2a4acef02db57d1a1a8ea20c807458d4cc4ab6a3
def n116_18 : ℕ := 0x49258d0945cedd703b569bcdd1e28f59535a317a9964287d0630922762f5826501a3af602eb132268b003681af51
def n116_17 : ℕ := 0x7fce92fc586f623c9cb14441ef6dbe8b83354d26b6ad6ad15a1345a1721fa0e330c941e17917eb53f4864e95cebbf69cd9
def n116_16 : ℕ := 0x27f08deedba2ceb2f0f765549ad24b8b9900a81c191631616eb66ed9b68764b3427b816f0394bd3d174cb9739ad7fb8865d
def n116_15 : ℕ := 0x472e78f4f2f0e8e269f4ea5808ed4b238b6f6b9c13b5cd81e5883d883144f610ce2c6acb96b1dcbb26ad57b805684892e8ab9d
def n116_14 : ℕ := 0xb819321eda63f07c76544967c44481b593d3a102f81d131c6c9e2cea22b71b48c071c13b7f0df2736670dd140bae2aae1da879c1995
def n116_13 : ℕ := 0xe91f39b17a62d00dd97b3b75d3db5ec4cd0bafa6ff8f9ed76df01e382e34807c2b9bd85a9fb9f27bc99b925b797d5722bd162c0ac9d4f26f73
def n116_12 : ℕ := 0x1c4959f018e99d5eae3383e6fc04ce2fc1213b0033625d3603c6f2aab0f7df64c88aacf2069a9b34ef08c86701df14c89ccf3ea111fa5dbada87f
def n116_11 : ℕ := 0x7a83c4ec8be4c8237df37a960cb6fd0ae9495af2d81a76284b82901f55f9813b15b430cfc44f4d4110af3c650bb8e0a3739a406e65f3071af1a5bd2c0cfcf3e5
def n116_10 : ℕ := 0xd28a3dbc796488386181bb0bb887472cccc09cb0b82100ea78cae3dba85243a8d3ef964602885045d2a0042694e54ffac42979b2eda497436bb6ea3a1a3aae69e100274dd
def n116_9 : ℕ := 0xa260cf9d244ecadf3583597f65e5203f0f81eb3a37c17787a123e1706177db1069af4ba0a75c37dad4c227a1bbffffece15d2ebaec0b7c23d95d7b3dc3360d5940d074daf87562a89
def n116_8 : ℕ := 0x67a325286a2b580e6105a220773ae36c990f2e886afa0617a7ce4602f71ea5c199294ec686b965c10923d0859dd88e01e24d8414b8246759be8ec3794dfc31c280ca14dac7f610f51786dc5b18c163
def n116_7 : ℕ := 0x109920f37900f11a4d89e6f733186e6c64836e73d9220af9c9e009367993e88c01879d9dcb93b14c3ea12366347e24fa3d09d1f23485c625e93d87bd9df7ee534ae35000cbcb917d0e92cdb87d5df507
def n116_6 : ℕ := 0x14b19b4a18acafd778e058b2f8eee5e6a90ebb974f1b6bbc575a3a7fab8b72c49293ba962d7d66df13b5678811f7b01c085f451b64a315cf737ac33d9aa59c9a8c4dd0453ab4874319529c96a30d7353e6fcc3cf41
def n116_5 : ℕ := 0x570ef7342ba83dbf16011fab901367ee0471c1e1ec98af162a78b04e97ee3abbb19deed55906a9ed2ce8a1d3577f142ad0f7a062119e03bf6d49787419730e395a05671ffc3000eead926f4ca7f307474e1992dd03b4f7d75bb
def n116_4 : ℕ := 0x8c63d72db642bf0a6be8f1e53646fb41b854bdca65fbbb9ffb9f3d37cd4a9fe07a8d918b351f19f7c2c2682d82031ab3269e8d9936e6284b84fc26d1fb87ba15edeb7fa81b47b84f7b1350d324557824bd6dfc12f6716ffc95d6e581
def n116_3 : ℕ := 0x118c7ae5b6c857e14d7d1e3ca6c8df68370a97b94cbf7773ff73e7a6f9a953fc0f51b23166a3e33ef8584d05b04078ff8c6074c37109134ddca205816f9fd91ca51eb857c29f591b2d9bce87aa354b3daa64c0b83da1c2315b4941d9f
def n116_2 : ℕ := 0x2d19ff7de02cf30db10f134548750b5e1ecfd713719da8408d34f209ad2f5db2f49e0abc43472d829f332e89e1ec1f09cb21eb4dcaec0403a53d1339fca48f2239207d8f2f9beca608013c527b83b3c035033a639b18d2ab698b5f99f536af
def n116_1 : ℕ := 0xa02ef2d0b3a5ef7c248d42e8575a6b16fc28739873fd3752ba26a05f1089193614d220eba34ad565c9bbb571608474c88987f9347345c5c4fd85bb1b424b3dd46a14a2eb3c9a6147000c336fd0a212962b155986e9c63ea2854bb3fd93e70e3a5940293
def n116_0 : ℕ := 0x13c47b892c68810c4d7cea4555fe377d4ded62ecab0b2da359b2f649356592209d5fde84fc7da7d9bc87140dc2e0e37ab5182412f5516cad13524ddae333595b968740953b4c7fe9253961442f754d0cffd239a121212abd4bba2c181f21c26894073b7661df41a5
def n117_34 : ℕ := 0xcb1ec501202024dba5ed4b7db66ad7af8f
def n117_33 : ℕ := 0x17dda3fd25f2531d5850f952e22a96788c07268fd11
def n117_32 : ℕ := 0x3b9833bde1015a0b06c832a36fbddb9575681b606348e7
def n117_31 : ℕ := 0x501ca79cb613b61e0afe40fe03959a49843156e01e8c890b25b
def n117_30 : ℕ := 0x22097abb7a4243ed92a6f6039d6a7fb7cd4309fb6f0c804d57b8072315
def n117_29 : ℕ := 0x5d102e2879f9a132564f7c011953486e5d3e5809f2f6a4a36aa25f3b2ac76c1797
def n117_28 : ℕ := 0x47559f658f00febc87a06a7f7df7f9f8c96e4128d8119edf9d2b29d22a70a9fe77e458c98aa9
def n117_27 : ℕ := 0xde5b51d64fe8e2774565b0593adab704ac87f1cf97383929363d2f565b774cf0c3269d5e5e824e23b31b
def n117_26 : ℕ := 0xe7a468956fbfa75a49f4d33238c2a4acb7bf601de7339de56e2017a334030d22eba3c4d01038039ea7faaf769
def n117_25 : ℕ := 0x213cb346073ecee75d97d6a1f390c28fb6145068a27b832ba235d08abfb95684d3a7ebe5797e0490a0ba609571721ab60e69d
def n117_24 : ℕ := 0x1858d43d68064c5119ee61e7699ae2c4bbd53a1a1b12765b74f12e8f53cac7462a86f47afb4fe9d209d1b669535ce8c960a809c00eb2a5
def n117_23 : ℕ := 0x609c3024a62de02fa6f3aaa0254564778b6cadda044a1a5655446172b24a5b4ff54e487eb9cf866c8940c8d3b67ffcac0ca760a2420d2001a7d17
def n117_22 : ℕ := 0x98b8e75aef72a555543b50ca08eb2241ba375d1394a7e48259ea88cc00395a1f83ff127888e53e195894a404423558b47a4a99e3c67aaf79e34b5371
def n117_21 : ℕ := 0x148e5b3bd05ca95ae52f5fd6c1854e0362c575aa23b13d14bf843e5b9d43b7e2a543285f33462f4fe8384e5ecad6e00ee9885d5857fd165e0c12a82067ed
def n117_20 : ℕ := 0x19b1f20ac473d3b19e7b37cc71e6a1843b76d314ac9d8c59ef654df28494a5dca2737071c220fd20e4e8bcba1f5a8c35c07d6a881557956844a28b0e4430c1
def n117_19 : ℕ := 0xe17e893ae630cd11e004405ba75e3ede90e2e4522aa162f4997cd86c745339cbaa2f27b6fe0d5585f50e2f9d87109ee75095bb822ebba951d6db168552f3ab003811033315
def n117_18 : ℕ := 0x2de57c7ee783133531a3931b68fde85a245b03dc0c3aa0cc71687890d214ce68d10e96af74ee1f1466f55657860ab18526590ef3e4e10675e408fe3981e8e423b1548537d83bd839b
def n117_17 : ℕ := 0x6744581d88e6eb37afb00afdac3b4acad1ccc8af1b83e9cbff2b0f45d8aed06bd660d30acbd9705e031a9123b0c1016ceed9e22e22efb121ac9c9d5bd485b7441448eb77c7835fe9d33
def n117_16 : ℕ := 0x1d8b46cd1ea8bc98a9081401097ee6d34ac07f44beb8d5762365b83de64adb6cf174228ddc8163b93ad1e6fbb7c7f7b8ec75c45393d7255352204c258d6f155b7f568ece1c53369cb0895e3129
def n117_15 : ℕ := 0x37ae4fadf17a4f814f01c3837c5f7513d3700f5c15dae5fe28f2635e5918b0cfb087ba6790c6b364415f03ba0e8c9dafb2692f76f1f5de00aa77f50b718a7464b92e5e425a4ea0c5a113d794607095
def n117_14 : ℕ := 0x24fa9fa2c112feb51c7c67dc5ea5553cfeb7b7f363f3b4265f2999c634a3c9ccae78e3e7afc2363b67a3f7f7d792af6a47423de57aa4449affb8ae76b1d7a4754142512dbeae0f1471163a08aa55016909
def n117_13 : ℕ := 0x223c05c9acbe95cdab5f2c27039f0fe977d0154c53889dc78619835c7ebba1d27d85eafd7db6cc34fe3a49c7a5f715f003153ab6982b27e46a1c6806093b97d741380d6d8d144846bb7c6d6f85ff59ca5fd3
def n117_12 : ℕ := 0xdaf7612238a0effdaa2ef62e0c2d04084cf85bd54241c110bec939a20d4ed744fcf9aa712a0771f68cb9619853ef2108d5a94a381730a187d073ff5c29547a9e9d2fb31c7ac189c2d161479adb724e7a9007b724f7
def n117_11 : ℕ := 0x16431ca121afe4c653386c49687ee7a3f40b541e2b8f7d67fad5a75b08c85f04e4944623275ce7c72808acf957dccc027c1d02a3ad40edaca74144b7bebdbabca0bde662b57df2bee2b7adc30e7b7524ac2a80512698c05
def n117_10 : ℕ := 0x480805921b4f6ee8f3247fdf44eb1cdeac90e79bde51b6737fc96c0ebcdad1f184d7012f9e4ccab093b8922c9590d91bb6699c04bda25cd2d36d4d39407558596b090a60176ff61c51918df70686241e37aed01e45ba538ed5
def n117_9 : ℕ := 0xb9d5e7afe030caafe6e45f7d68955c2fc1ca8563ed1b516a40f137698a2058e08834688a1c28aa52aa11bb78bd902e2c38d6a31f99dc122c6e7f820ae03874447cf0a291e956b6ba04c020a5333f761c92272d81af1070d1082eb6d1
def n117_8 : ℕ := 0x3e6ddbd5155064171790b81421222cf80b1a08cf91a72d59b1d1089d7466dddb6dc19b1e6575a937c521f4fa8fae7a7f30a8219a1948e8174a87ac29bd1b8bea1e0976347f98aa54c802875895ee086ee00e180eeeb161a604a6cd612f
def n117_7 : ℕ := 0x618ba77cf14d9c6414d21f9f73c566439158adc4539536dc25d69d7605e0baa6db7e825f7e87d86724050ec78080a456ec93867c3dfba388b66e4bcaee0fed8720e42541b0a3691675de023bf3666ab9cc5f6e9a7bc677d3e13473555d5
def n117_6 : ℕ := 0x986a35b33909445c6088516924e46fc9931a8f82c29925b7fb1f5608692f23a4b6f5abb535b442212847e717b8c90112192c3ece08a0d2ae060603a6e7f1590dc98b57460d7bcfff0058a9a780de7a173fcde892cffa3aa7727aa8c5008b
def n117_5 : ℕ := 0x319089f6884c437b0a645479713f495a4d16632b45c84d841469f0ba3c349457507f6416adb6de81485961e676d75d9b9adf6d99276d8072cfe1040f17af21a31aa5f19c1a5658f4268e44810106befd3c15e029104b608b55e4c6b3ff1d4cb
def n117_4 : ℕ := 0x3390fe2df289567a7af5b5ec151a797de4088732779eba880690404e74b62cb747805a32b170cbc5a9643888fa72f42c1c84d3294719953ec9047fb9b7e8680c50044560dd148c9e073b463e873d0aece396aa3abbb3a3d0acc3c4829427146b4615
def n117_3 : ℕ := 0xce43f8b7ca2559e9ebd6d7b05469e5f790221cc9de7aea201a410139d2d8b2dd1e0168cac5c32f16a590e223e9cbd0b0728b62553bd76c154edc542facc1bd744970c04acbad512ded1235ce850b31cfa4fa90be25a9e8ec58f1470b98d515647fc1
def n117_2 : ℕ := 0xa7973a15543e590e0f9e8f3f44960ad9251bb76404c3de3a1554d0fefb501153a8612524c0ae96426685b7bd2df5998f5cb43bf2016ca82577ab479cc6127725e14626c8fddc3dc18cee92cd16b5a62a6100b5fb6563ff1b6cd4731f81933ed1f7aad
def n117_1 : ℕ := 0x29532a328265dfb59799f91279c97f6ccb46759889accc2c12828a08dfb81e45c0e4f448b0030ccd1f87b8ee85f52f7d79bc6987833cbe46c6ff40d86368091f759ed97730778b5dda1859a55906378584df27b509cd7b6a5716301514acd4fc67e56a51
def n117_0 : ℕ := 0x4335baaef5ff67a7799cfac1f6d12d1e062a9eb498395034ef58eceaa57fb460482b8b6cd149c659cf1d45922eef7fdec8cb675c39efed76999cdf830e319bd0a6e2fb9f75f70e9a0562db4be1351d5154c5303fc814ec927566c186e13809f017c6e6708aacc9ae5a83d441
def n118_44 : ℕ := 0x1ec68600a8c44cac70c5bbbc2226b24258a105228411
def n118_43 : ℕ := 0x2e15b9586378700d2e4096b579470aad06aee503643454bdb
def n118_42 : ℕ := 0x96b422d95a9e6c5ed70dab7764e586c0cf52a03a5fc0a5005dfd77eb
def n118_41 : ℕ := 0x2db7ab6661be792e114b14991b2aa4e22869c94c7c0d4b1978ca63ee3c65
def n118_40 : ℕ := 0x5bcac62390406f4e7eb8bf5b688b9f139c1c7c470a64f3736da3f5ea5bb9dd
def n118_39 : ℕ := 0xb9e485697f7f9a3499e2c1ce6e6bf6ef442f65a787adf197532c08c535dc015ad99b
def n118_38 : ℕ := 0x5876f44d58a0e58e904b9d631124791f955f880fb3b185ed4faeb139c3633dbeff67d557
def n118_37 : ℕ := 0xefb14dae1142f1fa65b6e04f8b5272ae3318f168f9f34b91173442fd84b058bad0e55586a99
def n118_36 : ℕ := 0xc432b85b1ee10412a6ac9ad27714ded7f318368a6348a3430f11994afc992cc47ab2f3c2b727c2c39
def n118_35 : ℕ := 0x93260a445728c30dfd01741dd94fa721f65228e7b2e58528963ea610d7bde8d70ef14339d9a29a9323
def n118_34 : ℕ := 0x778ee85786d11e7b5d912e584090b7cb9822c13c3cbc38549d81d0ab7e15d03f2429a229bdfe5959e75
def n118_33 : ℕ := 0x2f6fa01ce726552432150fc76598f31e3c1bed1350789763c710d1c9282c7392872580d5d755dedcdd6bdf8d
def n118_32 : ℕ := 0x24363ca39a0289865e36c5500056010eb3cddf778243670bade110987200aa1f5de6115d305d9c227b304088b8df87
def n118_31 : ℕ := 0x5c0f13c25de000ce5c51391f6f5ac1e4096d62e91653f2d2a4f1e4e921c8583520d3eabe0695debd736566e801f052547a81180b
def n118_30 : ℕ := 0x2b6e44ec64559ba15ae17998ea82ab14daca90f7c2be9ec08c3cf699413f9e30b315261509488db2d70de4e453d887499a02ab7f11e3
def n118_29 : ℕ := 0x1e898876368c316d73e6897f84e3e04aa9d66dee34ee079f629add58caa8b8519250dd2b5a69af9a44abe1e368e8811477f05506b6c397
def n118_28 : ℕ := 0x174081011fe7834b1bd4203a09f72dcc2379456d33cc101181d8796db3a7b8d1f47e99cad1a5a8d930ee16f311085ac4e48450e30b46b8127d8f
def n118_27 : ℕ := 0xacefbf785d49e07e9ef9afafaa1e649e47d5f45c313db78235ba071fe8812c33044c907779e56076991677e7e030cdf0e316018f2617715fd3295
def n118_26 : ℕ := 0x5677dfbc2ea4f03f4f7cd7d7d50f324f23eafa2e189edbc11add038ff452baa4282bb9a5dac4984f4c8efd16047a362e1f25f0f1b54b7e23c227bd
def n118_25 : ℕ := 0x7bf5d9bec6de746ac2f3f96e6a70c91f747ddca8154bbd09d582d81b5f43c55b620649bbbd7cd7f4200b38edffb26654430a4f40b916a48acc789f8d
def n118_24 : ℕ := 0x1efd766fb1b79d1ab0bcfe5b9a9c3247dd1f772a0552ef427560b606d7d11dc3df3737fec85d115aa5eaa76d3843585346615d23d6e6096089946f419
def n118_23 : ℕ := 0xac61e2cd4c8d59e4771b46dd8c04d7afbdff06d9bd9d52e1ace9f486107b388951b5c7e297b98012bf1f5cb51e1bd637cdcb0321d916d49dcd4b730b85
def n118_22 : ℕ := 0x158c3c59a991ab3c8ee368dbb1809af5f7bfe0db37b3aa5c359d3e90c20f67abab44288cd364bf0b18ad6b1e61faf99df7356509e94a92561590d9d1541
def n118_21 : ℕ := 0x2cc3eb7a717a51978d31037bf73c392bed58cf17a19228d4a0303bd0280fac96ae8ec2ada6764ea0a77807c2284b44035c0d7189bc7185e31f13c4ec8dffea801
def n118_20 : ℕ := 0x864bc26f546ef4c6a7930a73e5b4ab83c80a6d46e4b67a7de090b370782f05c3b1f8c414b17a8c102b3918a5f2da53fb37d8fb8479acdd6dba430e0f6ac125543
def n118_19 : ℕ := 0x42bc99b3ad90f9a7d04e0724b11f32afaf2654f6e7d7d171c9ba5e4890dc4b85042340f4f5d473b0c01caa864a8a1c02b73490d5a6db7291637bf5eb485c7842654e8d
def n118_18 : ℕ := 0x11cac7fa2705e68efd48cd67883891435671f826d34f49969607efa2d89ebb22365a51db743f064c805c40c2f56b0ca1160bc004a152bdea21470db87dc80e0047637db67
def n118_17 : ℕ := 0x152439bc073703ac67c8ae2c75ee2161e8dbb81b18664e63ba61c9983b50aac220e0360c2c62d81b479b04d4c5661d098dd0df932142c2304a7d97d0b7db02ac35aaae41e272c3
def n118_16 : ℕ := 0x58004df92cd451e5fec0e6c46fab33c9b3968e7f90926f5601ab9b514bee8b6a71607151e14c7ffadedc15705e8ecb91cef64a4229f17463b7b090a540c3d8ac33e0b0ac063c5a858cf7f07
def n118_15 : ℕ := 0x30f12b5d744e950c498e88577f9ad6ed4d40db80320770ab752dd081569acac952ce0305e9acf66e609aee182bc8f34e4aea72794873f6b54c4a0ebfb5914143689f9ab95f9d875fc068dfcf05
def n118_14 : ℕ := 0xf4b5d8d34588e93d6fc8a9b57e0632a282444980fa25335949e51286b105f5ee9e060f1d9060dd5ae4a293e9f904587f538d9da10f1a00469ca7301c1408f90a089b641452f1adc5b990e89e77
def n118_13 : ℕ := 0xbb5b3a01c13cd2930995a1eef47cbec46bbc4846bf847b505c93622f1f88904ab0fca392a28a29f2a8cd3834d79a5989bddb550685ad29b923bab4b3e810b2298a76af74e3c07764136f6e62d675
def n118_12 : ℕ := 0x22e68e5e33af0479c3d90f9a332afcc936d1a2b6adccfdb8883eb45a272fc060e9d80fb860a71cb0ef8ddd67cded4ee306cd2343fea6260a72234b00ff556ee45d971dabb87fd0db277a5fc627e5f95
def n118_11 : ℕ := 0x1e8b3ea8f42b3faaace0f438295f733b9c695ccef01840ad2e0041048d6f19d50ccd28a78279e6537f5846fc3db7680cd141944197a9e78d8482ad45c715868c4c22fdc60b09759d3f674cf935e6bc4e81ff
def n118_10 : ℕ := 0x4ca3575f826d880629378b25ee671bacc10b29bac6d28a3fc6dce923013394abddd7c01294d40616df15bf8e1a4d88df3dbd1179f6964274373b25c6a85ddffd564a6e5cfb6dee105d9ee5c408a4f4e326788f6f
def n118_9 : ℕ := 0x3052c23895f26653ba7f28ba03c97d80369cb4e8e81b82f1e4b90cf47562f10f3a5a68f8f75d8c72eddbeb5e378d5d697bdb6f2cc0976d0f6ffa4108efc15a1a0f8f7ac6ea881f784ad4f8624728f7d9e2818ab578e7
def n118_8 : ℕ := 0x58c27810307ee5f197ba5adbfaf1e127d27c3a6b3e551b6cb3501fc1fbe49d6bb2ff27edaf0b27f76bb98976e0ada380ea1a5c408e78a7597ab921e04a3fc897b499d23b3593e02ce25214d617f2329871c20cc3dea7a237f39
def n118_7 : ℕ := 0x6083be5e4315d3db01edebe71ba5f95f189dbea1e6282d957be4bb081f69280024f3191998ac3174475906fe9281270f30f9fe69f5f6e572f32d67c95d15661e215b5268b1cd82284cdfd1d1529ba02549aeeb8dc46c1437bf03fa95817f
def n118_6 : ℕ := 0x364a1b1505bc472b3115d4b1ff8d5c457dd8bb3b117699a415b0a93491ab268014c8be1e65e0dbd1682213ef3268a5dd3168ace28411ad00c76d82d93031dd14f9ba5ab827bf56cf4467db5a5bf18ef76c4eb11af996ed15af91ed43853b3
def n118_5 : ℕ := 0x1e89af3bd339e8084b9c47a41fbf83e716c9e95139d2b66c4c335f2d91f045a80bb0eaf1194e7ba5ca932b368c5add4531a877259768ccc1b3f11740eac78b08f76b499496a37ac9bc614adc738ab7efb0ec32c4e3ceffb7cdc55c5da3a2e1
def n118_4 : ℕ := 0x89f50021c3bb18b9799381a4f16caf617673268771b8691c3e3e13795dc9f2ada8d0bd5e2ed30d9679a5d8b7ed107c9b15121ece72d7539acf1f7b69710132ed5c912f79ab4670975364326ce2cd834834e69a9767a6946b3b4127681e11c6a33
def n118_3 : ℕ := 0x8cc9856f6e0e1d6fc99e8c9dfda08c50e2488e345969583d5a8ec1d1f9dccec504706367c3d4ed0444da45027eb92281cc326d77fab6f2f5c806cc848b5d1a35bd52c24d3b9a7cda53bdba544e91e230ae42f82afa804f4e33c0173979be7d562101e2e1
def n118_2 : ℕ := 0x8a4d7b8c40f3145f40f5d9fb8c66189eb9672497185d60581bf0c25dcd3554fe4b5223824daeaff535cf0e4536418e322d7a61b807a0bcc4471cc10b8f11e1af676aa1b129b9a3b6a1a200d5ae45a5e76ea318ccd6c66b2c97bd776a848672037d1c6258d18f33
def n118_1 : ℕ := 0x69fff069786e5630ba65859f37db3ec3c12f0255cc21acaa0e216d4dc599d44a19a87884abbe69e34637ff16903eefb8fb0e3523d4d5d0a2e6a436a54dbbfa309d74cb8a10c58f72d75da165a899727355cfcf3b42885f79e2a6d5942aed70daf6f76776af93fca4a2a1b9
def n118_0 : ℕ := 0x2e5ff92e24b045b5518c6a75a86feb75a4849105894ebb8a662e9fd206734ce06b39b4ba0b234e536eb87f99df1b88e0edd6373fad1f3299283839478150a559d5bfd1e1397c1adc8e9fe475534ddcd1dcddedb63421e08b642a6af5011aa58aef86c1e119d674033a7db11
def n119_32 : ℕ := 0x7a74be1bea9f03cc44c85729cec90c6d3
def n119_31 : ℕ := 0xa2a30c7d139b310b49e8573fdd6a70a4f95
def n119_30 : ℕ := 0xa838534669ae6a969a1354f81ba919ec8ca051ce33f
def n119_29 : ℕ := 0x17b79539ecbeb808430e8b0567d27193c22318448b7d626c22fb73
def n119_28 : ℕ := 0x164edc8df41d1e1ce46a85717f699c1eb890f9bb09a04a0e19129624ae74565
def n119_27 : ℕ := 0x7a693cbff146c6fd0a6383be8be6c36da4765957be6d46490d4146ad3e8137a0d5
def n119_26 : ℕ := 0xf4d2797fe28d8dfa14c7077d17cd86db426aacb7f1da32fb9ac8e41939b0a171d29
def n119_25 : ℕ := 0x6fd14e4a92ecf7779773dc1157fa58870def10c85933c195a52078b5ed4f187723b8510b
def n119_24 : ℕ := 0x3889b8399dbfa9364555522a10d1fc964e12cd324a7c1ec7fb16f042d5c8fa1df2c7816f8747b386896fd0545
def n119_23 : ℕ := 0x107441a2db03bf492ae853c7233751e4369a2431a821c84904c34b994dcdf51a129cc1539585ee3a87434b3eca3e2f825432f3f
def n119_22 : ℕ := 0x29fda929518a13046460a01e0613955da8a1debf65522676103285bb81aa1e07e6d269ee96bfa2321eaa9c6a82752cc6ca7ade52359864ae9bf
def n119_21 : ℕ := 0x11d078f859c27f2408177b9e5f24642d27f08335637c1fbbbe947c7cedf697eb7f3ff48e563f1035ad465714b1a2afbc6571d7153503a605f56cd758bd
def n119_20 : ℕ := 0x305bc15c1b6e97e0b9f89b50ebcc7ab12a417cd45e0fc30d604cec42745b1360db84098f662da506b458f285ed6684511aea416620608bd46477968d862343b9
def n119_19 : ℕ := 0xca2cb53a61ac3b9cfdc3dbe79e4705407bb9205f939d0dcf45c82c7cbef82d5abf754d0cb10ca8b65796758957ee1fb616bd72ca5fa7cb4bf3cdc1d13d50c02fc4629
def n119_18 : ℕ := 0x2c2867cd3259483d38050945c4b7ef0ba785dd2c2013ab862773ca87770de097f41568d553c2d6f7929c2edc7d46b7721a04a255835b6b429525ed19a1a394a524f63844d
def n119_17 : ℕ := 0x1bbc5542dbeabbef7bbdcac0427e985c741aefba10b18a0463ece58cadf14cbf6207ed463184d34a1e9db1fd6d02946bd512d631698f30de0266c273f26e46a5d02a1e89851083ceb
def n119_16 : ℕ := 0x43cbc0c2c105e3b2bb3279ea707286f525234bdd9391b85267bd43520c2c1259e5bc9046635a9bbe416a3aea42f827657e46bb01b5158a6f17a786815f3d2f8408a307cf1336fb6068cef75c0d
def n119_15 : ℕ := 0x76da101aeb769d1e72a00b2e77c5268b7e6d129d9f15738ba6911126b40abae3ccf943450568f616614222ae7d731d411e43db316b2d72469f0af17c219fd196e0782c44f94bef9aa0dba4ab87123d
def n119_14 : ℕ := 0x7a7ad325c5d3a1853f0ec6d5d86416ab337e85f597cf1aad135c31c53afca8bd3e1c851f3245bccd667edf90c571a0d478ed579c5df7111f28d356de507eb378218cedc7d920419d3eda0e32ebb8a47e05d
def n119_13 : ℕ := 0xf4f5a64b8ba7430a7e1d8dabb0c82d5666fd0beb2f9e355a26b8638a75f9517a7c390a3e648b799acc34bea8a5cbaac85ebb1c17e7c0dc163c738d80b516b672f48fa49edcc282bde5879bfd6d04a920b7f
def n119_12 : ℕ := 0xd5714b36335f6dda5483a04169b96c01191cdd329d2dca5cdd5d0a3bd56b8d8ec9dd737cfd7bc7a57176e31c5fb5fb684ddbc67d145053db50a8de551c1da447b87ba5dc53330207c369a1c35cf297dcc7a88b
def n119_11 : ℕ := 0x323be9f38197359aa263fa776521e3ab42290b0f297e06e05b1925a894fa9010db025e6e2aa861bcaff42873dc00bb86c43bb787cec441eadaf280c97512da52d3c106b9ed7428f074798a5f0dfab12129a63a0a9
def n119_10 : ℕ := 0xc8efa7ce065cd66a898fe9dd94878ead08a42c3ca5f81b816c6496a253ea40436c0979b8aaa186f2bfd041f8b6c32dab7f2d2cf166928030f7436059777ae1a290c67947d0f60d5148ffc481da5d6b87daccc61d9
def n119_9 : ℕ := 0x18e8dd57ac0fdcc697d1a80fcf735e7d4c81c661d81d7c8d70cd45d20b68de5c46189b8a7b86305198d3a4308e4b1ff9f8bbc7ed9f174aab4d5760717145bcd178ab3b40bab6626d4f698227c0084e21dbc287f7d8ce63cb3b9
def n119_8 : ℕ := 0x224030588c95cf9110c04715bd3ea1ec493270c689288b427b1a4000cfb031bee061d5de69d88270322301c2c35c55e47c5fc8645a9f131b3f2d95dce48db470947c49078d900c34383293a2bd00f12192edec94ff358ebf616f
def n119_7 : ℕ := 0x1bd42747f239b8a5dd9c39c1a9c2e38ffb78fba14f70f12604055400a8bf286b164f7dc4b5ffe9fb28bc716e3ea76628f72bac6a1b3d14100026012fedb05fbcbd3e2780ad305d6c355cc5116e08f26699c526d78e0e3a4a2f187
def n119_6 : ℕ := 0x9360ca884d19f75f4105a61c4602590f3ad7b5b0307a511ea07efa2c255b174b373f11b8b82c39e57d606fcdbc897fe922e566b29ed3b4f39f24d32e9049dfb2acafb38ab027590eda4878154fc21f43e8dd0c3e6f91738a22f8dfc3fcb9f
def n119_5 : ℕ := 0x1e0e0c4d2172cb7a5f255897ca4a410b0c19ad45393d9b00bf1f5641ebdbea2eaafc71e02370d9ccc120c193b115459854de8294ff3912967fc66407720db7a422a2e173655481bb8244dd981610fd32a2a48a110e208fbdad75ed6ddcea4c8621427
def n119_4 : ℕ := 0xd0bee1acdbee2f6c2d3a69c00a19dedd71b5ecca0a044eec657fff446d1edf246b7767cef021552e99f83112398a0a79f809a39d09e60fe4256fab70d767033fe7ab913aca056d3cfc49c649bf9ca7a5b208cafe463c2111835f7be9d96bbcf60db4f2f243d
def n119_3 : ℕ := 0xe1ee085ac9cd0bfd91f78fc2a42ebe11267949b72fd567b7a55f07b4fc2680bcf7fc2d2f9e2fe3a4bf0efa845c9ca294c06fd6c7044b258173712c67d86923f890e8650234022f2bee364f12951347a6ff7210b1c0672e35480836acacc6fd4d1d80b64afbfcc07
def n119_2 : ℕ := 0x36d04358dde3cd424bc62fedc953fd2fd467b4e9298ee13a7acb042c48051bcfa2a58766e493b1118f648169d1819660ad17dd337575d81e1fa53fcbe4d776c8675aadadcc9490312b2dbe23816fe2c1e258254df4d03930b313bed0c89c599275cb5e02f74f7c9d4439d
def n119_1 : ℕ := 0x40e759be99bc5c6b1ff90b806f03932b42614c1695554e705ea5a350eec70c8e3b763ff3b5676109eae9e1bc6c32912f38f4e1cb8e75a2d3ec0a062c93a4ace9349943d1e1145dc46c78a3ebea844915c018757e74e1948587c84b32724a4b9d55a5010edc849206d9493da9
def n119_0 : ℕ := 0x401115fe7463167686d31e7656a5167e0a31c8a245479131cbef2ec02838c7b0e86a3333d5fb2421b10c3e611509e0bfadeffa5fa556f6e3268ab98cfd7fa19ec91d724b5c9e9f894e002738be327de7f21164264ae6b4b4ed44e2912ffd9f0d949deacd733a7f9293884df2b2ad9
def n120_34 : ℕ := 0x2a3da7222b63941d1de63c12906d963f
def n120_33 : ℕ := 0x56f747a1bf6b0ae9282bf3ca9f08ecca54d41
def n120_32 : ℕ := 0x516b4a0422618b1b0127e33d43b8f29fa9d767f1d
def n120_31 : ℕ := 0x6fa21a7bab23bdba0695b5ab450de935baeaedbc5bd
def n120_30 : ℕ := 0xcabbda2c5b3b368c97f95e1d525f380281ff6dad26ca6d59
def n120_29 : ℕ := 0x97e3b0351d9df8a760f4921f6d42d30e0b06f58e139c589552d9e0ca3d
def n120_28 : ℕ := 0x62a694a0ef856ad08dfbb8abc351c7cc3d9e8c50d93b581d200efc54933127
def n120_27 : ℕ := 0x269519a611f0340279517f822d47fbe23a5d7e6d15e55ea74c0b15ff084c13c354778b
def n120_26 : ℕ := 0x1677313f42d1ed48b0c4044ebc7dba1a6a1c18e251c626755cc9c1fe636129485328b21579
def n120_25 : ℕ := 0x14189f0d96c5c942061f57da6e9c7779a0eb22463d0905062c84a850fb5e81a0ea91fca54da75
def n120_24 : ℕ := 0x298c1e168d59c4f3a89ddd3686c5aa2e7c7c97225198b9da9e9bc3cceb2cb739b2d2198888a63613bc1
def n120_23 : ℕ := 0xb37f59fd6eadd4e4ae7a05b59241f93cd5d244f24455f4a6d1e558cb12f035e210dd3518d626802af0c13
def n120_22 : ℕ := 0xf125997ac9ed193b939cf14af1d74d325da5c43a361597f8ad1fa5d561f19fa03cb579e2da628f207c1681061be01
def n120_21 : ℕ := 0x10f4a4caa232abc6306108f74501236d8a95a7cc17cd84af393aa92b808c1148d364a5d7bdc5301a5b7fcb4244ac1f9d
def n120_20 : ℕ := 0x25d6f0a544510b6633cb91bef4665bc9abb7a242f6626ee7e9dec45418d1e332d25dc6c51b01960c53d601a7d9a7a036a56b95a3b84b
def n120_19 : ℕ := 0x201331fc16e8b2a9a1e78e8add2ac3cdf28ea88ac2d97002953dd46cbbb0345cfc71b14f143efa34534b60ab94289dd7478617b5152a5f
def n120_18 : ℕ := 0x9ea484778c2f27478375fe9c1ea3c574e2de04e091076f1250548df100e5b360e8101f2c0a7807aaecc349cfc5bfa02f15d8b2fced245c93a666f0842fd
def n120_17 : ℕ := 0x273db451746dc740d70c57ee6e08e29979ddfc2ab4e2791b7d4b5ac8f0342aff48ea11a9bec1db00efe9f932bf0da6be788a1741c363d729ce87cde26d3c0219dec3
def n120_16 : ℕ := 0x34a43aa1355c3447ef7c43058e04535b3b07d6839a5fbfceec78d26d869b3b9e2e645fd02f3ac17fc45a8accaeffabfbbfd25b3e93f92ebd74aaa8a561eef5598c29c251
def n120_15 : ℕ := 0x34524a1d78ad1ae608a183bc654f602c914ee894d99fc593e77caa6e8fa28d5e36710e8dabb3518121cb873456c3f8261892d92112ff1c6bca0310bee7aa6c60fdf37dfe46244dd
def n120_14 : ℕ := 0x4f9b33c3d71b606cfe21bdef242444d3cf158ede791c971c88b42d4f3789d216d7d503a49db08c9a8d83dd55554e40747a24009356802b743d16e54d5e522f5deb715367b104eb1c1d
def n120_13 : ℕ := 0x184c2bfdbf50c01f6455067bd4b4fdedf20de17a515144f35a8d967054c095daaee2693ba7962bfb7faf21e65ae98082eba61a06669bbf19727dcb0d9bbc03a689582fd6a5e9c9ed5c0599
def n120_12 : ℕ := 0xe0d14b49681e78a675a7766de4ac69479296cf367447a5aa6cebf0e67d2fae8dd80689102730b5ecf2b96fe333fe104a5fa3f09c1bbcf7cf2a2e19447fde7659642bf4a87440f0f30391094b5
def n120_11 : ℕ := 0x154149922cac01801cd7991e5bc29ce41847ea0f31f65615a0d43e828a8de60cc1107e2d5af486d713876562a2d56b9434ae4deab3cb8c86b1f05f903aae8fc4f0537feb8c3b4b7145a956b5fa215
def n120_10 : ℕ := 0x362ad00ddf6dc5f8d10592477a53ab192a446d9f846f486f9b82c4dbbfa9abba3b064993a500d2c387c06781c81a3565cac475e650ec8420127e4dd0c3231945fcb6a85930f432ec43854a7b2b7bfd8a9555d9d
def n120_9 : ℕ := 0x19825370b87b431e37f75eae37448cf05edeaf9c022f241dc73d2a52f897984638b1eb004ed18e4162db03cf7f6492b36dbfdb392383978f80785a1f88d3fb8372d183bf5e595bc6d896329f0c6f96ea9414a5a2b29
def n120_8 : ℕ := 0x675e8174508ebe40ba197559aa38b68cdbc2d1e8d2e7cf5ea3bad52ef5b63558cb5a95d8579e79fddd86005499638c37ebaa009bfa9fcc819bee3ae7e8e20aca2ca63aaaa62be6495fd94decec1d8e0f276a5b53dd12266d5
def n120_7 : ℕ := 0x216f956f9739329af07e4d684f27674a75478a6a357aaa8bb8a5abcfaabe428a5971895fb22fae3661f4adeb15ed7e9f57c6f03823b0a1a371b307a3c94e2f77e5168a359e261eef443573c9314ec9a7f0ea2e879248f385ccfe4d15b3b67
def n120_6 : ℕ := 0x18e4ed4acf9aac2a88d4fd6c0e2335ebd408fcddfb410f228c63639abeb0165af0fe2479a6f656751e9b0d64bdfda7a1e3ff484086aacb9d37ee4450dd39fcb16fae4e878a14d3ec6ad4bf33fef6f0ee0632b5e02866608d3371bc3dc290b4fa8b9eb
def n120_5 : ℕ := 0x1ecc0bf3fa51168dee362c0eb47459aefc1037f8397886515d8da0e5727fc76dd082ebb28d18ff6735ae3f5bfe048d92a278ec24fcfbad7c1d4421aaf8dfd7b4d105f3d7e2f92a70be02a43da4fd1daec6ccaaa4199e1f3f4e06911fbfa0c103ebfb07322b6b
def n120_4 : ℕ := 0x531911408faa4b9b7680ab60ad68f0fce6a0c3050511f46c0b2de5e31ab2475b8e5d417806373323bc17e97577a6c8ff67e3c7300198bfc4e8251d7151aefb2b7d46ace1bcd7996633d3b492795ad32630dcd2809256690d9d75cc9f7bb272f1a0c98631fcf4ca1
def n120_3 : ℕ := 0x166af3377ac1e105a0a8163bc4c81f8339f7be9c8aae280065c411d49463b86023180879712d443bd3ee336b40976e9966f6e2ec656d81656bf9182bf34eb1228e02973c30f152b10a73d09018caeb52fc4902315d111cdc6e32de4a86c14bce0ed09291283c21b4389
def n120_2 : ℕ := 0x2484362d5ef5cf8a2ab1cc375b89fb54c16c8d7cfde5af28a5c4610b45b66f54992a25cdd15abc25743701c1b436ab27e0b827a3115d2a8dd7bc700b58f8f6fef76cc1440d87a680cb2769550a115beaf5b09db0613dcedf7f802cbcbb81019249f19c47dbd5d3dbb7c57
def n120_1 : ℕ := 0x2d6301d469607669a32bc7aa27fae24d6a7ebb6584146bb27df4b27c02300da4be74c647adbf0e0c6f4f6463714cd8c04b0af367ea537ac81fd562db4d7107a4b3e04a3431e822d304f571f75d65f986126cbd717f860e2076a785e8d1a089f52a5bf318b249cb24822fa6ed97
def n120_0 : ℕ := 0xa3febd9c80c18bdbb2953071d27583b1b9cbeb1dce3dc923f11d28ea13e7a14c442bf070fecb55c2ee31ddbb5062ab2ecf26917e79afa377e96b10f1473f60b7074545cd3add5029edffaa2990a3bed80eeaebb0cc8561a1da5f37aa6312dec488d807900094953427ff1684203f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allCases : Nat.Prime 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549006468577 ∧
    Nat.Prime 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724254897991513 ∧
    Nat.Prime 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150273732653 ∧
    Nat.Prime 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004912425931 ∧
    Nat.Prime 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942330253169 ∧
    Nat.Prime 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986924436523 ∧
    Nat.Prime 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976067693473 ∧
    Nat.Prime 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228038348031 ∧
    Nat.Prime 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146750764149 ∧
    Nat.Prime 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587238055633 ∧
    Nat.Prime 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411427560481 ∧
    Nat.Prime 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543111741997 ∧
    Nat.Prime 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391264651367 ∧
    Nat.Prime 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481084929363 ∧
    Nat.Prime 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024596560507 ∧ True := by
  have pc418909 : Nat.Prime 418909 := by norm_num

  have pc1675637 : Nat.Prime 1675637 :=
    PfA38771.pock_of 1675637 4 2 21 [(418909, 1)] ⟨pc418909, trivial⟩ (by decide +kernel)

  have pc113943317 : Nat.Prime 113943317 :=
    PfA38771.pock_of 113943317 68 2 27 [(1675637, 1)] ⟨pc1675637, trivial⟩ (by decide +kernel)

  have pc1933 : Nat.Prime 1933 := by norm_num

  have pc2713933 : Nat.Prime 2713933 :=
    PfA38771.pock_of 2713933 1404 2 22 [(1933, 1)] ⟨pc1933, trivial⟩ (by decide +kernel)

  have pc137946430656081624491 : Nat.Prime 137946430656081624491 :=
    PfA38771.pock_of 137946430656081624491 446090 2 67 [(113943317, 1), (2713933, 1)] ⟨pc113943317, pc2713933, trivial⟩ (by decide +kernel)

  have pc112502268576169428386936802827003719 : Nat.Prime 112502268576169428386936802827003719 :=
    PfA38771.pock_of 112502268576169428386936802827003719 815550413599698 2 117 [(137946430656081624491, 1)] ⟨pc137946430656081624491, trivial⟩ (by decide +kernel)

  have pc353 : Nat.Prime 353 := by norm_num

  have pc151 : Nat.Prime 151 := by norm_num

  have pc41043311 : Nat.Prime 41043311 :=
    PfA38771.pock_of 41043311 770 2 26 [(353, 1), (151, 1)] ⟨pc353, pc151, trivial⟩ (by decide +kernel)

  have pc2995012490293 : Nat.Prime 2995012490293 :=
    PfA38771.pock_of 2995012490293 72972 2 42 [(41043311, 1)] ⟨pc41043311, trivial⟩ (by decide +kernel)

  have pc17970074941759 : Nat.Prime 17970074941759 :=
    PfA38771.pock_of 17970074941759 6 2 45 [(2995012490293, 1)] ⟨pc2995012490293, trivial⟩ (by decide +kernel)

  have pc89521 : Nat.Prime 89521 := by norm_num

  have pc1074253 : Nat.Prime 1074253 :=
    PfA38771.pock_of 1074253 12 2 21 [(89521, 1)] ⟨pc89521, trivial⟩ (by decide +kernel)

  have pc9883 : Nat.Prime 9883 := by norm_num

  have pc17178051001583 : Nat.Prime 17178051001583 :=
    PfA38771.pock_of 17178051001583 1618 2 44 [(1074253, 1), (9883, 1)] ⟨pc1074253, pc9883, trivial⟩ (by decide +kernel)

  have pc91372495700134209061174131113 : Nat.Prime 91372495700134209061174131113 :=
    PfA38771.pock_of 91372495700134209061174131113 296 2 97 [(17970074941759, 1), (17178051001583, 1)] ⟨pc17970074941759, pc17178051001583, trivial⟩ (by decide +kernel)

  have pc6138971318843331197631111774829027279 : Nat.Prime 6138971318843331197631111774829027279 :=
    PfA38771.pock_of 6138971318843331197631111774829027279 67186206 2 123 [(91372495700134209061174131113, 1)] ⟨pc91372495700134209061174131113, trivial⟩ (by decide +kernel)

  have pc911 : Nat.Prime 911 := by norm_num

  have pc53 : Nat.Prime 53 := by norm_num

  have pc16416221 : Nat.Prime 16416221 :=
    PfA38771.pock_of 16416221 340 2 24 [(911, 1), (53, 1)] ⟨pc911, pc53, trivial⟩ (by decide +kernel)

  have pc295491979 : Nat.Prime 295491979 :=
    PfA38771.pock_of 295491979 18 2 29 [(16416221, 1)] ⟨pc16416221, trivial⟩ (by decide +kernel)

  have pc26706910196651473 : Nat.Prime 26706910196651473 :=
    PfA38771.pock_of 26706910196651473 90381168 2 55 [(295491979, 1)] ⟨pc295491979, trivial⟩ (by decide +kernel)

  have pc4647002374217356303 : Nat.Prime 4647002374217356303 :=
    PfA38771.pock_of 4647002374217356303 174 2 63 [(26706910196651473, 1)] ⟨pc26706910196651473, trivial⟩ (by decide +kernel)

  have pc18588009496869425213 : Nat.Prime 18588009496869425213 :=
    PfA38771.pock_of 18588009496869425213 4 2 65 [(4647002374217356303, 1)] ⟨pc4647002374217356303, trivial⟩ (by decide +kernel)

  have pc511278638782986107260857629843194361 : Nat.Prime 511278638782986107260857629843194361 :=
    PfA38771.pock_of 511278638782986107260857629843194361 27505830512357720 2 119 [(18588009496869425213, 1)] ⟨pc18588009496869425213, trivial⟩ (by decide +kernel)

  have pc571 : Nat.Prime 571 := by norm_num

  have pc137 : Nat.Prime 137 := by norm_num

  have pc2816173 : Nat.Prime 2816173 :=
    PfA38771.pock_of 2816173 36 2 22 [(571, 1), (137, 1)] ⟨pc571, pc137, trivial⟩ (by decide +kernel)

  have pc2113 : Nat.Prime 2113 := by norm_num

  have pc1183721889624838321 : Nat.Prime 1183721889624838321 :=
    PfA38771.pock_of 1183721889624838321 198925680 2 61 [(2816173, 1), (2113, 1)] ⟨pc2816173, pc2113, trivial⟩ (by decide +kernel)

  have pc546879513006675304303 : Nat.Prime 546879513006675304303 :=
    PfA38771.pock_of 546879513006675304303 462 2 69 [(1183721889624838321, 1)] ⟨pc1183721889624838321, trivial⟩ (by decide +kernel)

  have pc1711732875710893702468391 : Nat.Prime 1711732875710893702468391 :=
    PfA38771.pock_of 1711732875710893702468391 3130 2 81 [(546879513006675304303, 1)] ⟨pc546879513006675304303, trivial⟩ (by decide +kernel)

  have pc2695302891422286173162972845233133 : Nat.Prime 2695302891422286173162972845233133 :=
    PfA38771.pock_of 2695302891422286173162972845233133 1574604852 2 112 [(1711732875710893702468391, 1)] ⟨pc1711732875710893702468391, trivial⟩ (by decide +kernel)

  have pc86843 : Nat.Prime 86843 := by norm_num

  have pc3644800711 : Nat.Prime 3644800711 :=
    PfA38771.pock_of 3644800711 41970 2 32 [(86843, 1)] ⟨pc86843, trivial⟩ (by decide +kernel)

  have pc328032063991 : Nat.Prime 328032063991 :=
    PfA38771.pock_of 328032063991 90 2 39 [(3644800711, 1)] ⟨pc3644800711, trivial⟩ (by decide +kernel)

  have pc347 : Nat.Prime 347 := by norm_num

  have pc11 : Nat.Prime 11 := by norm_num

  have pc2748241 : Nat.Prime 2748241 :=
    PfA38771.pock_of 2748241 720 2 22 [(347, 1), (11, 1)] ⟨pc347, pc11, trivial⟩ (by decide +kernel)

  have pc5969179453 : Nat.Prime 5969179453 :=
    PfA38771.pock_of 5969179453 2172 2 33 [(2748241, 1)] ⟨pc2748241, trivial⟩ (by decide +kernel)

  have pc1122176941085678075814571301 : Nat.Prime 1122176941085678075814571301 :=
    PfA38771.pock_of 1122176941085678075814571301 573100 2 90 [(328032063991, 1), (5969179453, 1)] ⟨pc328032063991, pc5969179453, trivial⟩ (by decide +kernel)

  have pc5609195229889569893816663090210920267 : Nat.Prime 5609195229889569893816663090210920267 :=
    PfA38771.pock_of 5609195229889569893816663090210920267 4998494466 2 123 [(1122176941085678075814571301, 1)] ⟨pc1122176941085678075814571301, trivial⟩ (by decide +kernel)

  have pc919927 : Nat.Prime 919927 := by norm_num

  have pc50824126897 : Nat.Prime 50824126897 :=
    PfA38771.pock_of 50824126897 55248 2 36 [(919927, 1)] ⟨pc919927, trivial⟩ (by decide +kernel)

  have pc3167 : Nat.Prime 3167 := by norm_num

  have pc1637 : Nat.Prime 1637 := by norm_num

  have pc5225854033 : Nat.Prime 5225854033 :=
    PfA38771.pock_of 5225854033 1008 2 33 [(3167, 1), (1637, 1)] ⟨pc3167, pc1637, trivial⟩ (by decide +kernel)

  have pc2637354088557123491148716087789533 : Nat.Prime 2637354088557123491148716087789533 :=
    PfA38771.pock_of 2637354088557123491148716087789533 9929816890332 2 112 [(50824126897, 1), (5225854033, 1)] ⟨pc50824126897, pc5225854033, trivial⟩ (by decide +kernel)

  have pc2711 : Nat.Prime 2711 := by norm_num

  have pc709 : Nat.Prime 709 := by norm_num

  have pc2287297811 : Nat.Prime 2287297811 :=
    PfA38771.pock_of 2287297811 1190 2 32 [(2711, 1), (709, 1)] ⟨pc2711, pc709, trivial⟩ (by decide +kernel)

  have pc66777824277587393 : Nat.Prime 66777824277587393 :=
    PfA38771.pock_of 66777824277587393 29195072 2 56 [(2287297811, 1)] ⟨pc2287297811, trivial⟩ (by decide +kernel)

  have pc968614889072091411429656386352011 : Nat.Prime 968614889072091411429656386352011 :=
    PfA38771.pock_of 968614889072091411429656386352011 14505038155266570 2 110 [(66777824277587393, 1)] ⟨pc66777824277587393, trivial⟩ (by decide +kernel)

  have pc28571 : Nat.Prime 28571 := by norm_num

  have pc1599977 : Nat.Prime 1599977 :=
    PfA38771.pock_of 1599977 56 2 21 [(28571, 1)] ⟨pc28571, trivial⟩ (by decide +kernel)

  have pc61067922137 : Nat.Prime 61067922137 :=
    PfA38771.pock_of 61067922137 38168 2 36 [(1599977, 1)] ⟨pc1599977, trivial⟩ (by decide +kernel)

  have pc577 : Nat.Prime 577 := by norm_num

  have pc8189939 : Nat.Prime 8189939 :=
    PfA38771.pock_of 8189939 94 2 23 [(577, 1), (151, 1)] ⟨pc577, pc151, trivial⟩ (by decide +kernel)

  have pc7477131229523755662851 : Nat.Prime 7477131229523755662851 :=
    PfA38771.pock_of 7477131229523755662851 14950 2 73 [(61067922137, 1), (8189939, 1)] ⟨pc61067922137, pc8189939, trivial⟩ (by decide +kernel)

  have pc275770214608410306297695985074763877 : Nat.Prime 275770214608410306297695985074763877 :=
    PfA38771.pock_of 275770214608410306297695985074763877 36881820867276 2 118 [(7477131229523755662851, 1)] ⟨pc7477131229523755662851, trivial⟩ (by decide +kernel)

  have pc266281 : Nat.Prime 266281 := by norm_num

  have pc216091 : Nat.Prime 216091 := by norm_num

  have pc50207 : Nat.Prime 50207 := by norm_num

  have pc64860599714232649087158001 : Nat.Prime 64860599714232649087158001 :=
    PfA38771.pock_of 64860599714232649087158001 22451214000 2 86 [(266281, 1), (216091, 1), (50207, 1)] ⟨pc266281, pc216091, pc50207, trivial⟩ (by decide +kernel)

  have pc2536772173625356348016167278044062741 : Nat.Prime 2536772173625356348016167278044062741 :=
    PfA38771.pock_of 2536772173625356348016167278044062741 39111142740 2 121 [(64860599714232649087158001, 1)] ⟨pc64860599714232649087158001, trivial⟩ (by decide +kernel)

  have pc431269 : Nat.Prime 431269 := by norm_num

  have pc1725077 : Nat.Prime 1725077 :=
    PfA38771.pock_of 1725077 4 2 21 [(431269, 1)] ⟨pc431269, trivial⟩ (by decide +kernel)

  have pc3499 : Nat.Prime 3499 := by norm_num

  have pc6280658479282774189 : Nat.Prime 6280658479282774189 :=
    PfA38771.pock_of 6280658479282774189 1040525556 2 63 [(1725077, 1), (3499, 1)] ⟨pc1725077, pc3499, trivial⟩ (by decide +kernel)

  have pc125942391905312259121859645161 : Nat.Prime 125942391905312259121859645161 :=
    PfA38771.pock_of 125942391905312259121859645161 20052418440 2 97 [(6280658479282774189, 1)] ⟨pc6280658479282774189, trivial⟩ (by decide +kernel)

  have pc599 : Nat.Prime 599 := by norm_num

  have pc131 : Nat.Prime 131 := by norm_num

  have pc2667947 : Nat.Prime 2667947 :=
    PfA38771.pock_of 2667947 34 2 22 [(599, 1), (131, 1)] ⟨pc599, pc131, trivial⟩ (by decide +kernel)

  have pc55117 : Nat.Prime 55117 := by norm_num

  have pc1873979 : Nat.Prime 1873979 :=
    PfA38771.pock_of 1873979 34 2 21 [(55117, 1)] ⟨pc55117, trivial⟩ (by decide +kernel)

  have pc33527831622363779 : Nat.Prime 33527831622363779 :=
    PfA38771.pock_of 33527831622363779 6706 2 55 [(2667947, 1), (1873979, 1)] ⟨pc2667947, pc1873979, trivial⟩ (by decide +kernel)

  have pc23402426472409917743 : Nat.Prime 23402426472409917743 :=
    PfA38771.pock_of 23402426472409917743 698 2 65 [(33527831622363779, 1)] ⟨pc33527831622363779, trivial⟩ (by decide +kernel)

  have pc646515433726796387568119 : Nat.Prime 646515433726796387568119 :=
    PfA38771.pock_of 646515433726796387568119 27626 2 80 [(23402426472409917743, 1)] ⟨pc23402426472409917743, trivial⟩ (by decide +kernel)

  have pc78261986283496156307895941189 : Nat.Prime 78261986283496156307895941189 :=
    PfA38771.pock_of 78261986283496156307895941189 121052 2 96 [(646515433726796387568119, 1)] ⟨pc646515433726796387568119, trivial⟩ (by decide +kernel)

  have pc1130771439296545554260886822106914061 : Nat.Prime 1130771439296545554260886822106914061 :=
    PfA38771.pock_of 1130771439296545554260886822106914061 14448540 2 120 [(78261986283496156307895941189, 1)] ⟨pc78261986283496156307895941189, trivial⟩ (by decide +kernel)

  have pc2377 : Nat.Prime 2377 := by norm_num

  have pc41 : Nat.Prime 41 := by norm_num

  have pc42296339 : Nat.Prime 42296339 :=
    PfA38771.pock_of 42296339 434 2 26 [(2377, 1), (41, 1)] ⟨pc2377, pc41, trivial⟩ (by decide +kernel)

  have pc3673 : Nat.Prime 3673 := by norm_num

  have pc6479173 : Nat.Prime 6479173 :=
    PfA38771.pock_of 6479173 1764 2 23 [(3673, 1)] ⟨pc3673, trivial⟩ (by decide +kernel)

  have pc18381167954229331034503 : Nat.Prime 18381167954229331034503 :=
    PfA38771.pock_of 18381167954229331034503 67073466 2 74 [(42296339, 1), (6479173, 1)] ⟨pc42296339, pc6479173, trivial⟩ (by decide +kernel)

  have pc445093769176894721486600482987 : Nat.Prime 445093769176894721486600482987 :=
    PfA38771.pock_of 445093769176894721486600482987 24214662 2 99 [(18381167954229331034503, 1)] ⟨pc18381167954229331034503, trivial⟩ (by decide +kernel)

  have pc7591 : Nat.Prime 7591 := by norm_num

  have pc787 : Nat.Prime 787 := by norm_num

  have pc418188191 : Nat.Prime 418188191 :=
    PfA38771.pock_of 418188191 70 2 29 [(7591, 1), (787, 1)] ⟨pc7591, pc787, trivial⟩ (by decide +kernel)

  have pc97424466480889 : Nat.Prime 97424466480889 :=
    PfA38771.pock_of 97424466480889 232968 2 47 [(418188191, 1)] ⟨pc418188191, trivial⟩ (by decide +kernel)

  have pc745231 : Nat.Prime 745231 := by norm_num

  have pc74060815180656764431098477072013 : Nat.Prime 74060815180656764431098477072013 :=
    PfA38771.pock_of 74060815180656764431098477072013 1020068976468 2 106 [(97424466480889, 1), (745231, 1)] ⟨pc97424466480889, pc745231, trivial⟩ (by decide +kernel)

  have pc64037 : Nat.Prime 64037 := by norm_num

  have pc2547904157 : Nat.Prime 2547904157 :=
    PfA38771.pock_of 2547904157 39788 2 32 [(64037, 1)] ⟨pc64037, trivial⟩ (by decide +kernel)

  have pc352332049662188503 : Nat.Prime 352332049662188503 :=
    PfA38771.pock_of 352332049662188503 138283086 2 59 [(2547904157, 1)] ⟨pc2547904157, trivial⟩ (by decide +kernel)

  have pc1847 : Nat.Prime 1847 := by norm_num

  have pc317 : Nat.Prime 317 := by norm_num

  have pc12880979 : Nat.Prime 12880979 :=
    PfA38771.pock_of 12880979 22 2 24 [(1847, 1), (317, 1)] ⟨pc1847, pc317, trivial⟩ (by decide +kernel)

  have pc2344338179 : Nat.Prime 2344338179 :=
    PfA38771.pock_of 2344338179 182 2 32 [(12880979, 1)] ⟨pc12880979, trivial⟩ (by decide +kernel)

  have pc129853991057795442876330460444222483 : Nat.Prime 129853991057795442876330460444222483 :=
    PfA38771.pock_of 129853991057795442876330460444222483 157210986 2 117 [(352332049662188503, 1), (2344338179, 1)] ⟨pc352332049662188503, pc2344338179, trivial⟩ (by decide +kernel)

  have pc34499 : Nat.Prime 34499 := by norm_num

  have pc2039 : Nat.Prime 2039 := by norm_num

  have pc2954425363 : Nat.Prime 2954425363 :=
    PfA38771.pock_of 2954425363 42 2 32 [(34499, 1), (2039, 1)] ⟨pc34499, pc2039, trivial⟩ (by decide +kernel)

  have pc17581 : Nat.Prime 17581 := by norm_num

  have pc8720177 : Nat.Prime 8720177 :=
    PfA38771.pock_of 8720177 496 2 24 [(17581, 1)] ⟨pc17581, trivial⟩ (by decide +kernel)

  have pc689900408094087268760370900709 : Nat.Prime 689900408094087268760370900709 :=
    PfA38771.pock_of 689900408094087268760370900709 26778612981708 2 100 [(2954425363, 1), (8720177, 1)] ⟨pc2954425363, pc8720177, trivial⟩ (by decide +kernel)
  have c106 : Nat.Prime 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549006468577 := by
    have s106_30 : Nat.Prime n106_30 := Hex.ECPP.compact_sound n106_30 0x31463a3 0x953fb767921e77ba4e21c03eb85b50bba 0x93204c6365a2ae80a31dd6734b2697386 0x15aaca434a70e998a98d1b4dd76747 pc112502268576169428386936802827003719 (by decide +kernel)
    have s106_29 : Nat.Prime n106_29 := Hex.ECPP.compact_sound n106_29 0x17c33c698a9062c56f2eb88cad4227ee5a38d64 0x11efdbb461e90b478fe5caf97ac2dd12991bea2 0x154fb6166f741db36ca2315dcf473964246e7d7 n106_30 s106_30 (by decide +kernel)
    clear s106_30
    have s106_28 : Nat.Prime n106_28 := Hex.ECPP.compact_sound n106_28 0x579bf0fa093a25f772d299122976e5afe77308e882f 0x2a140db52e6d09b344ceb6b7b897df66bb413111a0d 0x1529e25d9025c4decc4e33fc4398bbbcc15d5254594 n106_29 s106_29 (by decide +kernel)
    clear s106_29
    have s106_27 : Nat.Prime n106_27 := Hex.ECPP.compact_sound n106_27 0x0 0xd3e55513e011332ddedc0a4615233e2aa8bcd85646a01 0x57773a8b6343babd20a586979ed6fc23a04d06cf1b8dc n106_28 s106_28 (by decide +kernel)
    clear s106_28
    have s106_26 : Nat.Prime n106_26 := Hex.ECPP.compact_sound n106_26 0x0 0x1432b8de629dd2c71d8ffe4bfd6497b44288c49b5bffc81e669deb10 0x522a59979a16936a71b688bbbd0df405e37ab1e742c1342587f93007 n106_27 s106_27 (by decide +kernel)
    clear s106_27
    have s106_25 : Nat.Prime n106_25 := Hex.ECPP.compact_sound n106_25 0x0 0x5055e9616e5aad7cf4a5bbd68cb5c847c52c0cf9961adb7bf19326696 0x3d873639c6f26dd6c5c05940c400c3ababe96e5433db6eb47441b5605 n106_26 s106_26 (by decide +kernel)
    clear s106_26
    have s106_24 : Nat.Prime n106_24 := Hex.ECPP.compact_sound n106_24 0x0 0xeee7102d673145e5d26486155093a7d4377e426666d7f70d83e79c80864 0x3a6b5da5c1362791dbdc56f0d99bb7a7631169e4a9e8aeca54f61a0d9b0 n106_25 s106_25 (by decide +kernel)
    clear s106_25
    have s106_23 : Nat.Prime n106_23 := Hex.ECPP.compact_sound n106_23 0x0 0x23b61627dd53baf0e58af84fc294e13dcfe4de82d638a80050bb3dfab8cd 0x1b5f462094a95562b65daa1295c4a543a56c63dcb40238977c28fc3c607d n106_24 s106_24 (by decide +kernel)
    clear s106_24
    have s106_22 : Nat.Prime n106_22 := Hex.ECPP.compact_sound n106_22 0x82a3ad99a313783299d62566eaac389f353ba58bdadbc12b66e700efda18d0 0x94e31b778d1d72af45994e519bfac092655961c8ada64d9348024a0ec809c9 0x3848674847658e272222e7487aeff623701ae1f528ddd128a047597b08a1e6 n106_23 s106_23 (by decide +kernel)
    clear s106_23
    have s106_21 : Nat.Prime n106_21 := Hex.ECPP.compact_sound n106_21 0x0 0x73e8fadb06d0f0d14ebd7341a9d8e1befb076095e6caacf350d3a92879af8e84d3 0xe10ac1d6fbdee34ed640961ef60628ee78f74737fd44d9d539c2e0599471726ca9 n106_22 s106_22 (by decide +kernel)
    clear s106_22
    have s106_20 : Nat.Prime n106_20 := Hex.ECPP.compact_sound n106_20 0x0 0x1059cb87de664390a28f21669b519a87db1f555c8a9cbfe3b9733a5b2f8ef3edce047d707f67 0x121ebae60f89d0aca4671d9fde7abd77fb70acd4a424839106fcbb958ac79d1481e5ff13fd330 n106_21 s106_21 (by decide +kernel)
    clear s106_21
    have s106_19 : Nat.Prime n106_19 := Hex.ECPP.compact_sound n106_19 0x0 0x7c4a4127fd5ca4c0fc6dfc65dd013380439c03b93d9554dec0f0eaf9b5fe72487bfbb4e11ec6cabc0a41502 0x83346b868217c70cc9310f71183e9b49954170f23f7a4f1c83cf0ebbabee0c3486d3bec89279649ad94c774 n106_20 s106_20 (by decide +kernel)
    clear s106_20
    have s106_18 : Nat.Prime n106_18 := Hex.ECPP.compact_sound n106_18 0x15b034a211e7a3dc0083224e507fee35b8e868d483c7450f3af152bd94f3d0dab7255a606d2f40257b45ad838bf 0xc03c18a194fd4b22fd9bc6a583dead91002dd0bb8295694c8d433661ae98ce828a236d44b03d6b3afc3679e4d3 0xc9c1b9fab23c9bb2866f62d8fbefd5a282a821a67f293f71b77db4a767ca74b3f06dc13a983b89429d73a8ccaf n106_19 s106_19 (by decide +kernel)
    clear s106_19
    have s106_17 : Nat.Prime n106_17 := Hex.ECPP.compact_sound n106_17 0x1bfe400e92d3f56533630536ea4ea3e3ae2f115b280e0c6935989a3b598b6dbaba3edf2c1f0c2b221a41a7c67cff 0x3276d6932ef9dd1fb6716298e36596476e94967f99d34c59bc720355b120fbd0110b5f196aaaf8d0012e9d33b63 0x1e78d3b719ad01ceb89dde80ae0ca713f27120e7e33d583b120ab8f9f2b273fdd5bc1ca273b9248327abeadc84bf n106_18 s106_18 (by decide +kernel)
    clear s106_18
    have s106_16 : Nat.Prime n106_16 := Hex.ECPP.compact_sound n106_16 0x520a3d1aa02bd7354e68b05352dbf78009cb02d122dcd7ccbc3faed8f91d6858998467814d483e34c0f46f0e39a01cbca1960 0x95f90271ae4437627f30a588308a02692158c9eab7120a1ba159d7a88e3e88fa836f42f4ea4d6d0edac765d5d1a4226c28a20 0xd562aed944b728c1bd163fbce055301c1566087aebadc9cd3771cffa3b14bae96e7f38573e8b75ca55655113e2c8fdd8ffa9f n106_17 s106_17 (by decide +kernel)
    clear s106_17
    have s106_15 : Nat.Prime n106_15 := Hex.ECPP.compact_sound n106_15 0x0 0x584675e946c1734f021abfa0e1ba71086d9d19fc6d024fe832b8cdfb4172b7be88e9110070bc69adff0efba1eb5e7edd94c6672 0x21c8075023b3eeee64528e813489746f332e94070484dfbaee8bd1e8c66d665b872e432de375b03af775426338655f35fdfce6f n106_16 s106_16 (by decide +kernel)
    clear s106_16
    have s106_14 : Nat.Prime n106_14 := Hex.ECPP.compact_sound n106_14 0x11d883cf9402c9b71cc44e5b62b19485550f97e5214a7fc596cef7c9eff3948d96a2fcd5ce654441c8890b8507c91c3aba3ce35da19e73197a 0x44d247013761efa0e6be58e9cce8761fa79eb864e74cae64d8ca593b20b2bde4efab7155deaacb95d39970ede769ad77f889cf9dfd8e15ce6 0x136b8ba7df9089686a1c2baa81298f6e4f599b4f73137fdcabd653a3445ed2fae587cdbab920826dcd11a6e8a0fcc36f5d6787f59773ed19a n106_15 s106_15 (by decide +kernel)
    clear s106_15
    have s106_13 : Nat.Prime n106_13 := Hex.ECPP.compact_sound n106_13 0x67a89b6630db6e953b32639a2f84db597ce02df1ee9d0b18799d7f723e5dddebd2383d7b3e4c71206a6086d7a27815bcf7223b28266439a14f 0x10102e512c112c84cf37af9ac47075dc605a9d49eddf0edcd815a99e80eafe990dffbff6b9c9004687de294855f07fa6e5604c65a7b1c8f7494 0xe859aa8ba335a49df77e37eb69dcf90962eb3abe67ea520f73833725affd3451e97c410b0a1c8d8a76cde313a95e73252f7b08c2daeaafd076 n106_14 s106_14 (by decide +kernel)
    clear s106_14
    have s106_12 : Nat.Prime n106_12 := Hex.ECPP.compact_sound n106_12 0x0 0xe536bebc76716458dc4a8c9a380aa480b7a2c86b2098cadecb0f5816cc2a87da4bc118b2b72c6b914d7317701e1b6263b6365820d47e16189771b 0x1e73716fc6a59d301655537786f058a30389ba0d8da2a5441b350efcc3f0ae89e18bd62d3a3c6f71957b6dde79af96a5a68b165d2536b141ba4256 n106_13 s106_13 (by decide +kernel)
    clear s106_13
    have s106_11 : Nat.Prime n106_11 := Hex.ECPP.compact_sound n106_11 0x0 0x6ccb02595970b472ecf3750efabace8a9654269e9c83a3779799f9b7b0f2a734df1d06015f8cdb15043e01f5847372e325770f7d809825e44b770141 0x66851f965e4c687bd2f917ac32dc352db681c3b6de58a1a50c912b9d83d60b01d5a9a6c30f4330f4a6e835475fc27c851543b573af80197b3b2d09cf n106_12 s106_12 (by decide +kernel)
    clear s106_12
    have s106_10 : Nat.Prime n106_10 := Hex.ECPP.compact_sound n106_10 0x0 0x374772b517d698b4857b06fd2cae33e62ed616aea063e7b8f9d8eee630e84992fb5c65284c4990d4b22ee124bf97275a4c470f11f26c7d3612ee258af0b44f0 0x455156baad5ddcd99bf6038a1809cdb4904bb8bd12bee651d9fd0d345dd3e5e270e825fbc831e78975557e0dab763b04fe14f548cbfeca83d5b651b9e31b074 n106_11 s106_11 (by decide +kernel)
    clear s106_11
    have s106_9 : Nat.Prime n106_9 := Hex.ECPP.compact_sound n106_9 0xa5bc9434ce82f8738d25fae5d343f6d5fe8d320726bebce066b385cfd5f58cf9cd2b439302cd96cd0824b74cf7503f6fdae0ac721dcb216de30ecb231eca0f708a6c55d1 0x26b52cf043388d9dffab4e72ae72a0d775c7f9a7a7d0bc8c645c0ab5dbd17f2a1fdae5cdb23c6cae84aae0cd24cbaa8cd4cb97b2356f40f272a2f183da3220a65e9d222c 0x39b9750eb3d24c47e238818add50f047b9f07d8c14c5e21280a80c2aaf137d28e2b63848959c291feaa02bf07ac6178d5d23247bb0ec3052bee0358a986303a1df09dd3e n106_10 s106_10 (by decide +kernel)
    clear s106_10
    have s106_8 : Nat.Prime n106_8 := Hex.ECPP.compact_sound n106_8 0x1cca0ecdeed0d5c71351392fcf49b03c060c3e2d1688341d49cc5cd3404400f12207a53818feefdbfc2232a9d1b02ee15f2af38dbe10c1c0c05978af3999dec1c0b61bf5782a8 0xaa494471af01182a0387dd6f6bf9f22138d1556989450ceae37bf1e45f2ed93593b9222639bf4aa51cd4b718f3ceb587113671453142f42b97fccc68ab644c284f9f25f1bd93 0x1b708339bc9f7034b58592485f75d3071803f6f7dd0437b74ed533150aa73eb9b7f7c08d0d740d02a38da4a1c70a32783fc701b622806e928baecde7ae78a6af433c5fd5689e0 n106_9 s106_9 (by decide +kernel)
    clear s106_9
    have s106_7 : Nat.Prime n106_7 := Hex.ECPP.compact_sound n106_7 0x0 0xc785ea48b7e02ec7ad4504f944e669d415137500465f5c1da95563290d873426d3ac22578538bf54741dabff6fcccb7eeb3578277ccee826b5bdaf92fba83f4378a39d05b512527d28 0x280dfcd53bdac9e1eaff0b326d78b5f7963d8fadea3d63533b377f6f8c52cdaf6ddc5ae505543941a13a31287493691e7a5a823851469d58513153cce6d94b609db40c07300dfa6d053 n106_8 s106_8 (by decide +kernel)
    clear s106_8
    have s106_6 : Nat.Prime n106_6 := Hex.ECPP.compact_sound n106_6 0x0 0x118d973866cda0432049006d660448247da297e34688fb7efb7c7cb1a7083977b1931475f0b9b17c5a07590c1280b471cfd6d73eaa9433cef2ee92d22a7d75d0975dc6d6214b9407666a686934a1 0x1520ab64e3c661bfd1d01de690aa49dad8cbc1b6c7f2cc20492f1e13e27478a00f83b99ae5ded87a5c9ac4de5dddeea8e56950ace8bc647f63e57701c979e8302dba26d980f72505bc6c8bf8f436 n106_7 s106_7 (by decide +kernel)
    clear s106_7
    have s106_5 : Nat.Prime n106_5 := Hex.ECPP.compact_sound n106_5 0x0 0x6aa301ce6b186edd01f97c8fea94b4a35f4ff10f56e1f5d77f44c86d11dd396fbd8a08eeac9ff476a2cf3f9569258b00dc97251173d4bd0c0498dee0398096903aaface5ea2ed4396bc42f7ca80a52 0x3aea6f2605fa12d8a47b764ccab9bddf9d9a46839cacfcde2d7d2e1e09db955406de7167b0db68b06ea587e8ec217ee0cd126c97629dcb4e75b44484eff213f7d28644b60f9d6ef062fb1407582553 n106_6 s106_6 (by decide +kernel)
    clear s106_6
    have s106_4 : Nat.Prime n106_4 := Hex.ECPP.compact_sound n106_4 0x383c26a32eac9bec22f249cab7d0b0bcf031b999b8f71306d8614fe7fe6e434a0bda7895478394846576de64d2df0160e702149e9c80eaa4c612358e3d6e227dda6e1faf634dab59f9a943d3189d0427 0x322025b9e80956b4f0df34a9147f090f32da2e1456aaaa616e5ee0a992d9a313cf3956e736f8ff01b0bc365e4796eed45811f46d8152269f3154cf96349d3b3cfd3b53b7e0cc0394deed9dafff61f0b15 0xa67567605fd97103a79ad8ea68bf7b765b2b7db42f6c5e9c8c8413a567938933a04ce956b8e26d40f118cced6e63d10d9d33d2b7cd278321399aa505fd44289755364d68c7d8ecdd3b63d18611452e64 n106_5 s106_5 (by decide +kernel)
    clear s106_5
    have s106_3 : Nat.Prime n106_3 := Hex.ECPP.compact_sound n106_3 0x28b3f091598370838c8e1288ece86429c5db1ceb4ccbd934f3a329ce3e9d68e1b32c469fd884ccb21e37da6bf7774ddccc6471007c00cf00da7d41a5453f7434b05d3c3800c4bc918cca762da8c3fdaefa 0x62e3bc4541eb6ddcd42d64915da553f1c4d7bb732a0da65c407afae2b22d86f42439a74758020ebe621ae414c29ba617173344eb4199fa1d1f38f845032ee3a6c4e3dd2429e8ba256e808f16e05c92b638 0xc9d0a7d3fc493428db1590e93e7622e885917800ce52ab68fcf42c06ef78ef8ceb4fae1b53e42954cb8d94b23f50aca719336ec6b497b84a653c4775c9507e967aea3b34b14b670b98712bec44d68997d3 n106_4 s106_4 (by decide +kernel)
    clear s106_4
    have s106_2 : Nat.Prime n106_2 := Hex.ECPP.compact_sound n106_2 0x0 0x418857440d3cb4920d7b7f0fea1885d45f59b40097d42c35ebed096302d5f376b79111c5e2332b3f723261bffac982726c04c95997e69837bd74b3b43830ec5d59b6741f604d033d5e4da77b3be287f7ac026 0x21c360f71dcc42a7a45949dddc3fa1d1472f64f85661832ff89c97c5713ca79fffafec7febacc963df5cf8093674372044df18bb5c8a6915fec4c0cbfc3a98aad034b87b7011769c34ffe94b0a712798c1dce2 n106_3 s106_3 (by decide +kernel)
    clear s106_3
    have s106_1 : Nat.Prime n106_1 := Hex.ECPP.compact_sound n106_1 0x0 0x14818bdf353d6d7648f9325ea70165aac7859736d5e802946074dc528dc5ca2a282cc85a68a28edd50aee4656b19d8804d41b2223179bec127931b629af7b728acb7636c104b9bb0942fb1a574ee888a987d3267b37b4f486 0x26b328ef280d7010b1996378c091d81f00733d277fe809ec1d98b369514fe02c3cce0a63679f32c18505e0cb0715be91de4ff409fe1b731563f7f5c54548aacec30ab77dae6c06ce029c7d1688a1cc6d139b972d75d43f96 n106_2 s106_2 (by decide +kernel)
    clear s106_2
    have s106_0 : Nat.Prime n106_0 := Hex.ECPP.compact_sound n106_0 0x0 0x435b8400816c94148be3380c1d49df96014bad9e06982235223d12aad034b2b741e5d79f57d98dd86d4591707a4355bc201acac8d6bb2d6e6a682178ac37281dab96b92a4c9899527aa94b057436b1f4ae7eba85b2b668175fa3003de 0x3aad5e0bca83d47c5720670fc698552d9072aa54eb4587ea083f51e11d6b0617ab04e62413239fd49743a24a737154cc628f24769e66512104a55686cbfe3d2c02b3e92f0e25ffa440271a2ebf89a2f1759039034b5d6e2f70c095202 n106_1 s106_1 (by decide +kernel)
    clear s106_1
    exact PfA38771.pock_of 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549006468577 41345469795168 2 785 [(n106_0,1)] ⟨s106_0,trivial⟩ (by decide +kernel)
  have c107 : Nat.Prime 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724254897991513 := by
    have s107_26 : Nat.Prime n107_26 := Hex.ECPP.compact_sound n107_26 0x0 0xd75bbe38cd87c1e2fe686fd080cfb84f 0x105eaf8b56e03148daeb7cfdca809161a 0x49e52a78c1e4b7c62f1c35584141fcf pc6138971318843331197631111774829027279 (by decide +kernel)
    have s107_25 : Nat.Prime n107_25 := Hex.ECPP.compact_sound n107_25 0x3f61ff62524429482164c4314bf2a49ea266ae5f 0xf3cbac3eea2dd8abf4af0e4a84aadc3d4ebf549 0x3ab77f6d5ab298217b420b21c4147b17dee59121 n107_26 s107_26 (by decide +kernel)
    clear s107_26
    have s107_24 : Nat.Prime n107_24 := Hex.ECPP.compact_sound n107_24 0x1 0x760c3403c2c788d2c2240198882258bdaad23e5acf0c13d 0x6cf4f7bca477ea78ad291f80b10f2b9c37a0ef503256042 n107_25 s107_25 (by decide +kernel)
    clear s107_25
    have s107_23 : Nat.Prime n107_23 := Hex.ECPP.compact_sound n107_23 0x60271857fd3dbb04ecfab9940fce0b236550742efa51eef9698555626b4aed4d 0x5a83769c21f8eb4e0ccfc55c53e276169ab2e7b8cf11e8a11131b73800646133 0x3395f4b89f8c53c16b69fccde93cd9a074c4f9107068a6fb0dc48308f9e3f312 n107_24 s107_24 (by decide +kernel)
    clear s107_24
    have s107_22 : Nat.Prime n107_22 := Hex.ECPP.compact_sound n107_22 0xea71631cd50fb1c34434b9d12d09967340b614fd6ed4251217a62909f55e009f77a7c5 0x64d60a3c5fdc66cae0fb9c0f937a1e5c2381966cb0d2f160bac12f57016aa61009e2ee 0xf50b6f0dfdd46c40aa3df70798215514b54d75aff0b1437dd92d51a55c6ab2723474e0 n107_23 s107_23 (by decide +kernel)
    clear s107_23
    have s107_21 : Nat.Prime n107_21 := Hex.ECPP.compact_sound n107_21 0xbeee128eeea7bff15124b791d6d3e311130899489e43f98a4532eeea9e2266450589027ab 0x45aaaac4864e67a9937aae3c713bc6895693e0dc5b46a045da0f8f1e441db3086ab9b1299 0x6b0f958c2408b6762d384a87ba2c5f7b41d06d2cfc57b326a988dc4e913f051df05f32747 n107_22 s107_22 (by decide +kernel)
    clear s107_22
    have s107_20 : Nat.Prime n107_20 := Hex.ECPP.compact_sound n107_20 0x137e7ce20c768b3a4ddb09cd44a5d71cd922194873da86ce811744478430638937ed04c2b1d712 0x3bbf7fd0a74ea7fb896acba9c9592931e2a39a9709c3e0b50855a10a44ccea105314af39fdd4e7 0x500f765d4b2ae261f8267352ce9e6ac5ced455ae32ea8e70c26c138c1d1dc17e83b2c80266d2dc n107_21 s107_21 (by decide +kernel)
    clear s107_21
    have s107_19 : Nat.Prime n107_19 := Hex.ECPP.compact_sound n107_19 0x6d9d9fece39db1bf9e26c24e52d7a87a628b7a06bfb120083a1e3f0f95c7ffda9643aa2d27a5bbd87021353 0x4b9dfdfd40aac2d4c6fdf8735b827d61ab92f268a02d92763e049afff001ab0fcf6952ea2d58199599f9bfe 0x664b627cd14ce7de1936f3cd7d86f6a9ac0b23ed00186f4b3b43ba199d10063f6e03168531d5328f97719f1 n107_20 s107_20 (by decide +kernel)
    clear s107_20
    have s107_18 : Nat.Prime n107_18 := Hex.ECPP.compact_sound n107_18 0x3eac1115bf2abf3ced1523d41774a4939634fa91688bc0b8fa906f7955fb5aa3a6d8fbfe8baae8338a6e27f5fb5b5137d6 0x3656e3a088017bc328765ed939edb203946480038f6bf5aa393b1e737168707133835db20ce50fbb80549b6238b03149c4 0xd9b5642bdc2c199ccbf28785888ef323df7673b8d562c5a2f74c9ee8f7b167e1bc4c61ddf5c892d88e75e4419793eec4ba n107_19 s107_19 (by decide +kernel)
    clear s107_19
    have s107_17 : Nat.Prime n107_17 := Hex.ECPP.compact_sound n107_17 0x1b53599474365a2ad529c67fca173b201cf61ff143cd455c5944ac012c6890e3ed3de62cfb9da924d193b0dac26aea07b10 0x754e714909c0d45d7d9e9f14d1c786b43707fa09739097a1ec8c3d774321066e413568652174864ff527acf6012a7ed4ef 0x336fcfffbcf7740d03422e8d727e935c0df12f0778fdbcec26d5c69f8f19ef073e5626d10753acf9b7cb35de202c426f437 n107_18 s107_18 (by decide +kernel)
    clear s107_18
    have s107_16 : Nat.Prime n107_16 := Hex.ECPP.compact_sound n107_16 0xf035e525d2c8d4a3958946427e47b618318f6b0b1e1c0f3974749ace00507ecef1410ceab0ee12693a0f9db8225ca1438dfb55 0x909479b0e85c36d593a94d85ee6c9af3b5f52848d9fa3b3d137c562cf77ac2564020e23710c3787b0aa8683207d335660eafa9 0x8da4163b3cde4e106d6a9e4b31a9c1e892ad3fbf6c3a403124f38efed4d9cb6fa2288dcab4c2faf4648f216a7f54dbb523be50 n107_17 s107_17 (by decide +kernel)
    clear s107_17
    have s107_15 : Nat.Prime n107_15 := Hex.ECPP.compact_sound n107_15 0x1a5b71312996b3293368c0792848f7526ebda13d2466a0bb76eb88aa5997bc8ae3aa4f39821a025f5c4b62642e5b7dce6d87bc2219 0x15e58670b8bb27a6d5e7cdb5f4507c8d786685e35c60e0fcc1d4fd1c5a723a4d6675bb8a8635df8dcf2731fe101a89243dab147344 0x5edd0f5c7a9abd327da1950246bb7f3fbdb44e44e7cf06f25ec26f2377297becb9f5d8db1b2332afb7fd1f3ed4dfb7f073851205c n107_16 s107_16 (by decide +kernel)
    clear s107_16
    have s107_14 : Nat.Prime n107_14 := Hex.ECPP.compact_sound n107_14 0x13e60f08bdc0ea9223ba165eb9540f201a4911539d4560ed809c0de4745c19a5e6e3035fc2d120995fab9b3a4b335a246662ad1ab71ed6b 0x2cc599d92ebfa155593d75cdf97b8d9d12e50844a1ded330b6396918cb63fad1503522319e82962ef201c5a56d857e82a60132bc37d107 0xf788cefb708ae01e9a45d514711d3395c7881141716902fec80379a1c8fd173c84e4689bf8980fa81540bfb3fad5a80c83d5c991206f8a n107_15 s107_15 (by decide +kernel)
    clear s107_15
    have s107_13 : Nat.Prime n107_13 := Hex.ECPP.compact_sound n107_13 0x537867c4f1bd5e33048ce6d0d0fff24272492bc6605371624f85d838d99f973bc2782557a3202c3177738f74e5c24759eea07cf2c638e6c5974 0x2e455ec2dd31831bccb5a4e7c160b56db59214e41209a2f992b95de80963ac7922fb0b5f881c31580bb9c18b98df0d9b45064406f217bf3758 0x134c253bb2937334a0dac2fa0bfe23e8e99ce67295c0fd1add986d9f08c9a515e23de80548a686b718078c0ec09a9d9f6bbb2abdfcc16e5e1b5 n107_14 s107_14 (by decide +kernel)
    clear s107_14
    have s107_12 : Nat.Prime n107_12 := Hex.ECPP.compact_sound n107_12 0x1f3d2cddfdf4be1419f0f7962067f9db8c2390690326da8c2a00f876eebca019425ede81441e260d5ce0ac4ae52c2f1b5109ae3de08b0df72ebf021 0x15c943df6caaf0fca7703a133f9d38d515e2284ce83821e1ee24acc171d55967addba23b9336bb1e92918e8e931554707bc09b063ddd6212950f04e 0x35ad2da00808bfa6977c5fd93709a4fe84d4b2b42b5ac3cc51999330cc6620e813fc1ab4a9ae77a7328843b7abad5be2a0b48a6c083a7cc98ae08a n107_13 s107_13 (by decide +kernel)
    clear s107_13
    have s107_11 : Nat.Prime n107_11 := Hex.ECPP.compact_sound n107_11 0x7c068684be08d526d92d127d7f102943095f9e6dc1ae35f5f9a6d325deac24f46777e848e2e2fd645c51a06302325055d7a9258b8412ef4aab47717178 0x43e4d7048b5d87d9073b1b0e3cdccf1d43d43859f388465d64a1d0b55c429245abd0a88b8a5adc70e6d3cb5423e11911ec4d10031e08aeae36e0ddb6b 0x5b0e6349a2be0201edd3e14325ec4dce789faeb79650236f5db72253605ee63e1bf9c0ece283cfd3400ba51c4968e426beef3ea07ec6d26baf952a37ef n107_12 s107_12 (by decide +kernel)
    clear s107_12
    have s107_10 : Nat.Prime n107_10 := Hex.ECPP.compact_sound n107_10 0x2486d44aeaf203b552e79cfebc446940497670c116644a76d065e3c6c3913861a065c327c13bc1198d00d929ee412f5dff7919766e31725ab574bad0b8a5754dbd63e18b9006a5d5ab 0x12bf4cb6a990c422f459a89c294bae04def5c2ee3c3ebf1cfe4b5fede673dbb208dfbfb0e418470942c18bb592beab1953e07b06f1ebd251a3d701990cace3343791a38e0b2389f366 0x1fab2c402ad8dcc474fdf00ded7ad58e6178253236d4c2b96ae1374a015169627c3e914263cf7f8d83b87a9544e158f8b681767d36299a54378987c3bfcd175256f5c767d4d44ea9b n107_11 s107_11 (by decide +kernel)
    clear s107_11
    have s107_9 : Nat.Prime n107_9 := Hex.ECPP.compact_sound n107_9 0x190aae89db34669928cd4136d9f1544f1b7be87d0b8570961f2eadad9150292294f2c105d14f015c287d913e7991740a5706aef0ba79120fc77633a2d23cda740a3d9be023cfb841a820 0x18ae4378e12090d4e94770b4c99d1f06f00d0b1d79dc64638bfff830243610f9973d6e8af84138ce71d4c606c53ddf182181852421b8f33e0edc45d87e86f022c148850fd70fd610f237 0x9b0b8519abb57f94c2ba1688613c752607208e49e0e6f1ff1ea78f81d6baa42a4cf4d75d0f0234c237dd3d48d6435478113498120eb0dc4e7b9121384a7823d3140b3e486ee1a30b6b3 n107_10 s107_10 (by decide +kernel)
    clear s107_10
    have s107_8 : Nat.Prime n107_8 := Hex.ECPP.compact_sound n107_8 0xceef2bcccaed7817fea37cb4a2c1041ec2dacf94467b20669e1890a36fdc69f209011ebb55fa9c93de325f7e5e896ee238d4c63e9439203b0518c9cb24436c07efde82b985fd2e644eb0ce129d 0x34d16aa0d3ffa13f93c0a9da940e11fdc31872a40b9991ec24450fd8d94c808c4bd4f26a81b637251ea96f95dbc312ef97d029f731597771e5db0b637775f46d1431c47a0e6d666fa9013a0542 0x1559ef9df3a1c4ab0b7027d133f350b846c00a9b5197dd17fc0a3feb08682fb1b4bd64ef09bf182aab06056e487b28680d27f90367392e2d41b9b6e031f9a22478d8bc24c33e206d2e8b73dd18 n107_9 s107_9 (by decide +kernel)
    clear s107_9
    have s107_7 : Nat.Prime n107_7 := Hex.ECPP.compact_sound n107_7 0x1eed11224a673839cc859d5190b07919c6cb682068d165db99af4f476fb7639cdc8013bd6112d732913588c7576f24acef5131d860ba8058b80da8cdb9c2296489f343caa0b75cda839e853a7962334030 0x441c14cab6680065849c567767e3dbb97ea01543606b9a884b0e54eda85fe7d5b7b4458d28f37111516c184ac449a075db66078f9046c70ef430ba9a2fbca2681e3b74b4e2dbd2135045d8618e98b3f08f 0xfdc0a194f83099ff1d228c0433a65bd26588d341eda5012b36073fbee7ae4239870046b3eb0c1e212899fb191f651b99aa546bd4aa0eb97c6a5da77437a34b50390555072e8c70026c4544fd9b17951823 n107_8 s107_8 (by decide +kernel)
    clear s107_8
    have s107_6 : Nat.Prime n107_6 := Hex.ECPP.compact_sound n107_6 0x12009e52b9216bed5dd08a27da2d93c58b35e0d40dbcc523364ba24305da5587870492683095778fd4b9d6ab28699f6e58a8ad395bbecf882066bcc43c51893797ca75123ddd9bb4ba4ae13199a13978866d 0x174a38ee8f15947409f6ec189ea46db753ae4c92366693b7bd683d51a23cccf73cc685acd378e7f5996832e63f58d55f3791ec72b5c13abff2736afbb93e1b5a8f707babe00e8736e096da1691a861c49c6f 0x14ae739a5ed321a6984fb046ac42fc076f8bd3b614752224c48f06132c0e87b8308ba01deb7642579215674b7c56aff1b1487d3394a49445f5242bd564cc7f237fc6856a05cf595198601b76d063685a813 n107_7 s107_7 (by decide +kernel)
    clear s107_7
    have s107_5 : Nat.Prime n107_5 := Hex.ECPP.compact_sound n107_5 0xf18be6ed565fa65afbe234815bce1cabe74acb560cde3041bcea1ea1bb0581337c0883ef7988965da8db68f4e90f77c8940b6297adffc10b19af5aa28ff07dcf6202803eac9e99fd89a5d4702395ea23c5ad 0x85ce7993d4c74fbde0ccd843e926960fc9dddc026e6f4ffa440a811f854a074a8c09bbfd4ced7f59a7a4431a3b0e59e225bcbcab7d732166a74745d5a1ad2e29c9eef12e9324ece05d48bbeafc1121b6f77b 0xdaae426e74c0380f6515df51244c08df85dd85023387e6f2a54c672ac7e3a919e791816d9e0b0f348356b6fb8c93ec4c24a48bce5385f53ae63512d94794a05c8685f5dc99a31b21bfc6915ca281257ba098 n107_6 s107_6 (by decide +kernel)
    clear s107_6
    have s107_4 : Nat.Prime n107_4 := Hex.ECPP.compact_sound n107_4 0x534d7c91c1b9fd33cd0141772026096e3919833b0bf8576d3e0c0ef11b9ba37e51cec24e0d8e370c6a8b6c2a36df8f0a0bad49d34502d40aed85d3ac5ef15705522da46d71feb97f3775cd2e8c62f03669fd8afb7 0x551af106e30d09aa3328689c141b173ffd8c2e9dcf2467c084f5f90728f2d02bf47a58a0f35cfe5085bb085afd97bffd7ebcd87cd7468079f7424300cdb15117a805a2c58617d045ae3f812a89449fbed7438de9d 0x122e2ca132fe125ac5dfd3bae68c0d9575c0f6e168e46d9c34853cb967ae722b4a6f053b5eb23757f2218a11eff6c42916e2b180383ef521d573afffcd7816cc5a57959cd088ec4a9210f9648ab2ce890e56d61cd n107_5 s107_5 (by decide +kernel)
    clear s107_5
    have s107_3 : Nat.Prime n107_3 := Hex.ECPP.compact_sound n107_3 0x1592d1566ddf2415b89a6509d4454d3b0a6f02d219ecad38d001e9ed3f387eb2280459a48181805d04a8fa776f12e13e1dd376f8a3c81b7ee0c1a746ca788cd21b4405126084f1e91ebd4b6325a434299e6916855d4d 0xcfa4ed5c89b033c0041ff418288cb7a40e7afa1bb7ffb94b39ff23c3894b338328c6028bc80fd950cd9becec261e0c1b35c3d4bfd588d53985ffbe42b105a9d55d24013ba0844dc2fd1c230e4801e34c1463fa1517f 0x231b0efa8c5cb3e7f70c1c40cc279d78297b85e7e4cb6bbf55b9bd5938b91802bdb3ac2323cba4639dc09adf6a26e60ae0535c3bb2e4ca51cb1f02a7137cfd098f36f5e660374d3c5ac5fba05915426df01ac3120b8a n107_4 s107_4 (by decide +kernel)
    clear s107_4
    have s107_2 : Nat.Prime n107_2 := Hex.ECPP.compact_sound n107_2 0x21c761813d770b3111fad8a6622826c9f40069bea49e37089be756c6c8fc81008bf88dc69bea3e68c2d21262d52cb7cd410b5fec27c0d4ea30047c094e3b62f4431f3e57e45732eb9426ea9e37afe19bea65de99582d481911a 0x926237e8a0cbdabcb8312d628df2c38f2663e7bc177c16333a995f7d73cbd358de216b7386bf7b9124a53aa8dc99d53f1eca81daf4c86a34fefd504ea97927a070a80129d72f3b4984a2da33357806be70417d32abc58399c85 0x11b4dff46a095477b5f7fdb867ce9da0d90d9db40546081a3b92b7580689692c96b2292a98de85caa39f31ec65b63c56c6409f193f9d0c3bb628867f777daecf29b6c787dad143288d22fd471b6cde4d72c34a54590c1628e580 n107_3 s107_3 (by decide +kernel)
    clear s107_3
    have s107_1 : Nat.Prime n107_1 := Hex.ECPP.compact_sound n107_1 0x15c0c948c4b6544ae3ee3506d939f54c98865b14918fbbbcd964ce083469a9c64bc43983754045cd06587ed164fd8895b78ae9cc1604a757012c08140a05b187e1b4cb2f984d914956fe946bba3822c6f1f5657af5f16e7cc36de4dbc 0xef3165eb3cfc1b6c6b022d469d00fff0335c4bf35a2b9941f3d903c2b920132d87c413913d57838a7e0770e8536cb99a138000ebd3c6e953e4517ffbe546cad7bc2e98e6142b2db1f957520ad9fbd508f4ebef9e962955348cabadb0 0x137b967449304268813efd4b3ca4c7d4f6c2a44b6aa04d24036c406f62a3e66cfb0f51bda8e9a8c16fc8d5dd55031b07841f0b1bf8f52d1e0393037ac19fdda2b485e8d131f5f18bfd72bbe9af9ad64ac732fadc912a7a23a869c8a98 n107_2 s107_2 (by decide +kernel)
    clear s107_2
    have s107_0 : Nat.Prime n107_0 := Hex.ECPP.compact_sound n107_0 0x0 0x7e3b67b398ceb4f9a91664b27e98f0490006ed81d6bf06f52e645bbe86b0533b0709b53ffe96ebe36145fd8083172916b94d3678d6d010b0c66b0bc1601f3ab1abbfce521a39d239a6756242bc6e7834d8868aa2f0e11c489ae5d5987c9e6 0x12da39188ab6c374463342fa9900660c88192334a569fefd5c85cb6dfb4dbce12a7a87eff8ba43cb47248358948d3e5f8e7f5e1350c3c8fe4b1058995f8c6ca3e8042d7c1fa5215177e41fa7229e89fa833955978fa6d571a48df78740a2de n107_1 s107_1 (by decide +kernel)
    clear s107_1
    exact PfA38771.pock_of 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724254897991513 110664280488 2 794 [(n107_0,1)] ⟨s107_0,trivial⟩ (by decide +kernel)
  have c108 : Nat.Prime 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150273732653 := by
    have s108_23 : Nat.Prime n108_23 := Hex.ECPP.compact_sound n108_23 0x603b2d15369e9eeb7674edc2a19052c552fe991 0xa424e8529215498b3e58c8f43484b2d96e248c 0x3806824c9473398a4981bb6b0c8fdc3a04cf610 0x6277fbad4dc9e3039714d7c4cd01f9 pc511278638782986107260857629843194361 (by decide +kernel)
    have s108_22 : Nat.Prime n108_22 := Hex.ECPP.compact_sound n108_22 0xc3b7244c89b40aca5a340b89f1e189e15bddaa1639ae 0xabb8c7166881c7aa9aa90f874bcd48e4dc580ba3b61a 0xba73d91f1cc1480cfadd8a94144052360878cdfef670 n108_23 s108_23 (by decide +kernel)
    clear s108_23
    have s108_21 : Nat.Prime n108_21 := Hex.ECPP.compact_sound n108_21 0x0 0x4a49f54a1b2b2c6ed0e9602af83b14fe17ab0ab3b0eaa949 0x3dc261b05d754598e7c8913076bce6fcd58d59140b39dca8 n108_22 s108_22 (by decide +kernel)
    clear s108_22
    have s108_20 : Nat.Prime n108_20 := Hex.ECPP.compact_sound n108_20 0x31903368a856fa20fe716d7dfc955e032eb7cafb626847f0077cb351 0x2a96f13539e1bb35ad80de6bef2ff689966cff2c0fe6683c776147cc 0x42a68b877959ec50ec746dcbfe0a5a512210d1db83020807e6388c1 n108_21 s108_21 (by decide +kernel)
    clear s108_21
    have s108_19 : Nat.Prime n108_19 := Hex.ECPP.compact_sound n108_19 0x715895371cdaa5af58f58b83cc73e29c4a128df015af0ed212fc35254429 0x70c04c4a8187aaf9eb53abfa7b6f3910a23ecb7b81fba5329c9631f04b50 0x30bd7034014ef00a23cf85867fa4524e777b49e12b8eb69f62bf8745b960 n108_20 s108_20 (by decide +kernel)
    clear s108_20
    have s108_18 : Nat.Prime n108_18 := Hex.ECPP.compact_sound n108_18 0x11563bd8f9d9f7b8adc7deac132844041c133b29334465bee220a4a796210dc7a03 0x5670346fe68f94aaa51db3593fd9a90620e493fabad481d21c777f55fcbfb7c619 0x6de68640dd008586ac72580da4034dce7d84d6886282e9acefcb9862b39bbe9ae8 n108_19 s108_19 (by decide +kernel)
    clear s108_19
    have s108_17 : Nat.Prime n108_17 := Hex.ECPP.compact_sound n108_17 0x2b3383209541e6b32b740df3a978ee6c357a1c2b4cb90258ae98a184054053464a620e5 0x5df08a0bf40ee041d6e7d5f3e4d8762b7cfeb0a355b95eaa6c0f0da343cebdaa898b8d 0x2b1e16469db58bf0171b9eb8934976f512410d05c605556ea0525809595d88f2bf6b0f7 n108_18 s108_18 (by decide +kernel)
    clear s108_18
    have s108_16 : Nat.Prime n108_16 := Hex.ECPP.compact_sound n108_16 0x1 0xa1b1d54e56ab9cb3906d893fcce66c23af821256c29179dfe3c1f741f5d7f09a1ff568d7 0x176cbd749576a2345b6847379a8bb5480fae0e5fabd2278dfe2753fdf5af4fc6b6a18381 n108_17 s108_17 (by decide +kernel)
    clear s108_17
    have s108_15 : Nat.Prime n108_15 := Hex.ECPP.compact_sound n108_15 0x0 0x7ed75af70d5f195e78494efa2cbf7941c429c0826ccaa5b8bde2c9aa7da743bce53cfca9 0x92d6151cc6dea1365cc7351dbe7801831ab09babcaf543d538aa3abc1be1894b6151a86f n108_16 s108_16 (by decide +kernel)
    clear s108_16
    have s108_14 : Nat.Prime n108_14 := Hex.ECPP.compact_sound n108_14 0x0 0x492be725ee965b5ccb64e03ac3e506df84cc3a27ab99b309cfdf93fbae6d0402b449d6df6 0x528bf2802dcd19ade8e5b0aacbb5f93f3da6c2eb8cb8336bbe9dd7e7a419c2e5bc137291c2 n108_15 s108_15 (by decide +kernel)
    clear s108_15
    have s108_13 : Nat.Prime n108_13 := Hex.ECPP.compact_sound n108_13 0x0 0xebbae6669d61b4bf116639a4675da8aea9ea8283fad8775b57028572445b58f1c12cccc5fe1b05 0x194fe64005d25a472c5d7b8344d12f97750831ce1e0697da724992be85aa46ad170bfecdd73227a n108_14 s108_14 (by decide +kernel)
    clear s108_14
    have s108_12 : Nat.Prime n108_12 := Hex.ECPP.compact_sound n108_12 0x2123514b63a7b3d2dcf523b75cbe59a4123d7160726e9309b8c497b4846297900e0c7cd54b3659c463502d 0x36cfedcee8712eab58cdff4ebb6f99a240331ec9b272b206c62fbf2c1ec913021394baf555e46613f8ce67 0x4c492af808b0355b83a232aee40d08ec88d69b92269c64a38c74c08e42967f30fb53172ec7a3c1f225372b n108_13 s108_13 (by decide +kernel)
    clear s108_13
    have s108_11 : Nat.Prime n108_11 := Hex.ECPP.compact_sound n108_11 0xdc3bff74dd9cda00000 0x2f89fcc50bb6ef57f1fb98986fac6a8f0190cb330a665a5f94dca086b67502e1a8eeca5248fd1dc4942194fb174366135bccc3b7052 0x73b172618324fcb4454f370d43f2c2cbadd329e844435335d9e142a5ce280a3bfcc3c4e446149b946111c1e194d4bd90311036c736 n108_12 s108_12 (by decide +kernel)
    clear s108_12
    have s108_10 : Nat.Prime n108_10 := Hex.ECPP.compact_sound n108_10 0x0 0x20aa20f99875ede2f95cca0ba3f84bcec5f38b8973ca0437fb80e70997d404483bf8077dc503538d96747879fc285171f464b86acc98172 0x4aa47b3a33c463d2d0a5f0672df8478c23c7fac098cec316685441a0a8a892c0b8f8b1ba0c031eeca98ecc7a01185e96cce87d4537e048 n108_11 s108_11 (by decide +kernel)
    clear s108_11
    have s108_9 : Nat.Prime n108_9 := Hex.ECPP.compact_sound n108_9 0xb3ba915a012d3ad0b2b2f918a2c24b527276d758f78064f7bfe684b1b2b16d25c6ca008dae6dce3d5926b9026dab7610853f587134185e6b19 0x1014cf07da1763cae77293f874143f186a9549bda0b04a78e36c9bcaecf6445c2556318409094e161ae7fb9ad22afd2df269fdabde305d5d635 0xcb22bcc4df958888238070dd0ab725bab508f94331dca3f4624c20254d8ee0eb18e8c91b731b5bde8c8f1b082b1ca901b92ccdabd7f343dedc n108_10 s108_10 (by decide +kernel)
    clear s108_10
    have s108_8 : Nat.Prime n108_8 := Hex.ECPP.compact_sound n108_8 0x13d873c92d352ae394f8d3df8d77ac805e98b7eef95a0cf62e8f598c036bb66e3f0c43d06872543352481035b5fdb7e206b64073a74d31de5b3da5d 0x1a874f7cc28b5dc641330f8ca76bf0623cd284bc0f720ba66e975ff086ddcb2fcb1fde8ee40753d9795337f8120ae5eb1fa0d4a458caa5784535e7 0x1ab8a74f9d3b2fb1b83d3916b4da60f29bec4231454cd17c3ff7375ec23066c6a459d708dd7b83a6f7bf51c1faa9dca73be349abac141e6faf0732a n108_9 s108_9 (by decide +kernel)
    clear s108_9
    have s108_7 : Nat.Prime n108_7 := Hex.ECPP.compact_sound n108_7 0x6811364b8d04f73f5223c82131cf1ef0cf671ec912d53ffa30d420c032b759cd9d6deedc4d70e46f80f34ca383b8bbc430fadaa106008a19007564fbfd4b9fe184f052c7da 0x6bd9ad2461bd333ce4a54c30f9b8835c9ebb0516e8370eae3a34f40a844e806f63fbc01b0e5449219725fbb19306e8de51cb0bb9131ed4e46a38aca07778aec9bc69e0a75b 0x1962e57be8c31823a0ced70ed6c326012cd17aee429ae0824628e4f3ba760176f53f74192e316daebcc3e75051b8cc462b991a6df2178292e673bb56f06b950e727fd61fcea n108_8 s108_8 (by decide +kernel)
    clear s108_8
    have s108_6 : Nat.Prime n108_6 := Hex.ECPP.compact_sound n108_6 0x4ec60f41801f29cf78e65c2ff3119e4b60e6d6493034aea03dc57c5a35567114896eab5d453284913a4845646bfc064e8ba6025e37c3cb5997b4c954b001cd1a15b2101ffc7db08c596defa 0x550e7cd656a61be8dc2ac124d55bc9967c773567e613bd31dde81dabebad7389fbf69e5d4834a5d4aece99b6c0ab52657c403db06ada6ca232975011291e57b227616def58014f75b145bbf 0x4caa92042ba6b397277d8b5bbf4d302aa19c99988ddfc9fffea49a55b966cd38ae4df0124a14cff9096b055d4f37fdb9872623aa17f8911e58d39a697663c45dd0518a1b4c16eb4ec4b70aa n108_7 s108_7 (by decide +kernel)
    clear s108_7
    have s108_5 : Nat.Prime n108_5 := Hex.ECPP.compact_sound n108_5 0x65865a3178e405474d6ee865ac5224766a87ced2ef7809612f79b7b30b6849fd6bf6852badd15972932b88c2bdf07642d67412dcd65084b17b0eade6882b4d5463dfb7a73f313da2aa92f23da72d 0x53a25eee05d10d71a56404f4304f1c5e74b07a4663fa855c1ad7eb75d0a19d332059b8ccf92c653f17e75aa522cdeca950a6bc585fd1bc61ff163da9266fa3a1796c2f4657aed57915a3d06ca03b 0x288f4741f01c5b110838bc842f21ab95735afa0f1b4a091e6f159e1d2c433f1cb800b4eb0faf91ed9e0173a68562952c708af6fcf0e063c86d91ad9005a7f2b9715d77c9615baa857346514135bf n108_6 s108_6 (by decide +kernel)
    clear s108_6
    have s108_4 : Nat.Prime n108_4 := Hex.ECPP.compact_sound n108_4 0x0 0xa6dd2fafd89f0b7ccc016fea09c4b20427a57172506f8fb56e470bc464bb2be0c8ccf830bfdd76a14f962f8284020fb53e09e31d5bc7490867f706342c13f8fbf6576f5b28de699eba2610cd2722f0a9 0x4324e29e1f7c6d621a4383bd0635d4c9ee183b96d28843ffc866a9a8da12858cf1586159f52d24f2f529c3085fa823250d77d0c12c3760e52bcb8ca8a4a8ea6e9391ec2d0072962771d67f0f5f0915eb3 n108_5 s108_5 (by decide +kernel)
    clear s108_5
    have s108_3 : Nat.Prime n108_3 := Hex.ECPP.compact_sound n108_3 0xce2946315a92ce2f9aa852031f6f7c3287448a0211c652f2b2740b463a94fd4693d8c09a8f10bc6d2aca27518ae131d1659ec61c14f57f43cb28a70672ecb50eba3631c4d7c65f3cce2c1bbdf152ef818cd83f344136b 0x6c75bf485bcfed434ba3be5b1a93c22d03e3777f593750cf1fcdbd2de669d48bdcf9a8924a219c031a8b0830067c9cf2c6c46265c6959d912e1135ca6a874b8f900a9348500ea8c449ae088555299e963e1985455ead9 0x73f223a057ac9bf346e45641d6f0c00f4910bc3d30f4142a4135bc4734aa4fefc5a398ffde01070962b4b31f9cbec400acff140afe4d8352d64aa1c67497bb63a40955f677a7604b7193302fdd5e871473e57af5aeec4 n108_4 s108_4 (by decide +kernel)
    clear s108_4
    have s108_2 : Nat.Prime n108_2 := Hex.ECPP.compact_sound n108_2 0x152719d378dc1ca0ef36d05746ca2389426b15e5d9ebd6f2f09477a6b714807f706e8edb810347c6e8c23e4bf32d7b1d30ec21b4917b01a91051bd28e323163e52b759001a3b93e4fc3c302ec07f81fe8efbf641cd351bcbd400 0xa72cf647aed6edcd8d19408f11d95899c7c1b84804f11c2718717ff45fda8326086e8abfd8484c66895b16996bf57da126e7642957f303a8bb8344b13f7d43b4f7c00b9d3d4bc277221a1aaf09d42c08d9043eac4c8bd9cd1dd 0x3a56d3703a45804c73d4193b517f128dbedbdd8bddcacfb8665d43124b345e1632b62e5449644fca228dd783acc552ca85660f1c4daff2d42f1ff987acab2223c78ff3f59ec44357921ca6e2162d4369ecca182e384108910f1 n108_3 s108_3 (by decide +kernel)
    clear s108_3
    have s108_1 : Nat.Prime n108_1 := Hex.ECPP.compact_sound n108_1 0xa97a12f1aa13fce5f15fcf1f4d2d61115263d4f332546e19234d14b4876fda56e789cc72cd9b6e0de6630e2e05fa1eb3a8db30936a345cc3d047c78155fd0fe2924cd367376b1c1b35ecf77379271789e78738a582092bbdc87c2e 0x5ca5b67218e021ce287c209ef33b4b3b267251de665fd92195d6e6df9c9706329f20db3ff71b7ea96e8aa21b128f4ea1a542e99f27a924a075c0b6f25203beb9a5656c205f2b0cc1fd44d6e9e1b48d73bfc489a6fec11caa613eac 0x6b17fc395458a8deae447616a8576390260002d2acfb849db64a47c5106518e0893b9187001abaae46c03c4b9b8018af148f7f4e4a410328f27f5aaf1c41498e31d4390d3bbfc756ccd7c8806ed97b988c476db332c1e95074a361 n108_2 s108_2 (by decide +kernel)
    clear s108_2
    have s108_0 : Nat.Prime n108_0 := Hex.ECPP.compact_sound n108_0 0x13bdee738257ba63c45ff4316cd6d4a9bbf9addb3877329ae2a2231e827222254ac509bdc866f174e27f5def4c84b70a267363e231fd8821a8ce93fd5d554abf418bb03e70b617d01b8b07d30702e8a478d86dbe93b35919239598dd5cea615b394 0x127320c7685dcf843e6c0c4edde9e1dac92add547768439d39ae8e4a04866e5a4966bac90dd191d00d13ee474b1c4d3274afd300c2f51e1c2310c482b0d23f5a5f2eb60af9909ff2a911dd5fb52b6ca94ac58e147d92cc2e874ff3ed0d5577fc885 0x127682fc824d479b537eccb5fe4434662fa2e528ab9919b59415e515e0473b2bd9451cff91cb330900c3ea8f37dc0b05ee13917b992058525934e3c6b6e2dbf1f42164ad4bcbab50e1f628ce9e7ef4a1c25a9b4424ffaa87f0c72cf4508113b932a n108_1 s108_1 (by decide +kernel)
    clear s108_1
    exact PfA38771.pock_of 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150273732653 107552564 2 803 [(n108_0,1)] ⟨s108_0,trivial⟩ (by decide +kernel)
  have c109 : Nat.Prime 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004912425931 := by
    have s109_29 : Nat.Prime n109_29 := Hex.ECPP.compact_sound n109_29 0x0 0x2d7c4fb45f41a35ca75a54892ed7513bdfd1b 0x398048eb869c6908d82da8f226eb750e922d4 0x84e38158be1d3796e7a13528d3ed pc2695302891422286173162972845233133 (by decide +kernel)
    have s109_28 : Nat.Prime n109_28 := Hex.ECPP.compact_sound n109_28 0x0 0x2dc561be666a8ed0d0562b6d2d1ffbe4d9837ccf62 0x3fa3d91a8f7c468b72967a035577cb46f4e7ce2632 n109_29 s109_29 (by decide +kernel)
    clear s109_29
    have s109_27 : Nat.Prime n109_27 := Hex.ECPP.compact_sound n109_27 0x179b929225fee9905720c3ff1b9e11a7534844df54930f 0x5b01f6610313dfed3072d4a52fbe791e3530ff080ef5c 0x117ab2e303d27962f6065197cd95b68310cb6f55dfe037 n109_28 s109_28 (by decide +kernel)
    clear s109_28
    have s109_26 : Nat.Prime n109_26 := Hex.ECPP.compact_sound n109_26 0x38a6e0969f15dbd533e5fb36ab9295fed7697ee0ef8a8a5d2d 0x1e6eb1828c0bb52b905cdff94597a3d32b436577b9f68462ab 0x32c0b4a4c46231145a870677f74a1ac522056ba179850ecf31 n109_27 s109_27 (by decide +kernel)
    clear s109_27
    have s109_25 : Nat.Prime n109_25 := Hex.ECPP.compact_sound n109_25 0x69d0792e5377ac9eb6e69bf4c08889af3990fcfb582436dba0a711f 0x2f7e7fe842c39d79e0883518fff49a59ad9951190535de05e9863b0 0xc51ce78f24e2e3e5b684f1fc5a8144afee137789df1a1e0173fe022 n109_26 s109_26 (by decide +kernel)
    clear s109_26
    have s109_24 : Nat.Prime n109_24 := Hex.ECPP.compact_sound n109_24 0x3e6daa237d34f085a9c8e140edf3f863891d40272325a2a07569e5f0b906 0x9afbef9b263a32b7a3d9a95e4ddc05593bde9fd374d5321bd3bb7b696f29 0x8ab5590344e81f6bcf0bec022dcbb09157c4f9a741ff2d84db53a153deab n109_25 s109_25 (by decide +kernel)
    clear s109_25
    have s109_23 : Nat.Prime n109_23 := Hex.ECPP.compact_sound n109_23 0x788ef4449fe56c6ca8d54a75cdc89f8cb53a0359fbf23525191cfe7685069eeeb 0x7656358fb74de978752ec40cd969f6c059ea112e15c9bb14d9d007f358c02ad15 0x275c9a56ca856f3ffed5fc587d562d09efcbfcdb145feee09d3405990776bd1ef n109_24 s109_24 (by decide +kernel)
    clear s109_24
    have s109_22 : Nat.Prime n109_22 := Hex.ECPP.compact_sound n109_22 0x36f0370f8dc091824b5c41685e67b35a25b9509275fba843a409a9be92445ed24d71401838a859b4c9a428 0x1ed5c66b0a4b674f108c47d4688aef37d85b38118bd09b718c15887eeafccba2eafaaba4a25663d29023fa 0xce25a5a14c50438942e6c323b6dc28d17a18d622f7ed3621308dc38613134bf4e0cc9d95c15f30335c335 n109_23 s109_23 (by decide +kernel)
    clear s109_23
    have s109_21 : Nat.Prime n109_21 := Hex.ECPP.compact_sound n109_21 0x1 0x48b872d821fc62aaf48e78f42fc4c1f77401d6209ba67cd9eee2cf584fd2d381b3ad9ed8b433069a24390ba 0xf61f1aa185582f059599b825049708ef1b60cbd06776ecf3d1e92f1da04a3519702fe2334e58200845d6d4 n109_22 s109_22 (by decide +kernel)
    clear s109_22
    have s109_20 : Nat.Prime n109_20 := Hex.ECPP.compact_sound n109_20 0x0 0x73cd0f5718d1002203c7aad726b308545089fdf91c2a0f41d350c6a9823eda8012d984e40ebf5a76cbb5165f39f8 0x40062ae6285dde23629e98f65529fcca8a9ac97cb0353b2874a8b1488626052039a1a22439a2e3cf00de0bb8e491 n109_21 s109_21 (by decide +kernel)
    clear s109_21
    have s109_19 : Nat.Prime n109_19 := Hex.ECPP.compact_sound n109_19 0x5a10e38183aac7848044353c0ebb974ffc60412ea8fc59e6b52e2b565b9f3bc64da59107ea4e4796397587c962698d2a68 0x16f26efeb9ea29f6b082ba40f5a2844d2881da4b0a5272b57fc15a391dd7febad1d41c65cd6da07742291c5d5bebed3d48 0x3dbec5adb98cd15f619d4460d3100eab8658ee95092a3637ff088ac6b960deee8e3ebaa154cc425a4f8c30fdface867158 n109_20 s109_20 (by decide +kernel)
    clear s109_20
    have s109_18 : Nat.Prime n109_18 := Hex.ECPP.compact_sound n109_18 0x1a4df43f29deaba117fd65b27fb5363285d74b58f9f5a2a4528183d2c617f2ff40634e26c608880731993e9f04fc453366993673 0x2263542de92bebd848bf8fc5de409ce08ddf668600a2f90ac3a44d56de7d9c09b51bb96cacd2cee4d9512aad84aa6604198cdbe 0x12b24a16e2099e1d9ff5175291e34e0dfd4394ff09e1f4d316ff9bb0091c8c2e2fed6c519a68699fd83806e9f22e92088abb745 n109_19 s109_19 (by decide +kernel)
    clear s109_19
    have s109_17 : Nat.Prime n109_17 := Hex.ECPP.compact_sound n109_17 0x0 0x33de8676a3f0c459b7fe251b7411711aee2f887ded04a3f1e23170f909048a3028ce282597fceef93c3342a9fa54f5ae949e63cead33f5cf6ce5 0x2eec540549a4e56cfa22850ff57ae264b525cc21241867f92e9cfe4e310c42106b78f176cba51ff67102bf57e03dd8884c32b1d1bd14885cace2 n109_18 s109_18 (by decide +kernel)
    clear s109_18
    have s109_16 : Nat.Prime n109_16 := Hex.ECPP.compact_sound n109_16 0x1 0x21f36959b0a44b24076be5e75eadac72ffac2ab40196652aadaeab553c8d09f6627cfeb301e0f4b83f00be7de58ca4d89efa3d72b2a96f8b5cd6caba 0xd120818b49df1a22dea9a84561dc5260aa776ce6c6f208e96b200b78b1377f5acbace2a09e02436adc5ab465a370822798a19afb3046d5b1e67d354 n109_17 s109_17 (by decide +kernel)
    clear s109_17
    have s109_15 : Nat.Prime n109_15 := Hex.ECPP.compact_sound n109_15 0x3bd0f81020ce6e8d462dc62e6b507a99c3c4024c52f0b2a37921dc8527bd1f2c6c7b686023d7b8fd7566eed372a1fbc34bd4f6764a3fe0ea228d1a2c3 0x246e54e27d1daed754964e9361b16ff48f6f691bb3646eb64f91ab79f72e78f4a0e54683773f65266efc79f4848fd611cd2bb36f5fa0f2d816f543435 0x37fbe9e56a773b557a5ba14265aa609cd16952548772ef945d672476fe77ff7457cea8a886a647f44e1915f455ebaebd0d3f121cf7b5103c82b2425d3 n109_16 s109_16 (by decide +kernel)
    clear s109_16
    have s109_14 : Nat.Prime n109_14 := Hex.ECPP.compact_sound n109_14 0x68fc50fb4c8734f9e5e25d07c9c597fa1cd77148222b630b6fceffc7e2bf5d5092ad4f4630d8572fbe59b354e48aaaa3d15b937c925d73da2193d3b8 0xa933941a73ad1cfe747822c2682e4d9f94483c34ade80cd9fb7d4c4d8bacbc7c06c0515c77799d89e0371d38c4328725c847dc4352379a7ad339e3744 0x87b7544224fe72111934d1b55dcab63629f7d65b655338e3111f7a87ed455f2815fb811445841ea323e36b0a5f452e1d5764948858b2dad9a74ec9c8e n109_15 s109_15 (by decide +kernel)
    clear s109_15
    have s109_13 : Nat.Prime n109_13 := Hex.ECPP.compact_sound n109_13 0x1a95f8c0eb14c012ba59083d51a25cfda78a76257c3d0ae5b82e94cb0e917ef7a69b6852bb829b9688760719cb34b6de16042d57dd2bc250174d25a0415674 0x1749c0ff914dc8aa3f6560aaefcb1113ecbec9a1fa26871c316d4f43983e5ef993fd938a9814706367311fa0452ae499630a44b65af57e4c4340ce77c5b31 0x3aa0d4b3075d2f506453ac2e619b1ca24956ea1108fa71ff09d0f13ea3a7c58e280c5774b37a210b05a14878c1343560831e316cee1a90ebb569d92fb064c n109_14 s109_14 (by decide +kernel)
    clear s109_14
    have s109_12 : Nat.Prime n109_12 := Hex.ECPP.compact_sound n109_12 0x3095de55d5bf0672d10ebfbafde51714c81b2015a19bed77320a80cddd30905182b00545150e4d7ab74689711f4edf6a80e65df0c30a51e3d55ddc76800979af696c 0x1630a5a52f86011ee4b530b9c09a7a36a5f2c9b9f83e55075edd2bdc0843a9b0ef4ef18cc4bfcf761529666268e0e21286b0507b03bce34fe00311299a44ecc79b101 0x2d534e5bd1378b8e21be19ec1123cceff92713bc48eef6896bd540c36c3e68c33907b334801e0ae4ba02d2257a5e13b48e9b56e9de2f0dfe233c5b66f95a3b2c174f n109_13 s109_13 (by decide +kernel)
    clear s109_13
    have s109_11 : Nat.Prime n109_11 := Hex.ECPP.compact_sound n109_11 0x4991c46808e9a2eb653b7206ca8084ebcdb7bc7b240ceb718be70852471888e3d57e458d76f8d3087a9f8e7116465475f7871f1478f7190fc190e1eac09c47bf33d4561 0x1310fc805ed6d042d0809cdbe5ab962fc6d3704c08c28fa4abea3d32e573474a2551c9a51df47ac39b64f995be4fd395676a242475980faff7abb8006f878fc72df2ca9 0x8da559638aa986db2227b8eae64ec9ea77b61278064490d33339772cfe9cf37260ce480b98d6827517aad67c3cf350fe1139b306a832a92b0fbfad73d71bc38ce26bd2 n109_12 s109_12 (by decide +kernel)
    clear s109_12
    have s109_10 : Nat.Prime n109_10 := Hex.ECPP.compact_sound n109_10 0x8271f7ce7ed0d55738a8c748680568ab339100c67a53d359ee7f10694ea7abb07e8d8d1f8a3d58b8ef5f81bd3230234ae1f08071565154426409c6a18823859308f41ab7a09 0x1d63333db84d6881d1b988511228100d5360081425df438c935ee1e509e5f0f53272d5c9ce1e2fb96ba8d9ece609b7df8d44b0af31114d95cbce111ab222b7ba6d2dd77b5d94 0xfd3493fe600449855960e59b927aa57e20a0721f7043f67dd90897c848daadbee18d30b2c0666d4712dee7f9416fbba0b83d10054610bed9c28bd4441e67b884a05aa5e5b53 n109_11 s109_11 (by decide +kernel)
    clear s109_11
    have s109_9 : Nat.Prime n109_9 := Hex.ECPP.compact_sound n109_9 0x134660fdfd223b04b8acc6288119ddfa7b1b05abc97eae23ee5b72966799bdb75379a0d7f6e851f88a5911613a495fdf5f1d733abc44bfd950fba56557dca9fad94a8e57ee485822cc 0x4ae26c5bafa43842fc68c6463a9feb0a8e3fee8c6f23045b5df18147b168640dc9fee833ec81ea4827cddd819c8524d428f2483bfc84ab4495515a184edd0589db5abe259a9d850f7 0xb84a6338324878f0fa6bd7b6b1995455a87bed8309e646c3a8d5c32f55b6c8c7589d32a3f780b723bd8737408ed6eae7174b16ba720efca2ea18fa8f5b6fa397870722ef3ad9a922e n109_10 s109_10 (by decide +kernel)
    clear s109_10
    have s109_8 : Nat.Prime n109_8 := Hex.ECPP.compact_sound n109_8 0x0 0x7e3788c082e388534841bb337837e06c794c9f5543a435d3359cfb691ad09a5fdf81d9dd481264340b05271e1bbb1ba0b7d9ef33d7fc3fd35720d7c7f3588596b4e869be7f99150a561c82 0xe848ccdb68b4f31afac9f8d40c2ceaa2a87491ce20a5b2c785638b19a3ef0cfc5c52d78975d0cf1a55c1f3d37cab617b9cafce3bc64997f10be416bfd82a62ae2eae2265701fb5f10b716e n109_9 s109_9 (by decide +kernel)
    clear s109_9
    have s109_7 : Nat.Prime n109_7 := Hex.ECPP.compact_sound n109_7 0x1e53fa75fde065632729d63b1fa42eeff2b7c7fd817b10973e828ee21539abf52eba915aa0f127015716d0e4486562e56988c680f8776056782ca2db1960749dac46fef5a8ac9da6a2089a7026ae18 0x1b6606d90464bb09fbe6387d496e5f8407f15d0c7a42d4abdf09c9bb0927e8444e4abc2b36d042548f1e736b8b934109e6ee64915144ffb9a1cc02e4f087b10038d92367bf1a1b3d9f08730ed0a3af 0x1ca77c6fb0419416b764bd98ec953e5d17ea46f37b8629a8a316630392011b8d9792075d8e61f62de44df3e353da24a9e5c17e35521d4b03e7d6cc75f5a552602ede8abd8755be8673ed7987855eff n109_8 s109_8 (by decide +kernel)
    clear s109_8
    have s109_6 : Nat.Prime n109_6 := Hex.ECPP.compact_sound n109_6 0xbf3328a2f462d621898e2ed58832a19b1b1890045ce083b31daaf8454f1b74ea960614f55410ff6799add1c1f4fde8cc616a3a8aad8dd0c890b823af2f612a2ca0d8df9c8458e3e6a7affbeff9b80eaa20 0x4ce6e203678b361f146ed8741ab1164dc75fae874c80467a1f856568eb270324880da36d763be1f331793b1de878e6aa81502097e2c4f6b4f518a9caf9849de11ee063c4948b517c2b3314d222bf7f7e55 0xeb4cd800bddce3db17515ab5f3f60a89672bb27fbad023746c5b614c2adec635e023d13d7ecec32458fa288379a438fe1abb869921e0f79c7019b114d7c61d8855a3349f09d62e969acfc0c63d437d044f n109_7 s109_7 (by decide +kernel)
    clear s109_7
    have s109_5 : Nat.Prime n109_5 := Hex.ECPP.compact_sound n109_5 0xef7047869d0684784cecc82aaebdbefa52b153a2b30f761c79dcc192f0ba96378ab70948a8d0e0f11c7d0156aced52736436038e19ad3ff7b7281932c3f9453bf04fc4f4394a3e112e9b90871fe0e595f0e0a 0x2bfdeda7ffa1fc99d2316dcdc0415f3468fa25bee2251dc76b56430c56de5e804609002da9fff3d9b6f1e09c3aac28bd29b842067a8bc0c1bc3d621052842bd1f9b4ce888f8db6e749426bf03cb2b51e497c5 0xc57baf13c7d53b4267582fa3d95a58779947c9bb5970a6a16b48598492455f4b212a5f3e2a6cadcf98cfa0afb7b44eb36523c2412793acb34ebbb30324a50b75462aaa14c7a81b8aa06408e5dea4d84203579 n109_6 s109_6 (by decide +kernel)
    clear s109_6
    have s109_4 : Nat.Prime n109_4 := Hex.ECPP.compact_sound n109_4 0x3273d9aa955730224901835e0d94dc8b6149b6100f82dd9420c055a54ca31a072f2e48e867401c69551e4f586f1929b24646e5545cfe223bd6bd067ce88ba6e170a59798d57f059d65c2b06669ffc158fee0ec55a944110 0x1b655069b114cd9d39eea60d36e2e7a5de1342c0dadbbb6deb310ce106348327dc74221223f3f6e65abd8b927b44aafdc68adb0f6e6f52b8b0fcd8a24862a78b8d9e20e8fbcb78f7becc996cde39347fe3f032da045ce3e 0x2220acc6b496b5bf2416ce188f894290902f6d480f6395dd28b706bc258583b3e17b74c111e56e6e6fdf9f97fd201e9457da797b316274aff3b543b91e4d265daa59612486e6cd7f197df9d6691ed6d9ff994baffdafe40 n109_5 s109_5 (by decide +kernel)
    clear s109_5
    have s109_3 : Nat.Prime n109_3 := Hex.ECPP.compact_sound n109_3 0x554a5997c99e4cf57a09bd569531c090d16c5ba0ecdbc45168961153762f9c7e4f55c3b9c5ee4ae99159d120c7fe23e1e8be1e087de5dfdc5f03a870660726d0e851088bbab7d573cb107626d6f234bba6a144d8cb689758c4a 0x4f1929015a81131a75a1c4f7fe69600bfc2297c4b18fb80d77a8aecfe7944289b104be2f93d6c0a27f792dcd06bc3a232c0d3c10c058555409efd9bddd33fb2aa9701702e2c2e184862eb2fbab5ba16af599efae3b2fa3ff782 0x94833b88946163a35b4c110a0f8f2375591c429edc35ca2667dee58713bfdad4c3f32746b3a209ae0c4aa00b7ac1d92d0bce92565112e70895ed191be5c51b5fea3cf7bcf47161313b17213ef172a5c5c9b5c34175ed1e6e62e n109_4 s109_4 (by decide +kernel)
    clear s109_4
    have s109_2 : Nat.Prime n109_2 := Hex.ECPP.compact_sound n109_2 0x12a8fa58ebea36dfe92bea6b8152f930706cdd111f3f3fea3f5181203da389ac2ad71f9ebe33429ac8a9e287ffef74d2806674b79df3992151c78cf1e915f06844dcc968344e0e0d9444858fb877944db314f2bc3df3f893bf27ffe844e855e8 0xfae5f4a5132e4031aafba5be919515477ad5392b4c11ac28fd9f191a5983b48ff051e22ead895c6c71d1447d43ff968dd453be867f4290dd76365a53567c37d0f5ab811635c80b8cf2ed2754426ffb587e74d9416a8a973498ba7f4b3022925 0xfa086b2e3a183c764ed6787d38f20d660129ce05548bc0f6ea3173c15701e64621e4978c246e948e58d405d2e306efe05c0b640efd3ed1860bae131871f9083df55828fc3792aca14e4c12f76773357ab56ce57530a1021585b4ef8a686d6f1 n109_3 s109_3 (by decide +kernel)
    clear s109_3
    have s109_1 : Nat.Prime n109_1 := Hex.ECPP.compact_sound n109_1 0xd1acebc021b21285860f199adf2841b51054f977b763b10035aa27f3bf96abce92184d18a0fb1af859677d89764998d81ad7eb2c0b0739cf5e7025d955c5d106972aba7271b2fa0090d887d61ce8df3c16a3399a94de95f3127e620644f5091c2 0x1ae6954358cd2238fa5a6ee987ff1b5ebdcf584656a4cc7381e92414286e38f2390f270b4a8c0cc17992690e28c49a8c63c10a5caae6c6c04d9c77ed8e256789d136bc2d010a7d105878fd2429180540e94f66c4f34cb491716abcf1f85ae3e8cb2 0x4162315410bc783d4f63fd284cf77ceb61e262bee37c30eeb31df6d2beac762ccb40bfac720adc7faf0a25a80ff91d8f9c9a5b3b805cf678e24da5705936b6ab1406a0524b090061dcffc7a172a4df9f7c292627a4145310e330f5135eef292c736 n109_2 s109_2 (by decide +kernel)
    clear s109_2
    have s109_0 : Nat.Prime n109_0 := Hex.ECPP.compact_sound n109_0 0x157bf305a509b503a483aae85b7608da4c03b6b545ee41559b8950ee720d28cf9b79932dc2fe2ae94b9039b3bcd99b22c0371c56649dc97789796b6b3c9466bd2e15a4282a921d556a87da08f20c57cf799a0247812b8f7c74d67feb6b86d0d9e4df7d 0x146e4db24535aceca9045aae1ff99b41d2a54b9c6a536b4974db854103376ebc1d02e9e4daea5cc7ef9a44f01f358ba5e01dda5d00d98c8f753ee6c182611381da380d422b1de78bf6c804045963fee35e732252f4cc19902ffa90bb1660e85b735aac 0xa399ee28e89df9cc895d5589290f1abb9a31e5bb3d31e499f4eab8deffa713d26ca321837b21efbe79c241dda397621dfb1b096b750cccaf497d2dac4edb6f32bacdd54f948c7437c3f4da6be2bb4530fbf33ec8536d90a50d1ab5c81a1a8a9650030 n109_1 s109_1 (by decide +kernel)
    clear s109_1
    exact PfA38771.pock_of 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004912425931 14453010 2 813 [(n109_0,1)] ⟨s109_0,trivial⟩ (by decide +kernel)
  have c110 : Nat.Prime 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942330253169 := by
    have s110_26 : Nat.Prime n110_26 := Hex.ECPP.compact_sound n110_26 0x0 0x348d0102ffc358f77e93dfab368bc99c31f 0xeeaf4e42b14161ce006cdedce4c0c96a3c 0x4384aad39cd9347b7a32f740ba5d74b pc5609195229889569893816663090210920267 (by decide +kernel)
    have s110_25 : Nat.Prime n110_25 := Hex.ECPP.compact_sound n110_25 0x0 0x5d1b9b128d3dd3cec130262e3c65802ed7d5bb7bb6f27c 0xc5304ace717ea1d5d15dcd58eaf612ab5392ef9f7074a n110_26 s110_26 (by decide +kernel)
    clear s110_26
    have s110_24 : Nat.Prime n110_24 := Hex.ECPP.compact_sound n110_24 0x26883581f9dee1f38b217d419e65dcb8090dafa1e807b0be7f2bfee3 0x1a42d07685b586256c8ff633b1d452022503fe476ec3fc71980c46 0x7bb31e1a0f9fa2d8e35d7577b68a3e20b7c37b9e935c930689bd7a4 n110_25 s110_25 (by decide +kernel)
    clear s110_25
    have s110_23 : Nat.Prime n110_23 := Hex.ECPP.compact_sound n110_23 0x0 0x17ea84e6bdbef709b7cfd8e8463fb36a98753c56280793351d044a178d1 0xc475e88c0d47826c7d41e174d021ab5d88d7a6b98519fa22ae4ed0da162 n110_24 s110_24 (by decide +kernel)
    clear s110_24
    have s110_22 : Nat.Prime n110_22 := Hex.ECPP.compact_sound n110_22 0x0 0xc4850d7c0ce793515fe8b5d7ee340c6643840a4b32a0ac4340160c21a97f49fcbe 0x2d00e46a8f7b775c5597ed712e85d79249d0c471a66cc93175298aaf52bd4f2bc92 n110_23 s110_23 (by decide +kernel)
    clear s110_23
    have s110_21 : Nat.Prime n110_21 := Hex.ECPP.compact_sound n110_21 0x2e3721ad80553ccc1cb2e904cbf68cc5a9c21575ad302fe8c705cadb04f079a6327 0x22041fbf7c7cfa7418a296d0e53cbfc5ee2108523dc91cd8a511621bc6797d30526 0x83e3786e6e85c1e1da282659c1c30a71d1ac2dd8dfa7c9284a8ab5c4381b182bd27 n110_22 s110_22 (by decide +kernel)
    clear s110_22
    have s110_20 : Nat.Prime n110_20 := Hex.ECPP.compact_sound n110_20 0x27d2ed3be31ec39a722bbf3d000000 0x2185b6c9f0cf205b7ddd1dac4e7d0aecce3cdfa2c98fd2ca77e0b7ef0186db765efd78f2d 0x3c824f36d7e881c94b9dfb3d6fbe6eb456d45cf17efc46802cb1fec3ca4eb3026aea35370 n110_21 s110_21 (by decide +kernel)
    clear s110_21
    have s110_19 : Nat.Prime n110_19 := Hex.ECPP.compact_sound n110_19 0x0 0x123a8aba69470f2e4e961ffb044d58bb4725dd5d98886bc7518b928f07dbabb60e84ec976 0x29a408c565ef73809dac7b4600455e0297388fb3e14f51894adb23f97e60be1ccee20fd6d8 n110_20 s110_20 (by decide +kernel)
    clear s110_20
    have s110_18 : Nat.Prime n110_18 := Hex.ECPP.compact_sound n110_18 0x0 0x32b06354f45b89f64bd2775ee8fe182441a8c97bfff043924b2cd705676587b0f865ac4d85d6580c 0x86efd032949cb2bea986781582f835759c8a052c329ed97ca577944e0d51888c8023d70d3e18bf n110_19 s110_19 (by decide +kernel)
    clear s110_19
    have s110_17 : Nat.Prime n110_17 := Hex.ECPP.compact_sound n110_17 0x59bbc817cddd82ca9bf32d352018a89a0c15c634ec18f754d87ecef56719974560af802a296273cd4 0x3cc45851d2e9edbc25d181d7c7c51f27b5d7bbdbaa43246b6a84ac15f16dce1606a63cf38db8331d4 0x2403d364836ce553aa1d97996dc52ed34f95e4f3fcd6091116b077d26bc5e80769268ba75560725e1 n110_18 s110_18 (by decide +kernel)
    clear s110_18
    have s110_16 : Nat.Prime n110_16 := Hex.ECPP.compact_sound n110_16 0x5173156ed83152f72743af8759c4a1bf139f8b813ee205fcc433b89daf18993edf8ac65b503a63abfdb111 0x3ebb207bc918c9931ee2229e62e070ab3473356b9301667322c4daa3f7e0dac0320a8b685b00fb896afda2 0x1b14299b1f6df9897e8d05d456f82be3b0953834b9f81b6170560ad38f92e843c0e14f427fab9ff68774e4 n110_17 s110_17 (by decide +kernel)
    clear s110_17
    have s110_15 : Nat.Prime n110_15 := Hex.ECPP.compact_sound n110_15 0x60bb5e446d6b8abcc34b5da3b2f06b4940e5129c1381736e74d35f6dc8b95eb3e7a331baff47fa930cf16b29e61a824 0x366758c847641839409d6d9469618f0dc8b55052c0f45281348a345386f6d8b18d1582cd89b5db0462869de18601239 0x591a42f41613d9a70f1fe8f1a6b1da689a96ab148884fe87c2aee42fa4e6b50e2ed55a876b7012a82d05fe673cb3173 n110_16 s110_16 (by decide +kernel)
    clear s110_16
    have s110_14 : Nat.Prime n110_14 := Hex.ECPP.compact_sound n110_14 0x0 0x1947566c54d8b5328add6218997c5ed50540dbd90afc6669759ded5aa46af62c22ad31249c7f3200f209583b86ca36200d659b 0x1ff195232cf1773f52540b58a1c5b71e2845b0e988e3b7079d405d707c94ac2091e6377d5622bbcd5885c26ae3141880bf9bfb8 n110_15 s110_15 (by decide +kernel)
    clear s110_15
    have s110_13 : Nat.Prime n110_13 := Hex.ECPP.compact_sound n110_13 0x0 0x28c4d43195a25c009d4a0039399234412274c506624fad32e34401e28c843647650a0e9c33735cd0f5aca45fcf0c8595ca700d97eae2d 0x801312c01c2ad06a926c6721165a453fa3b3c633570ad2139bc26cd456dc55bdb4c6de047847ae1ad7c637a126167e612c6e90252ce0 n110_14 s110_14 (by decide +kernel)
    clear s110_14
    have s110_12 : Nat.Prime n110_12 := Hex.ECPP.compact_sound n110_12 0x0 0x8a17b25b7ed9adcc27cb738dcd95208f8e2cac7717c0131f9b7bb57dc53c6d61de6324800ef3ea78dfa24f8b494db9602488666f3cdfa0cdeb4 0xa28a38df14fc6058247fe774ed4e39b75eb49def8fe854a862c2edcd4fcbf7f145b3d76100068630210f2bc270de3ae1427eb2607b59fcd87ba n110_13 s110_13 (by decide +kernel)
    clear s110_13
    have s110_11 : Nat.Prime n110_11 := Hex.ECPP.compact_sound n110_11 0x49cd300ffea48d6b4f092ec321da60a1215f8de8a036744804ee125cbb9001ec4deff7b10d852016f44ac105297f981b89dc4eecd8fa99401f8a25ffc14e033 0x169ac4bcc60f01ab649f57cb31a548546cbd70ac21e54201788c9849697171ec9affe34ee6c5f90add59d925a6d76fd71095bdeeb2860c1104ebc8c23579f5c 0x447438647c830414dad4e4bd2d7da3a425f2610531980f5fea95f04401d4ae90abef5227350ba892d88e3ec609ea45119f6c105769105635972a69865b81813 n110_12 s110_12 (by decide +kernel)
    clear s110_12
    have s110_10 : Nat.Prime n110_10 := Hex.ECPP.compact_sound n110_10 0x39dd503d3f6a6d2ada98e7e4b2c56bf758c8f3965f73b287db9cc5ff5bb78e1c44bd3911abdcb315747b0d339ef1aac1e9aa893178792dc74bf92c00462aa5f5db1be67 0x2db6e09f724c1b62b01bd61a6b2478a19e7a93ed7d357bad8a6249a014a499b840357cd1ed7df02291b8790ddfeb98f6ea2bc2f9618614c3157a5a17f38160e18a866e5 0x382fef3da277c308ba86a1480d7109fcd2b9a8fad32d4cc41672ac450f1dcb46402308699bb1c8e7359c2377c6be4bc19d5d6a784140a7ff371fdf6d07269fef91af857 n110_11 s110_11 (by decide +kernel)
    clear s110_11
    have s110_9 : Nat.Prime n110_9 := Hex.ECPP.compact_sound n110_9 0xe5b9771d55389807c08effeecb63fe419633081e395ca611b674df8c26a5013e1bc6bcb796237a6162b04a740019dce81d222910215233da6d097527c15c7f42a32ba86f072806b966e56ee6 0xc5846b010b4b968f1f7a020ecf4b3107e1a07b71ac8488475f272c298fe269ea89c27d4ba06f77b7cc36f1fc5d23f17a673f223707d70bb94f3c6c7189a8af61d9b4cc54620dd057b7e97bb8 0xf3dbe6871787667319bc654aed82a018f586551d714dd2462da9dc380a2d6114dfbddc700d8fb508279fab8fecbb275982d4d26e8d943d49f3d9261b66c3ab0399e6ae4043a0e3dfbb85e5f5 n110_10 s110_10 (by decide +kernel)
    clear s110_10
    have s110_8 : Nat.Prime n110_8 := Hex.ECPP.compact_sound n110_8 0x95c450727fa1cadf4be70994d857a7cd20e6478937bd944ecb65d36b3a30142814156a35f94c04048d14210d518da2313577c5281c1ab5f3d245c60abbe66a57a7b102f400c36d04bf1ccf023464 0xa4e7f15e134866b9ba8b63de9e2077360efae34c6810213d1be8f2fe95385abfcf71479353d08ef0701b440010c363648b4344cc0ee57fca1e3342c8d122147367a2e159c059023f00ac72badfe 0x2d73234e1d6b7ee67801203540971484bb1992a501f7a455e47cff28ed5fda010ae47db0c78424d5fe4c4524eea04f309647c8ba210b9a97cd0bac94ff33404677c566066ec57220506aef6026c n110_9 s110_9 (by decide +kernel)
    clear s110_9
    have s110_7 : Nat.Prime n110_7 := Hex.ECPP.compact_sound n110_7 0x1acc03ed9375b945dfd516b96d05b7302e8251d9d34409330932bbda6941c1cdf83ca73bf44856511048710c9d66ec33beaa3b023ce52ba8ef6940a5ac0c39a4608ec1cbd5faa26071a8c132e11d9b865cd7 0x1332af135051e39f4b691d8ff3f232633d690ec73df976ee5c71b217eaf9b65485724cb36f38d1b07aad274d8d0018674054d28ae24d2fac4badf3db00b74cb324267d3418675e8b7b11dfb95acfc3d54317 0x3a70b22493ccc89338dd4f69b7882548fa0a39edcdb20d93f75a1f742c6af572bfc871b418c571848e3730ab80be786543dc19fdba2e84b41b4b1b9f65ae4b3a0a6a0f57234bdf12c569fbbd9fbf55298a3 n110_8 s110_8 (by decide +kernel)
    clear s110_8
    have s110_6 : Nat.Prime n110_6 := Hex.ECPP.compact_sound n110_6 0x0 0xb710e853554c2b0a57b327db6ec05327da03fc0969e6cae7aec885a8bd4a6abad23088194d5cb44d81c3418f9f70a63918afcdb49e6a60dd0681dad1371962698416e2bc1270402c07a47c0bb1dbed6f7654 0x3b8debb141e3043b75cb703d4616cb0ea3cb0cf385d2378e89a168ecc8c0fc36394daa25bccd45d88a393fa3cd9703d4d0b738cd780caf6cb22968797ff480aa7d72e7de44584fa5a56c6a64a0486d68b370 n110_7 s110_7 (by decide +kernel)
    clear s110_7
    have s110_5 : Nat.Prime n110_5 := Hex.ECPP.compact_sound n110_5 0x0 0x3a2072768a77096005d3d7267f652c628187aa8c5874dd78bf4ffa42b228f1085efed929bfde68df5419f1f0034a2125c6308c433057607296fe5bd5798a7f577b7d091ac2229b88d523868bfe873e35c133a9fe017 0xcfe2ef1dd3f3c053ba3c2f15c8f26c51c01c158c8968825cadb0a30264332561a8643143efd1fff413531dc73f7d85403e2160622ff84b5341bdfcff181c28e166ab7c9a660defaac8715d4ebe6ba9ef3b74a51339 n110_6 s110_6 (by decide +kernel)
    clear s110_6
    have s110_4 : Nat.Prime n110_4 := Hex.ECPP.compact_sound n110_4 0x1ce671f70876310a68750165fbec2fbe00fbe1164d905ba00e67a9d35d2447454a55836f72fe242253fc3132a6590ec7e1d1aa28b9814f90143dc89cacd48ea302d2c1f99a5642b9b15068f2f334fb68d2bc3a68575f99e829358d 0x4407f014df64040ea76af72f6d1484ef3aa8c1baae4e72dfd27ebc0f079d16d926794208bff1c204e7c9209225a6925f218c9c2cbedc75d5d7cb9e288e760f1bd4df6fcbb60909b492e07a4f089c1b85f38f1fd98ea6bc725d7710 0x404e2d5968db19520568044809dc6a9e6feb298049b9b99a299eaaa70337fbdeb88b93a0bc7c332e8bf92010598adc9236aa4f40796da3d355b1c43c1f5a071faf1978231af65180163965e6dbec2604448901417405416a4730fe n110_5 s110_5 (by decide +kernel)
    clear s110_5
    have s110_3 : Nat.Prime n110_3 := Hex.ECPP.compact_sound n110_3 0x1244e45511142443d325ba5bb2d683f37f557e4df115e112c9233b1d17b93e30b4bc13149a7cc7122bb6136e3a1c3d18753cc01d5bfbe2d4bea2b0598089182cb2a9a77d502b9f6dbf84021f38c21367b27cdac473734f69751aa6dd0b 0x7735ad8173a856d8a1d5c2d740074c014202fd8f419814dad7888f98e71020abc6e3721eacc4bc87d670e581dad24c996fd1cfe0bcec4c6820314c1c1c129395dd86c6046bd9a76ed2d4788474796e4763a1ab83b84cce77ac5fb54347 0x6804043a3ac626b7622230abc95b131732a4aefd70419b28e5e6ac4850304f079a97556396e689d6ca0cb6237a62e0afe6a0185555d3e52bb206348e389d3967f3d38e548036b4932887852a658c10667638ab841c54ec9598556064ed n110_4 s110_4 (by decide +kernel)
    clear s110_4
    have s110_2 : Nat.Prime n110_2 := Hex.ECPP.compact_sound n110_2 0x69c47be6e868d9033c0339422bba1449450fe2dcab2c38fb2d2147aec06038c6032960693581926b5ff96502c0ba26296db9426f906950475165ad7e09881b77904eea91f485857d6856dc6edc7406cb3c821c2550ae9f2a98d54521ea7a 0x59170c98acf71e94259fb5aca02bafc4235ef839fdc1a3e2e4806194ac7445ac5c60bbfcb78094baa4f7990eb8a02627c15b5424e90679e97614dd1c3babc4a10edd89e8f8b408edf785b37dab64337a1ea153ac07a1252bef23267cd9ed 0xa0d20aec0d151f4b51489e64ebc8654d13bf99f5f2712fc8e05dbf490676769766148bed81c315f8aec9c6261bd45031432b6b7296f18ae1cec332ea2bcd40bd6669e36309112ce48cb733bfb041fdf4d6488c445918f5dc93f50bcf42f n110_3 s110_3 (by decide +kernel)
    clear s110_3
    have s110_1 : Nat.Prime n110_1 := Hex.ECPP.compact_sound n110_1 0xacd155971a3485ac3cabbfaadca7ab90de3c90d12ae8e73616e86d3eaa7da8bd5f365961de0ef81c6884e8418eba1d357e88e3fe0e976d21cbdbb89085a2f020b21e121c951528575797f7b4fc9cb54495bd347b89f291c1e6c7c4a48012228f 0x2a244a6c602724dd077b91a90420d7097aa665d1bde56f79cf1eba05da3e59f18b04cec00594393f63da1925b92d5624f1b256b91c5e6d137073b267dea2c893664bb615201d568f195a506648fbd47727db0266086340c43bf8715a4b450b7a 0x8cb4150a98cde8d075589b08fe89d644fad0c71e112324a7b2799d78f560ede112d8fdcd6880c4094aed61d2176f478bba97ce786782ab105a7303c9f998628e60e209a628957b28e66c64e7a1fcb5a84305f04d8907166e09d66cf179215bdf n110_2 s110_2 (by decide +kernel)
    clear s110_2
    have s110_0 : Nat.Prime n110_0 := Hex.ECPP.compact_sound n110_0 0xab719367a3e06316e6533c0075886768525bbbd6918cf1c2f9160c382e85688c15a68cb8b2b979fc2da7bf9bc5960b04c24572872c62a18d13658313df1e4c9b3514d2dba9d163f27df4a27b64f6222e30cbdac93aceb733186da38c7d0d74dcb26 0x5aca9e1bd35e99f00057a311de31ee156b1c805256300c57e599abcdf729793377a90cbd937c3e9e9f5260571c91e2e655c3b6172d5e5aeacd91939dcb70f4962d8303e4c840655454a58a830526ff0579e7f462fd9839c4913051c5f6392994111 0x6cb55aee02070b801217fa88675e9516511e150d2358d5806c017115a670f7345d54248d4a55c664f675f9b6ccfa50a7b2246dc4bbf637d41e2eb994fe2eb21883f8d4ca009fb28f6e0f333ab53037a44cd2d2d0db54168604caab2f32bf18be365 n110_1 s110_1 (by decide +kernel)
    clear s110_1
    exact PfA38771.pock_of 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942330253169 4458512886768 2 822 [(n110_0,1)] ⟨s110_0,trivial⟩ (by decide +kernel)
  have c111 : Nat.Prime 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986924436523 := by
    have s111_36 : Nat.Prime n111_36 := Hex.ECPP.compact_sound n111_36 0x0 0x303d0bbf473263b82f92c970d87fde7d3903 0x20fb81fae0e44ccf929f0318190e4b8e41fd 0x820816aa7dee097644dbe97947dd pc2637354088557123491148716087789533 (by decide +kernel)
    have s111_35 : Nat.Prime n111_35 := Hex.ECPP.compact_sound n111_35 0x0 0x5250d406fc87b9059d8a75afd7e77d1974abf1db1d380a27a 0x45212e42963da21a26015cf346ae9590272ae2376ac041366 n111_36 s111_36 (by decide +kernel)
    clear s111_36
    have s111_34 : Nat.Prime n111_34 := Hex.ECPP.compact_sound n111_34 0x0 0x46f50c4ebcc8dfffba5d64fe47c8bee77de64daa53cb8ef98d5 0x8e8334f10888a0ce89a893829b6cb6a2d844e8d3cd2b7245e88b n111_35 s111_35 (by decide +kernel)
    clear s111_35
    have s111_33 : Nat.Prime n111_33 := Hex.ECPP.compact_sound n111_33 0x1 0x2f2a48915090b9312ff7576772e4266beb45fbd9c311ba55da9247abece84 0x212c413f9bcc50d6ce31f2433f737d19f0abe029e60f0f1518cffb0e11ba9 n111_34 s111_34 (by decide +kernel)
    clear s111_34
    have s111_32 : Nat.Prime n111_32 := Hex.ECPP.compact_sound n111_32 0x0 0x136abeb88dbe829429ae098dbcdf86d43efaf18a3bf5d0d5f5894d6a251f127a1 0x28813c3c49921506b75f3fa2ef539761c18634a24c56ac184e43e683407c801a4 n111_33 s111_33 (by decide +kernel)
    clear s111_33
    have s111_31 : Nat.Prime n111_31 := Hex.ECPP.compact_sound n111_31 0x0 0x104db083c857ad3245e759b344ee61ff8eacadeed10c1058fb71a9de22df66cd2b35c 0x2138cb53cba8add3fa5f50aa6d077229e9ad1b23b5cde86fa3a2ae57c57153ceeb904 n111_32 s111_32 (by decide +kernel)
    clear s111_32
    have s111_30 : Nat.Prime n111_30 := Hex.ECPP.compact_sound n111_30 0x6bf6d115c40bc3936ef9ac97654f5df211fcdbfa5968221fbb9dd488d6cef66fcaf34a6728909237 0x9e12f0108784cb91346a8a232771dc875332123da38706ce93c5730caec654d0572b9303197a68ef 0xa9beac7c7136228fb328ac9e5507819badaefab210c8f34b7237fd2f03cd2f9a65439e4df5ac81fa n111_31 s111_31 (by decide +kernel)
    clear s111_31
    have s111_29 : Nat.Prime n111_29 := Hex.ECPP.compact_sound n111_29 0xe8e9335fc9d796f9dc659c35162dac1f1edea050893647578a8b7c2ecd0c76b81ea8965a2f6d1bf059b 0x5805d6cf90e6b686e0fa5aa438e405f1a72c18913058eba6d7b561dcc72d6986e534bd1b81c331e61030 0x6a31eb4646e3db81479a87ef60ff46f775faafce625636b42a3a4beeda91f25803333af4d17d49706ef3 n111_30 s111_30 (by decide +kernel)
    clear s111_30
    have s111_28 : Nat.Prime n111_28 := Hex.ECPP.compact_sound n111_28 0x2a9e1154c437a39688d7c4432aa509a5f7eb38fdb8060f0bdcc766976e0be3bf2d11aff85d54d6b78b40be 0x4e9506bc8dd378e5b700f4ea36584dc739f78b88de9e995dace36ef3a8d99d82f63a3841adc84c45ed66b9 0x439930b5488ec9e6a5a3a67912af13ceba48335d6d0009d4d65db83ed9a1e351a662750d2c8fb343348aed3 n111_29 s111_29 (by decide +kernel)
    clear s111_29
    have s111_27 : Nat.Prime n111_27 := Hex.ECPP.compact_sound n111_27 0x31463a3 0x1eaa5cd74b13f59517f370e5c7b2345fcc935ab9576dc20e561d6e32445c68854a86b7ce21e243131ff31222d 0x34c1d54d24c9b806a11ab2eba8f6dcbcc6415eacfb3ecd606537140f8e388cdf153e788c54b9d5aa7e8f42004 n111_28 s111_28 (by decide +kernel)
    clear s111_28
    have s111_26 : Nat.Prime n111_26 := Hex.ECPP.compact_sound n111_26 0xeb7d3803cb5b5e6a9a6c6765dad6f17cbee881af0b871bf2c323c1f0a5c3f57eafa03e99137d6992658cd9dfafbb1 0xf94af749a09616762ced9659e000291ea8292bb9d1f18ff469a5a8dc6972af7395578c27bb0616351fc5f5c0be43 0x69f2fc23f1e2d9b19b9d8271f8a77e5a07d428395280aa1a1dd6054b81ea3d8e01bf2668937f587d7a13227918746 n111_27 s111_27 (by decide +kernel)
    clear s111_27
    have s111_25 : Nat.Prime n111_25 := Hex.ECPP.compact_sound n111_25 0x1f48248fc46b708ce796b8bb771a41ce7ff1b2027cac728fc59aa312e68ebca791ec7d2bcf81fb327aee09b6ae59d9c6ed66f 0xe5fc3d21e4088d7fb4fb6f4fd9417aef6a5877f3c67992b0073287168f6422b418de4bfec9a336a19e0e6ec0ff50852f37a7 0x10f8e773f2f13732c331eaad5f2a5563cb3f0717f09b994e624cb7aab99bc836f71547e5a9f1b7dd2474abc215ee8d8ca5327 n111_26 s111_26 (by decide +kernel)
    clear s111_26
    have s111_24 : Nat.Prime n111_24 := Hex.ECPP.compact_sound n111_24 0x3e7372a1123f0663adba6600d37ae107a4051217e9d102574048f421577159d6f839ce8e9a7e17d830488d9542a66ab71554d0f30bb8 0x4bba9058b22d3c2fba09fde9961d12ce95a02cb5812cbcd30b0a384e427a8a63474c7f74f02928059f13405cbe2f724ce47f84c8bc75 0x3b71e45f92713272e6ac137f4208917a44cb75058771730dbe776ea9ab48c5e3430108a0d676c796fa131bcce5357aa44d7a84aa8bd1 n111_25 s111_25 (by decide +kernel)
    clear s111_25
    have s111_23 : Nat.Prime n111_23 := Hex.ECPP.compact_sound n111_23 0x0 0x129672c9c485c2c308a1c9e3ed77613a41545c228d7b4c407f99bf944608d53121e499a9b9825b3ffcce01177586e4ac52fa4defc96974c51b 0x2b7f4d520d83bca6de23274e8340c157883329138aad62deddcd03d30e943b74a1b68f749e925c35b8856c10d05967eedda7ff919bebeae480 n111_24 s111_24 (by decide +kernel)
    clear s111_24
    have s111_22 : Nat.Prime n111_22 := Hex.ECPP.compact_sound n111_22 0x20677da8654770baf9121dc927284a3f54ded967f10ce5a167e88e5242fa189fe4535c557288dfc2287a7c96aabc6d5b530711470db9ede6397 0x4b732b4932b07021748e816eb14b1a0e77cee0dfe00458ce842399288b1cb2bf0d585392f822fe3186dad2a735c4f5f60cc8a8e94fa429b9313 0x645fcff6c3b1a8ff30310c494dc66691759efb62c28b244cc5fd774750de8fcb50612dbeeb4dd71312eada131e8c71c7c66fa2ea97d698273a5 n111_23 s111_23 (by decide +kernel)
    clear s111_23
    have s111_21 : Nat.Prime n111_21 := Hex.ECPP.compact_sound n111_21 0x331d218dc6f75990e258583d7f7989804eb654747a899734aa4b35f5cffbb4dcda4c91992ad8802ca9a0f8cb5aed31dabae163d567f0cca2dd6c9 0x9e4311df4f3eca930ed6a9da0450953272de4a0158fcbdd285b562a712535b9841b319dea64976644a7429990f3d04378bb29bc7479d4fcaa186b 0xc2bfcca3a550d771ba736be85577aa0401f6454d705f1b44baa27de95451c603167e793a8be6db79b08edf9e58f643d76f64b9471b441018091d0 n111_22 s111_22 (by decide +kernel)
    clear s111_22
    have s111_20 : Nat.Prime n111_20 := Hex.ECPP.compact_sound n111_20 0x100d4f5affbf1dc3332306d60079b86b28b39bbd34840d65932a30faa2a232accf38da7b72dff571550ba926e3f21862c98d6b3d837dbd1c09f80594b310e32eb71fd 0x15709704a208c82f44792e7fbd4044e2f17959fe563164573c2878bafa297cf239bc16b151384d0ea1b59a9149e9b00853c69b0b0e23141cb2ad82c912edd8fb340d2 0x4a5ed8e48aa0e758afa97a9f98793ca2e91e0b89adefb8c2dcb0e5a5bdc18337b92a71f2484a5a90d73b17158b08bd601598742d74a7cb95f23441b9490a9c621c69f n111_21 s111_21 (by decide +kernel)
    clear s111_21
    have s111_19 : Nat.Prime n111_19 := Hex.ECPP.compact_sound n111_19 0x29e3a10de7d282445344a74244002bad12390bbd72985885c434948ba5c4a43b2f5a3dfcde591e73d8fe5c6fbde30d56a6b350cd1ad368ed5e30a3b5571099c3cfbdd1de 0x431803c818f94786c867627a80fa2a8c63cb6e2d31cdb6a0b24bf73c6d17b418c41807aacf2e087303423d9006f665fd07c427ebfd6bd097f9b3d4f1494515c927c09afa 0x7598c2dcf9c34f5f52f735a448268180810dc7810427db4e6826525ae5c7e9eb356e35255c3f5c80b1eb9b240cfffaeea50ea12431598b4fdcb8a763cc26666bb69b16f9 n111_20 s111_20 (by decide +kernel)
    clear s111_20
    have s111_18 : Nat.Prime n111_18 := Hex.ECPP.compact_sound n111_18 0x104c9d589c73c1338dc660d5f22d1f4291a242cbe6bc699e2124f9bde8fb3f255c01c35d916149626344dd815af68fe44570c28438b53926d206fec0f8704dc08b5abc9aa 0x3435d8f98bb803a8046b9dfd8e5f035969804bf601d6de7776c3cdb0ec5175c4c3f38bbc2e3d4f72cf160dcf7a1194af4fa5f7b64d5a1a21c00b38de9e6ff214f635b981 0x706fefba905ce16e76448190afb7b61a10454d4784ad70c15c15e1d454d352b06955df0370024eb71623dd050d3347cf785d4db8d5526e2075c3caaf49581b4473281855 n111_19 s111_19 (by decide +kernel)
    clear s111_19
    have s111_17 : Nat.Prime n111_17 := Hex.ECPP.compact_sound n111_17 0xfe5f48f6c0252c9967e72b75e51a2d475fceaa4cd2d115f56021b3b3f02341aa75c1773dd3bdab1a8a8799cc08aaae9ed5bb4fc46f311a656bea78f63cf153ccd80bd4a397 0x153f42fb6b49586632d183fe6671da6aa0b8785b494c1308bab2e8123a344f032f5d4d11032d42a7b54d87c2e20c9213827f91f1c183afffeb691c2ffc52c6c8905d759e7cc 0x12f5a00a78a4041c1b27553d771e0f2b7144790056156d24483ff9ce41119d0f5df92588e3afd016925d5a59292b91fcd7135b670abf9b370ab9530835e77c095f1a148b12c n111_18 s111_18 (by decide +kernel)
    clear s111_18
    have s111_16 : Nat.Prime n111_16 := Hex.ECPP.compact_sound n111_16 0x0 0x4b4c4b5a0558acfb35d7b03472e34ada4008e8754ca912067444dce43db2799b57f8742527ae2a53a71342d1aef986ab4626ce96110de9081662c9bcd297278432118636a7cf0f360ec 0xa1af489ec2fd29de3170f6aed8a3335d7466dc4394bd1311433c2ed97be8a257d8627e200d504ea2efdd823a2da51366dcf11689af5fd3cf4734443e91b180a8299a317fb0c5c73ef1 n111_17 s111_17 (by decide +kernel)
    clear s111_17
    have s111_15 : Nat.Prime n111_15 := Hex.ECPP.compact_sound n111_15 0x0 0x79a5cf1e35e898754ed1ab4fed6932c9b24f83ee6fb7483e7894247f1ad299a6957c3bbfee46e9b8a22722c4b877864cacd40ef1b5c98ba0de90226efefec259020da9a320504e8a36133 0x5293e501e05768344810976b074bdf5de53c8d06b0a82bb0be8f2502d74909c094d3ea6d33615d44091d4995bddb6ea11361f637719193d3b1a59217341f3c4d460ddf688f2fb838527fd n111_16 s111_16 (by decide +kernel)
    clear s111_16
    have s111_14 : Nat.Prime n111_14 := Hex.ECPP.compact_sound n111_14 0x0 0x741034060f4f643b2df0992450f39ba7c20d08b44b369357815f79db646894b4b3e7c09f657940bdb87632c582dce5fd8fb0e7e507454bd16bc2913f31b434f7e4749389262e1e707130a3e 0x9a183303a78855e0948c614603067641c2623c1ad4385ddcf76fb948836ce4cbae79e2c96735b8acb16f7a5100599d3a8c98d5dc89b6f96989a62b09bad5746e4a4e942e74f8c54ca35f486 n111_15 s111_15 (by decide +kernel)
    clear s111_15
    have s111_13 : Nat.Prime n111_13 := Hex.ECPP.compact_sound n111_13 0x4d6a1a214d6e0ce792af1b5aeda3e92438572cc3d9af7a9cc080b64d1359c025aa18dcba5b566eb495bcfc25d021aab58f9f8b7ca0397f9580ba4163e5089a262d4aca5b973fcb82be9d82aa4b64704 0x70aef6c007702b4e94f8d0b8afde4c8156463bfe4b4ecb757338c5530f43bf7c737eae3b3cc82051fe3de5786474d38ed5e31288ff98e8b70e16f6d9818373a36e8ea2e947071cb21b1b6ebc62aee4c 0x4be7eadb7aa866d68e7c0cef023d8c1d7e09f2180bc973f03fc83cdf0a236d75e6dd24ea58dcdb38e598d133ac61e7ba0ee991fa2d88a90847c1bc4d05ce57dc182ae7fdc7541cbf22cb14290071fce n111_14 s111_14 (by decide +kernel)
    clear s111_14
    have s111_12 : Nat.Prime n111_12 := Hex.ECPP.compact_sound n111_12 0x452eb3b728149eb8bdb92505b422503c081e3c855f35403734d338ecba52d06b9d7245bfb53a04a6086eb35be47b76b4a2781bfc38216292d3ff6df00b08a43ed68d02cab129ef236a576c312b947ed3a3 0x2aa312eb0791a4c3a2b0946c9856e9f263122e3eeeadd40363b4d5500a588a1271e3aa2b78778048c2708be08896df0449f42665832daf19d93b7717abd583f33a17a7dcbb0f688c7da8e52f32104c8474 0x2cebf2e33e47bc0538e0f4100e988ede1508838452dd5ba58735765c96a07121639188549016c3a92fe690f95fa9ae0278a5c636875353d66e47536c41c999eb073bc9264285ce2d1dcfcc0f121ca80b2c n111_13 s111_13 (by decide +kernel)
    clear s111_13
    have s111_11 : Nat.Prime n111_11 := Hex.ECPP.compact_sound n111_11 0x15fe143b57b9aaaa3709c16ac3d1287191de44a6707b03940bb5762ace9ad83650bcc2dfd7a110c44c3a2003fa763da8d53629fe04d4caba0151d7c9a85403ce6d2434660ea851d465e5ef10f654494b846d 0x30d3a31fd9571e0eadfcde67a0bf0ce92b2adde3bf2ed0b3eb0f670178c9906d026986e212d035c461d6cb2a552a75f0be7ba13817d2b2f27721eb5b546d100c18da6d449ed004aa9ddb9a98ff08e7214ea 0x15577d829525c714710711edbb201e40d794fe2d473a7294209af67805d79e9a6c7623fef5f842208971e82174fb0c7392abab86482eef1c7d8ec127e51806e037aab9e45e7e263b008093b6a1b0a5eff702 n111_12 s111_12 (by decide +kernel)
    clear s111_12
    have s111_10 : Nat.Prime n111_10 := Hex.ECPP.compact_sound n111_10 0x1df306815766147a50ed6c316721c0281317606acb2930f99c253cfdf7d963d7dbb9df247b16910c3e2d96aba341a6c96c6fe2e339c9dc179fb793654a2141ddeff0d865533beba9f9cc4b5e4eaa3ec6c8927b64 0x17e13681e0a1af147fc366517874265b0ef1ddd9f233f1bc46d7d17d0c0886fbd808bf580eccab6a08b1313a33c3edb00f35dec78072be30f393dd4ddb5835be739b32952906adf6104d3e644dcada02960144e6 0x1071bbd9069db10d6439289e8bb4cc4a776a4e90b2076ac52d03e027dc215a3786977110e68fa1727e136b4b9d21ebe7566ead7e43410ddbfa26c6f97457cb59bda7f6961260759f68f0229465d3ee6f160156fb n111_11 s111_11 (by decide +kernel)
    clear s111_11
    have s111_9 : Nat.Prime n111_9 := Hex.ECPP.compact_sound n111_9 0x0 0x178279e342f35699096413a6900d8b6a94ef8f04913755e446f455dd8ce0df63605474c260334ee09a2f558fc35ed5998075697ec61ae974167398b845a74a9fceb82a406c744303c6139979d405383dbb35bbf6d3600d 0x1c28afe434678769a82c16b3fdba2f779b8110326400d91298488a6df1d652a0ea8d46d9756e8d6c00175cd85e650098c0a188e5180ca2155313ec15a3e3f6da7b6fc3ce848b138b252eab39f19264446d99f41bc6b3b0 n111_10 s111_10 (by decide +kernel)
    clear s111_10
    have s111_8 : Nat.Prime n111_8 := Hex.ECPP.compact_sound n111_8 0x17f3933192bcf0d43386978092cdc76dc473bd3005ab5d17286475afeb62d9e1fac2fa898444e26e40ef474cad6898c05042cabb03e7ece29db7b1d66569661636f650b173fe0a65102ba9ebb76b1022531544766748daaaf8 0x9d27df85a7f691a126f1446f3ed4a3225eed6a96539bfc36e6bc91699548312b3c2325e9263a8d704e8ad3232dacf63921618958653ff8caccd63ce130d814e3245f64924bf59133e98dd19ec1708ee4de1b14de8528461c7 0x59ecd6234fc4de6b7678ec7c4904bfc73987182768bdc027365b3e7eeae304c58d60648b8f8af60af921934d3cbf1290c5c8418ec13d0baa8165c78a69734860bf6db7a71af2824fd517da7eb1e447dd11511beca9f127124 n111_9 s111_9 (by decide +kernel)
    clear s111_9
    have s111_7 : Nat.Prime n111_7 := Hex.ECPP.compact_sound n111_7 0x1a6ac6e563ac47295cb54500d611708fa22fcc0255fbd44171e10d377a340dcb3d9b5677dbc33f509a4365bd1ffc035a872dbfcfb13809c1b781eb220b9cbbc0d295f1727e3d64607db2b38ee458b50efa50d8f92b3d707d0409 0x1485cf319715cd17de0b17f462c65347ff853b6aad9b1f9a4ab75e9f14de90dae622892c2f42f6aea126401e6a84c9c4f45ad51284e1c6e946d77dcb0ede40e885a928f48a538fde434d516de87a27977af6617f9deb7cd21c79 0xa05b4786a1ccbf98a7ea266144e54f079738903c3dff88a10693a72bd66a51478a721be06c82d530dc972ac9b41cb84c173ac80c0787dbff2a84da3cac55d6d7cb8aba1cb131435199b99c473812194de8d7a79d6194697eda1 n111_8 s111_8 (by decide +kernel)
    clear s111_8
    have s111_6 : Nat.Prime n111_6 := Hex.ECPP.compact_sound n111_6 0x0 0xc912c12dd927ad1d81c763e9482a86526c4e969bbb70d261f688075334a3eaa661f24ab9e5c61751cf539a5fdd7f60988d940501817df6ff60eba05015f7c1272a320b3f9b0248be5f7136cd8d42be61347e5a3b9dbe53de8f68 0x8e7c7572aa58a1d9658b795e8bb5e4b3b1a821aa17c99970b9b09f45a9e280ebf570c200229b3e6504047c332189a038dea58a683dc5bc0e726eab80511000953c2af3e4197642c30f737d2026e590dbae5b5d5c7b43ee392d51 n111_7 s111_7 (by decide +kernel)
    clear s111_7
    have s111_5 : Nat.Prime n111_5 := Hex.ECPP.compact_sound n111_5 0x103310acc653e40e357d66d5c8ca4783009f9b93cbc59fad1aa4ba0ce47ed287341f017d2442aaf93bd115c41fae7fd0db2980334d117e9603b751d710447a1b27c0ebc83ac947b4c2df376610d58393054f1e8a42b360f46825bbb 0xab646b7788b79b6ffa53b95ca7d05ec230f76e649711e9e8a868deecc4a1369f1cafeca46edb4ac8b8e22f42f921383ba9910bdacc5b02e9ac2a05280d3b0e00787e8d7bda5d1818e76922fafd65829d09b2b895e003eda95ea2f4 0xa87c928ed0bcf5469da765a86f82ab256cb81db2d8abe8071dcf3851da7b5808e389cab135c3ac279a08468728695e45006b6ed68761816b8d0a432aaf04a2f50655a84c18bcaf1a05b84ef09dd8b808bcf374f695f3593d7f0e53 n111_6 s111_6 (by decide +kernel)
    clear s111_6
    have s111_4 : Nat.Prime n111_4 := Hex.ECPP.compact_sound n111_4 0x27f9d29799dc6c49c1004039cbbfc9dcd8a256b8f1fa7ab4e185d45db1c438bccec6dcba58afaa06c857d77962cb96a21dd0fb3c89caf95089c84a1282a443780aa5d18ccffec3140da54e56151d00797e41a019eee5e5c4bbbabeb7f56 0x23e287d1f5415c25a36a3c4223e1e18fa2dcfe117a207c69a94f245108aa720bfe4a9eaded7875ab86dc8b54f867265c4cf97a9eee63afa3cb14f5276fbef475e5b50316e1137982ff178bde1fc360d3417f6d64728e74b40700efda84 0xdef7e0bf6ec1a20c9f4925fde5220e967aa28106158ace1c790aa6e344e6127fcd4fff03b81cf2b961e77805ff7b712c14d184df8dd2eb3fae278221e1daa3ac84470114d1b321a7ef8b4a5de0e3ebb867f8eb2516017640516dee10be n111_5 s111_5 (by decide +kernel)
    clear s111_5
    have s111_3 : Nat.Prime n111_3 := Hex.ECPP.compact_sound n111_3 0xbb4177840c7a81b38690d16ea3c4104b4d0f1f6c0a690aee00244d13015cf9a629be905abcd5264dc9be05d1f993d30d47c3813171c2a1bc366df9592fe4527fd5165c1d8d4f9c2305d1947d12405fca55cb66174b49d0d321e9a9b2397ed 0x1eeccc8c65b0a20a2c7b82c13d0bbfe20c18b2f230c605768b18738ccfd6c890a58d1cced7c07ab4b17957e09b2fee54ab1d9ccd1c17ad9aa9cfcd1484366adc2773041fbadd5482c0f210dab71ff0fbea4e561b3a0afb307476eab59a986 0x11ff61218e6fad76a9cd6021af7be815891e7f4d2afadfdbe0ed56521fb8ad6c0c0a4d23777d5d2a68b80e29b553534c30263269b121780d06b1e0b167f71dba3d631dcb8fb8955a7f5e9ba67feaa542ffb6fab95b1fa7605e0fd385a07d5f n111_4 s111_4 (by decide +kernel)
    clear s111_4
    have s111_2 : Nat.Prime n111_2 := Hex.ECPP.compact_sound n111_2 0x1ba131133f0334b2f132e06ebcd8cc89eb624de19eda7848a2f9565652fbc6077f0eb559b604893ffc1fc61e6f33c39d28064bbcb805f9c28deea076c81438bb64df82e5a340e1764585f1e943393075f78cf57d24116de4e8ae2685aecef6ea 0x1809ff490c4462aa343b1722adcfccafef8902ca8ca075c6e8a6d1a3785e4a44945f45e355a3bbaf576b2598374e809b11753fd4989f86ace3f53b7dcc3f35d5014d85f23c74d16f0ea6d925e0347faa0fc26dcee67feb819a0c216f6668cb62 0x2392c8260e7ff2ae09c3ee8d1b37d3e88c16084367ed3d661502d1e6ed41949e5325beb430efc7b5e242abf40d573651ecec0b55ef4d7eb9ec84c72809f5cb3b053d90206d1ba10913af8b02ad1141e7e2fc330bcda0c4b1787df8da97561574 n111_3 s111_3 (by decide +kernel)
    clear s111_3
    have s111_1 : Nat.Prime n111_1 := Hex.ECPP.compact_sound n111_1 0x20db15235ba8da7af487813578825f966158d4e8c76db1c5a9406638648c0a77d245a9edaa8a2145acc2258e38cda98cf5d5bc9b04f796cf7bc1ba54b370d6010ce0a76d1dc4d0f6131dfb46f652801408ac823ae43d3216705fe4d0cfaf5b8c324a 0xe5fec7dd8218310e96dd6f60b292ace2cf79acf60c873ffce05becdd9936718be0c0980f0b24b04f8d68f496ffb436737b66e683790a4519897be6c0259b79237b8665b7ede7ba178b28d086bb19cb6a978360c94db376c344cd554f31dddf656c77 0xf27dd23f58f6a5d605d968fee81c07e3a0b2fd5312725f788b5b90393b9da1cf2a49efff8c6743c0dfbedc5e1433f714611471f3d5dea1da54b47396786c709cd4c56233ab8426824e3e70a5e96cc935101a5c89cba62d010871edf13bfe2c196b90 n111_2 s111_2 (by decide +kernel)
    clear s111_2
    have s111_0 : Nat.Prime n111_0 := Hex.ECPP.compact_sound n111_0 0x1f580f3fc5a09d047f07a2c49381a4a965cfd3caa03cd2e4ccb2f4700334b037b16a9bf0dd0c978db21c87731f5e883c3b0b89087f02e4a0bb4a437a9340de2f6e89c1afce9fe385fff3183c3ae676b4d555443d6ec69adfe98e2a92029cffe13a8209e1844 0x185770c3fb17b47c6dbffd7e0cdb97f9bc940bef38024602a1541831c0aeb81d3984320e96a95c0f2886b4b65311c1941cd7f26cd97184488495e4ef76be476682b18d4d262c8865995348d066fe7ccc474dc8e4ac04d0fd26ce23019cc671d70e31f506fe9 0x3f37a2a05431fb2595c0e864dde462a667097a31f8882a5c71dd3573fb38d4a49b46caa38d4d572810c17c3e8532ed4995bb75456ffaf8bbf8ed236b21e1bbaa0026f388be23d783ec7e916e19b5eed918a0a560ebb297e8af91754a01f14bb648aeceb426 n111_1 s111_1 (by decide +kernel)
    clear s111_1
    exact PfA38771.pock_of 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986924436523 3446562 2 831 [(n111_0,1)] ⟨s111_0,trivial⟩ (by decide +kernel)
  have c112 : Nat.Prime 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976067693473 := by
    have s112_27 : Nat.Prime n112_27 := Hex.ECPP.compact_sound n112_27 0x0 0x290c984a7136d98f2bf7e6daa6178860f81 0x2f44e5452672c7d90b0cf16abfd2a26a0ee 0x2fc1a38145485eac57a55d84338b pc968614889072091411429656386352011 (by decide +kernel)
    have s112_26 : Nat.Prime n112_26 := Hex.ECPP.compact_sound n112_26 0x0 0xc5cb69eddb2025cd35933f245c13b39173a44e38dc1deea43b 0x25844aa34b4e5f440648ff138546dfbed532dc7f4804e6e45e n112_27 s112_27 (by decide +kernel)
    clear s112_27
    have s112_25 : Nat.Prime n112_25 := Hex.ECPP.compact_sound n112_25 0x325fa447201085df32b5b565e6fbaf80e998978a72d2d65b84c3bac12ba057b83 0x314c2c93a4b10b133ef6637e6881e5491e942a8048835b5a9657195ac19c1b7c6 0x25210496d499d011acf7968c9a0aee484754f8ae809c15a2b7dabdeb27d90c6a3 n112_26 s112_26 (by decide +kernel)
    clear s112_26
    have s112_24 : Nat.Prime n112_24 := Hex.ECPP.compact_sound n112_24 0x0 0x221508aca1d00ad2c4115c5a98d56e2eaca6db6c7410c1819f397de24cd233d5b873d11092ba 0x4fbbefe30c8d32144a5fd2e4a99ddcf151c72ba759d865786e3987b99a303d2468fd61aaf88b n112_25 s112_25 (by decide +kernel)
    clear s112_25
    have s112_23 : Nat.Prime n112_23 := Hex.ECPP.compact_sound n112_23 0x0 0xbf82aaf1bd16afbee7e95fac0459174e7990d8b9812944206ceb4a535b03bf0804a645b61094754c79c 0xcc90df9782c5660e63080b418c84eda36805517f441c81b8569e9865dcd8f5cee0a35f2c082f4c997af n112_24 s112_24 (by decide +kernel)
    clear s112_24
    have s112_22 : Nat.Prime n112_22 := Hex.ECPP.compact_sound n112_22 0x790757310f87fc872ad9a910f4ca7f60a3625ec241784d8129a89e76bdb875bb1051f1cc75adc069ad28677 0x3e7355beadf0b2c877aa6e6e2ee24896e6a462bc4c418ede47478cbc0a9e263bfaa931ee7d973703145ae98 0x36352d80975930db51e4fc58c7e75477619b832271221322359b702a601798e4e2f141ecba7cfa4d0eccea n112_23 s112_23 (by decide +kernel)
    clear s112_23
    have s112_21 : Nat.Prime n112_21 := Hex.ECPP.compact_sound n112_21 0x1b3c9379278a5b41937c87c9cfb43548e92a20da5b6e6bd39dd66b6342efa8fd07aadb884ebbb49e472f9a8a75cb 0x1756721bb37796863b97264403e3e457a0882df9d0343e10127c8b1b7248c49732e484e18cb2c64f611fba9f20c2 0xb7f8fed4b0b44d555313b60b3b1f78e768f1a335c60feffb1ecc8c2e25e9d6fbc06a00da52a5540eec971f2fa2b n112_22 s112_22 (by decide +kernel)
    clear s112_22
    have s112_20 : Nat.Prime n112_20 := Hex.ECPP.compact_sound n112_20 0x0 0x15cdf17e5fc4a76002d528cb49d0661889f45d39646d8270eec1e4c9ee032b909a6284ecbc85ff017f94c31c1195eef3 0x2647959701297b286cdff6de9a724cad50dab0c5cfd345d9be73a423e09c0556bda1e0fe245294ddb7ae918bba7cc0f94 n112_21 s112_21 (by decide +kernel)
    clear s112_21
    have s112_19 : Nat.Prime n112_19 := Hex.ECPP.compact_sound n112_19 0x7852516fe16ffacb9e7726c4bff513babc4fbad70f0a7862ee3b903f8de891df7620a2d4c25e2da23cf8d92de69be8d44470fd12d6a7 0x7b300268e275e0a87f96d0139f4b7c53c7e8e48ec9f607267e6b62c2f87ae9ab3f5e26c9b9fd1aeedb36beda42fb77ed90971d43294 0x5097ed3d3ad33877d784634a35fcbb5ecfb357c97e1fa87015272878e3e1774be0b34d33e3aa1b4438e70c5e0e1c6cefa6924ecaedd6 n112_20 s112_20 (by decide +kernel)
    clear s112_20
    have s112_18 : Nat.Prime n112_18 := Hex.ECPP.compact_sound n112_18 0x90048e99a4a2e02991d4ea1b0a2d060c689428c993522a694dd0e55ae6b9e26c7221c2dfeb63e5a5c65bd2fa6ef895a48efaafc8c136f39 0x332136c172f4c3b5cbad95c82cc418e5c4f076de9bf0aee9d11ee5832a1b04bf2536d3d2be8cec6938a3adc8215730b2362465e9ef5c645 0x5180345b8c7ef84788110dc9e273a0177512b7c005689474af791fd8341870cfccdbb8761907c7e7ed5897dd82d3235d7b00325182eb239 n112_19 s112_19 (by decide +kernel)
    clear s112_19
    have s112_17 : Nat.Prime n112_17 := Hex.ECPP.compact_sound n112_17 0x1 0xefa5269b3c64eab13ead695d1b226f78e1d9d75ad26cd2534fdf033348ca787aa35bc821731ea2740cd1304c8e4e4ec06525ecc4fb0f87981 0xe21bdc3ef36fff8c44cadcc926621f6393fa6fb009ce681e1e143b2e08c27f966dd8627b0da25be76c5390146ef8e28fea3740f93d3283565 n112_18 s112_18 (by decide +kernel)
    clear s112_18
    have s112_16 : Nat.Prime n112_16 := Hex.ECPP.compact_sound n112_16 0x3cd589ec39da0bcfefc0d3440328399840227508f2ef5c300eaaa3e8a93cfa9221d5cd6120a104139ee308096a2063d91ec4f844607568fb8a8dec6419 0x3f25a06e8cbb24ac14743f862128bf4a2746a4d890f212ea83e88425a0d2f7383141d2d62fdedbf498f40d86cccc2dc851a68df48e06ba1e2322518fff 0x6f8ccf3d579364368baa1c092a8397315e8c12dc37976219e1f8653437e9bd35d8c511bd9570e7a8458ee01cbfefd0e5fd0f4778686695cc40f6c28e44 n112_17 s112_17 (by decide +kernel)
    clear s112_17
    have s112_15 : Nat.Prime n112_15 := Hex.ECPP.compact_sound n112_15 0x12888a446b78774dc966091c96460e4526bab2287e82ae05e24567347336dd72763be47b5f4b81a596d43bdb96f36df3ff07f4235715f346082f3025112469f 0x431d4b9dc9be79d8ba66c267a759c8ba4a83912fab9df82db138ed6f7f5b6c5d8b34826b5ff8393885b32026b5f58b717c91291f59c8a8b235997db1002f2cb 0x10a1841d30e0238ce840a0fce9d02ac3ee76fc432589cc1954dd7bf1ddf615352366d731787657d5fcea7c0d706899b1749614a916de100f5c27e079fa2f451 n112_16 s112_16 (by decide +kernel)
    clear s112_16
    have s112_14 : Nat.Prime n112_14 := Hex.ECPP.compact_sound n112_14 0x0 0x7f1e16b00b4c37b8b382c197cefe62a84b2062e7ff017a01a4e994c1ffe933969e7cbbda623a400329636babfed5083d646fe667998c9a63c09f05d51fd3d4796f9e25d315d2 0x74595e44010e1a2dbc3e71d474a8de56a096fe71aca63c75e4d0bb489f16fd8bab7131a89e8be9fdeba0b83b8afc2be5257c5e7830fd3e1fd09810e80408144f1f4c5fa2d04f n112_15 s112_15 (by decide +kernel)
    clear s112_15
    have s112_13 : Nat.Prime n112_13 := Hex.ECPP.compact_sound n112_13 0x3ae75f71086093d9681322207eb71ce94972b29e3134a80de6cd08dc21b83a837895b95af9e27e2bdec8e3c162af7dbf65c000e23e60bf9854c9d13bedb135cd089c34b3adc3665a 0x4512907ee9233ad0313ebcbf6351987869fd5d37ca49430a9fe0905d2cef96a56dc19b447d553200cc05c957de95b7a478f8fae6a73dc974b43ef5d4c9adab9b32d9b4d4e0190a8b 0x50b7be8754c72a0ba3c2a82c58db51a2b0e6971caf85040adbd5eed917508f84e8e4dd1d936dc98468bf8fc0a426325ffbfaec62ac14f0fb75f8bf7f1635df92570f0572e40720fd n112_14 s112_14 (by decide +kernel)
    clear s112_14
    have s112_12 : Nat.Prime n112_12 := Hex.ECPP.compact_sound n112_12 0xa8801a838a9dbc9df20ddf16a05a528079f521986275dd3c6fd533e00fd2f883cf46be078912a3454058cb86255de552a19b42a41a3f9e0286d20d22fefdc9738d55b11f81fc3eadd1d4 0x84825ebc11f6f67297943a5c8a41c8ffd2e03704419c9c4b68c41cb248d108ceb30870b319eb84936896755feb81f01e011669d96376c4e71bb448c18c290b85309a64cf763fef2d01a 0x47bea640dc46e01dd62509d2e31038ceb57b3056465fe69cc8af5b88dfa0f8b5734b2c320fda846d232df830abcbd9def8839444ec41fbdf387cf89728d600cfde260e80696acf91ea04 n112_13 s112_13 (by decide +kernel)
    clear s112_13
    have s112_11 : Nat.Prime n112_11 := Hex.ECPP.compact_sound n112_11 0x2712bb8fcbe9a13c4f4364200d05c38e7c316f05680b4def611afedfa02d3fc054c50b24efcf79deff9414d08f70aebe561cf6e521d2f3d89e4f1afdcd0da1692c78094dec5158ca6f357fb71 0x21cfa4b9644c873459ce72b26078b56f30e78f1da59404a2c09f9bb32092c7ad08b62d71a8a20e499055a5421ea61b6533347e8afa7ee336c35e65f5be396c4d5e6dbc82db42058b07cd4f1d6 0x1da975d9d4a7d520238af08c65d4db0a8ea98a9d0c9024964c43a16594d916c9ae3dff2cf4a9b6dff69afaf356ce6ccd537e855efef9062c99eccc2331500096ff4af954c055a5db1605fe689 n112_12 s112_12 (by decide +kernel)
    clear s112_12
    have s112_10 : Nat.Prime n112_10 := Hex.ECPP.compact_sound n112_10 0x687f463b50d443e5732eb5fad91170cd4462f54d0d81d57bdc5114dcf63ea2639a55123ecac7fd304453142b4865058974da7c4e256ff0d01227c30f9060d2aec965e15a50f09d8ab476ca7e895049 0x611dd96ea812139b796ea03c65ed1a465aa3707d742b792e2041b4f72292e9f428d515f6d1ea2727c555dd710d08bfd0dffa15911529ab025a0e667f2a6cf2ce19944658b487cffbdff5e65227c1cb 0x34736ade984debdbad707c103bf1786fdcbae71154803e745fa3a177f265bfe7f7f4d294eeb638610a89bbf324f739a5b960bc6af406d791fd04f11ebdca0dd9aec3bc5eb8bb0fbcbbd3fa5d33370c n112_11 s112_11 (by decide +kernel)
    clear s112_11
    have s112_9 : Nat.Prime n112_9 := Hex.ECPP.compact_sound n112_9 0x19b158434e16b4e41700324a59a97df305d5ca8bf1391ec1b1fb1b83fdb290843ef2b7234d099fd113afc35293973897ff36c848c507192d2d306528f0119180dbe6fbc0319630ec5ae6a5e0c810e6f6715 0x39fb0aaf43443c6dfc1a9d5c80d918a744f599c4cd5d3ec76b92160fecd70587b0353b450bdf8c9d113f62a5134a10d02e74d221165463329f15c04f1f0ee8753a1e9b4ecbb14d0d8b96e7d8985e12b1330 0x60cf11c59a7abd836d0bb922558c8ba2e416316b93a68602b622470595db0e699f3f05f33927b6761a6d4ef5a1411e806c9625c8af8c3e4655cfcb838fbc1d4171c1912d04c2a0013d0b973c4618396f6a1 n112_10 s112_10 (by decide +kernel)
    clear s112_10
    have s112_8 : Nat.Prime n112_8 := Hex.ECPP.compact_sound n112_8 0x0 0x3f7d523ceffcd010f73151ff160e92ecc8d227e3d40856271c31705a8fcffd9a922ae05a8b4de57867b775febf2ef8870340ada77a8fe60516fa80c3cc6e12f0074c2e06bbf0dd65611b285eb52626ec9ad2a69 0x56df8b62412635dc8c260a11a356c8e7e190c6492c8eee694201d2201afa6362067a4e1a376f39ead783a02d0be927a34f8b945fd231e2ece52826d36251017bb2bf0b4bb30cdda346bc6e39bc0929b662524bb n112_9 s112_9 (by decide +kernel)
    clear s112_9
    have s112_7 : Nat.Prime n112_7 := Hex.ECPP.compact_sound n112_7 0x202cd3613f4b34a34acbdc0ffb211072fdd15feb6c97179341c18e6fe97ede9fdc150eeed2cec083d625635b422ea4fc1d004febf4e82e9d4ab84df418c6d5f6385a46b32f6a6ead22410252200bf5f15ac952d52 0x170aa210ee58fec4a849aa5031c73a60d0480685d49c929b012a7a7112d76298496d723e870b952feb4b9d46e543d3a6947fdacc77f66aea7b20e5bb9c2c899b9189ff866f3ae2e4427c0b77a097bf30506ba35ce 0x24123902200b272f8d7cd43a3953c3311979b9a8a8d77e2cab66d48e768eecdaf8ec2d074d3a919ac58df9ac7fe58ded2196fb7d091e8d83c1fe42a3f501087eabee7f1b87457507b9fb165ece07c112a050e69be n112_8 s112_8 (by decide +kernel)
    clear s112_8
    have s112_6 : Nat.Prime n112_6 := Hex.ECPP.compact_sound n112_6 0x363ed30a968490e5afe38d7e512b15f8f4b21e23078336d49aaa604f31c1b9c7444ec1a6ae7e1f44314e56a20fbeaa4695a5a63f5758b08b95d2fc95a910f998adc75a7618fe84ab1767a4d9d126d043023953061d 0x2d5e5a1c2738322ff37390007cc3b69a5822c0cda98cc4b260f177c2e4994d23d0d2a1634debfc551de6b3d11d021d1964e57c2394cded58bce94648de8292461914f6dcd3ca43f0fa1bb51663bf35b3a20cc3d14b 0x3a4305276c0b5c016b22e2d4b91dd3037ab5b0edf2569493bcc799595ef32c089b21abf71ca0ddad0d6882497918835edaf6d5c38497540a16806a31c1409c2db45ef1ef64184b8960da3fa710281f7979c74175b8 n112_7 s112_7 (by decide +kernel)
    clear s112_7
    have s112_5 : Nat.Prime n112_5 := Hex.ECPP.compact_sound n112_5 0x0 0x1085a1b4092ab73d9310112bf458cb0009cfb540e3a73167e0cf6c8722c787bf73b3fb63d6b76cbce2b01332735e5d8a74a3d3c4b846f064370fe1f34293d43b26c96ef570e7d86d4f82b11f54fc40c2969ba54651ae0ec1e 0x103f1c99061673f206d52b6c4beb844c185d1708bfb77964b2ab0fba93713013c0107e2d7167fc7e2a393b4ef9f67b4ea589151d2bfe3a9bef56bde507bb6414707632368fdb519ddab939aec3c798f8e5e7d99f01d75d5be n112_6 s112_6 (by decide +kernel)
    clear s112_6
    have s112_4 : Nat.Prime n112_4 := Hex.ECPP.compact_sound n112_4 0x25516d028b6104e4eadb0815b7b3cb22acb662c810a4166c439e93e90105e594fac50e31459bc2541d6515e5f920a1719221ed28edde9a37decd4b523dd8dc42add909a1db40a7f2d2c8651fa3150af6fca5c583563e878f056bccc 0xc1869f7760c24f328169286fc14ff11751e7649e8cc5beaa5158af34a10ff646e78be7b09465404e129177dd892687336895ff6b16084abb7777c6b35dc227884b91e0e98ee229b5abb0db37c7fd5a568c003736259985548430e0 0x2be46d8c55ff8440e6b82137d6476e2cdb29c2c97bee772be0273457ea3f2f8caf45c3dca7296854cae728a356981209b0aac5e54e741007663dd2495a869c79d498081ae15a8baf39ab506607da9084518e6e9828add32722a7c1f n112_5 s112_5 (by decide +kernel)
    clear s112_5
    have s112_3 : Nat.Prime n112_3 := Hex.ECPP.compact_sound n112_3 0x52aacffc56474c3973dd863301e2a52252efa2c8e440023e5776ea9e6fb9c72ba44bb6e53562946c01a278ec58a2e52e3afff239a918b79484379b924aff08e99067e97d0d687980af2eac1d256a93a55ef0b1c4ed09b1376c636cc09f6 0x29c9a6ce658553ffd7e6bb6338890b2c79fa1b9b5b8a61f13b58435db676d4b9731e1f4f2ce2f28023acd7ce80cf86079a07ee1ba5e9e2db359ff32c416046514a7b4264dd15aa72809e20057c79e1a922c4b90043af0198ace1e61e6fef 0x10baea946009b76513e3d43d665ecd4bfee19503f7766e9ba0c67c31b9a45aa6efebc9680c65c6ff8346e52cdd9a334872a7ffb04ae7823407ddd2472b2944736393569282fdcbfc155b8daa05cda168059a547e5eb690b3ba27bb704292 n112_4 s112_4 (by decide +kernel)
    clear s112_4
    have s112_2 : Nat.Prime n112_2 := Hex.ECPP.compact_sound n112_2 0x1b50c2319a458bfa0e083f42264cb0f9019e6aa091c8890c7d39f2e2b283557e90f70d2d94d269fee4f00468003a55b3e745fb05824269a0910c45b2d0ea403db67cd308edeaafbc5be97c8d005f03aff1dd402f4aecf2f74160fe1f9e37a5dfb380 0x3553a289eacdaa34bbb96d2726876bb63a7f9add56303541e559710796bcad4e17e9cb4dbab66971ee5fbb72d8dd9105d5f67a6c30d86f593c3db9dd1006b2d8a6d6f74decf835bfd3af26e2cb3ea393b1506597eb51c1b5e2d9899d308c942304eb 0x21bbb3e25b00fd22c73e92336016f3c8785aa629354cf33c9432104c6b40f454e7025d3d647a9ac99e7fb8782333f4271cc814ab299b219391acf74fcf6b5305d5918f498c749bbe4c518e380f7f0336002317c6169158acf5b548b95f3450095184 n112_3 s112_3 (by decide +kernel)
    clear s112_3
    have s112_1 : Nat.Prime n112_1 := Hex.ECPP.compact_sound n112_1 0xd7aaf9954f8f102cc2dc18eb5df86dab0bc52f3ae17250ebef1b4d0b8be4c881f2dbbf9a8410c44ba343ffe103882f2a211f22f9677d04fe03e88e48847b81877fb523e711e6442a76f9dbd30692b37c32aafb9ba913a172e397623ae44d73b41d94ed7b 0x4fb8e4e9a5d5a47ac02fddbe452ab1e63c0191c8c0e3e04b161a983e0457e137c18f5d31dc341eba3eb39569c71ffffcc79517e92ac8341e1ea82315b6a1aa2bf679662ee18beba0003e34af85d1eef5b73d3f02051d137fc7d8ebe5096344c64c0a8b6b 0xa8fbf6cfb5a1b0092bcee3fbc154ba497298a8f0f71c839962557319db02b66b04e70c1065761b41cdb89ab46b186a3e03e95d02882c4f59a15086e7555d7a57a642a3fe1491fdf8252aaea9135f3aebe6e78f02a8d0a98a1a04f7f2689e0f35ec2763f8 n112_2 s112_2 (by decide +kernel)
    clear s112_2
    have s112_0 : Nat.Prime n112_0 := Hex.ECPP.compact_sound n112_0 0x2f4ba2e26234a9b7b0dbd6a1ec15bbec5524ed4ff5e112f1dc0ae55cc956debf3039c73ecc4dd99bb4c0e062a41ef18e074291b14ac71c53d422fcbc466c7372bc8c031e0df9c8f0330be7ada923b5345b5ef3d0efe12fa3b13dcedbd1ab8d8573dcd4ad663 0x3160ae3145f99b64a2404dab21f932d96658055ec1b3fce64ba89e4f7efa35aa36f63116f0335db4bab23d11afdf60d375b3f1602a1fdd4228e8869bc47e111e1aecd06f872a3c6b648ff3ff274f3f5f4fe6075f795db63eb868a3a75ce42dd9fca7c384303 0x1d5ae230bd7c48f1decd19de39968f5e93fb38263d4340edb8284ace1526353817e5ad3c1551754a858e3f5deb2009a6215a959964368f4d76437797094781a691b467d6b12f37fb42f93fbea3695aabde0d201b37f825c92d98830d268bda3655933333a5b n112_1 s112_1 (by decide +kernel)
    clear s112_1
    exact PfA38771.pock_of 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976067693473 1084502368 2 840 [(n112_0,1)] ⟨s112_0,trivial⟩ (by decide +kernel)
  have c113 : Nat.Prime 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228038348031 := by
    have s113_37 : Nat.Prime n113_37 := Hex.ECPP.compact_sound n113_37 0x5b7221cecf72566134b4a86302a65df757b961f 0x3e4609377f9a98fbcfd33050608d8f049bcc94a9 0x31f6e6d9e9cc51e3fc454ad189bbd1fe196922a1 0x351c857543aa2c4696a02b4338f865 pc275770214608410306297695985074763877 (by decide +kernel)
    have s113_36 : Nat.Prime n113_36 := Hex.ECPP.compact_sound n113_36 0x2bfd937b7223c30a7ed2f009035f21c40d7a398832b92 0x3abacd1b584507beb1003a87f1439e124e591bb64dcbd 0x149b905a682663bc0b14b4b46ab22269da98761ad8a21 n113_37 s113_37 (by decide +kernel)
    clear s113_37
    have s113_35 : Nat.Prime n113_35 := Hex.ECPP.compact_sound n113_35 0x0 0x11cd270094b91549984db05ef07e01bc34c132d97281f76a67d2c2 0x424cfbf5c7897aa80ec9e7ce827561cb37bd623c7c2d5d33f2048 n113_36 s113_36 (by decide +kernel)
    clear s113_36
    have s113_34 : Nat.Prime n113_34 := Hex.ECPP.compact_sound n113_34 0x0 0x87c6845e6c09bb38293e5ac2d780ac8c1674a3e774e2c3d61d3e23 0x69d90c5d9996760f33070af72499708c44bf9dc753fbf682bf8250 n113_35 s113_35 (by decide +kernel)
    clear s113_35
    have s113_33 : Nat.Prime n113_33 := Hex.ECPP.compact_sound n113_33 0x0 0x10c7974093f19be25de12e981bdeba8e38e0c87290301d516633a86d4936 0xdcb291b2c3846a9ed7a7065a772c743d4c39854c514316824e85f0acb31 n113_34 s113_34 (by decide +kernel)
    clear s113_34
    have s113_32 : Nat.Prime n113_32 := Hex.ECPP.compact_sound n113_32 0xca200000 0x250ab4695c508b10a19f7558d365c6a77d5b6f63baabcdb93939bfc47dbaf5a 0x2028a5dbf1a8c6e09998a40b726f1b0be3f9810dcea1e44204bb3092c4bd498 n113_33 s113_33 (by decide +kernel)
    clear s113_33
    have s113_31 : Nat.Prime n113_31 := Hex.ECPP.compact_sound n113_31 0x64a2a9bcc610e961823bf587f9fb97e8287f14db839dcdd146260f35a43586b72e88c 0x5f78db20890ded33ff67c0b74d2c4b012e3e54e0c82f1e44b45d653977e0c7acc470b 0x1ac7047c7a38e5e543d1cc21204af6d8c8b428bf7f282b883adbb83e632500b82c340 n113_32 s113_32 (by decide +kernel)
    clear s113_32
    have s113_30 : Nat.Prime n113_30 := Hex.ECPP.compact_sound n113_30 0x452fd4b1c82ba073098938cd7bdcf86f9bda827fd3fbda1f500b92c8344f23e30d2751 0x401a6393255981c14fede2bed066db83f01904ac2e60f719b7f7ccf45f8aeca5d0fc70 0x40dd764b57234ae5fec13345336d48a5147106727a2a3aadefa1315f91aaa77b352679 n113_31 s113_31 (by decide +kernel)
    clear s113_31
    have s113_29 : Nat.Prime n113_29 := Hex.ECPP.compact_sound n113_29 0x23282b33b2a167f41e9fe1d587b93225eda1da30423a44c8ef5d27969cea05b5fbca05eb6a 0x52d44f8a8bd0a388e2a565c21aabfb8e2b1e8ef40d7cc2b978a761e0790f1ba0433f89bf 0x2963b82c2176b043d093506b32ca75f2dede31efd3f5116f9eecb72dcb6356b1e096abfcc4 n113_30 s113_30 (by decide +kernel)
    clear s113_30
    have s113_28 : Nat.Prime n113_28 := Hex.ECPP.compact_sound n113_28 0x113949bce1367fca0eaf3a0c8dba35d0936d3c51d3c2d121e693b66cfeadcf5c3a45efd546c1715164d70 0x70da00e02143ccbc4a78e7521dae241d537e0320a1ef29e4a851bf11832ec058c215adb4d1eab372fb79 0x710c0ab6bba32f4b5a609696cf23b3fa2b363c0414a53f72b84f1b5f9b95f5c59224fecbdbcf1dd479be n113_29 s113_29 (by decide +kernel)
    clear s113_29
    have s113_27 : Nat.Prime n113_27 := Hex.ECPP.compact_sound n113_27 0x2008fa8437bba8a5dc32f4f764a4314284dad7df0107985f9836b5f6735251f218d8b30ea856b2657c9b7a6c2883 0x18690263c603db45611227e642f69ce4f959e079b3bd465dba0a62a123bfacb889b1e041249e6a88091b9f809df1 0x54c56371bca0aa0a007d7c157800976f3a92a9f0b42a07ed891898f7c9f1bee354795a0b13ac567ea0a299d00a33 n113_28 s113_28 (by decide +kernel)
    clear s113_28
    have s113_26 : Nat.Prime n113_26 := Hex.ECPP.compact_sound n113_26 0x458d286b9740c1b3f23c9755f79aba853d1bad77760e9bee7ed132baa0671c24e879053e1fdc8d84961bb26258b2826eea7 0x1042883c5efee0ea98998d82281cf5b1176f42236677989dab8ad8192873d907f7a29e53a9c913090b9450302971cfc019f 0x3472e8322b037e15f652a4c3970689713e3c6bcea96f1423d61b686a00ee854b99929a43b94a118877addffca56f732ca47 n113_27 s113_27 (by decide +kernel)
    clear s113_27
    have s113_25 : Nat.Prime n113_25 := Hex.ECPP.compact_sound n113_25 0xcc4ea6bc0c4e39009791fc8c875683e763814d8eeacaea0c9344bfaa4aa5c42ba637335ef0177cee751ec367e2df5b2e4dad 0x82f7857e9a6ee9361dc992f3d33d4e8373e18bf13116c996f0de8f1f5558ae6a9dfd1de3990a59e588f041087deb439f585d 0x65dbc0c0814e5cb2ec4aec2674b01d59adb37b119976af0d3c8f378114b8a32b9714143adc253e3ac28176370b40cb851432 n113_26 s113_26 (by decide +kernel)
    clear s113_26
    have s113_24 : Nat.Prime n113_24 := Hex.ECPP.compact_sound n113_24 0x108f87407612490381f39bc38d4ec6c2bc3f8a627ac8c97fd79a176ecabeb234f1eae6a8fdff7e45e384cd9ff9c58aee7ca3b472fec4c6 0x139404647818457f855a9a82636ab78486cac4148e784c2eb5a9ddf64f3341f31af783afdc3bc09f295581b5ee60429f8d01451d27f6ea 0xc03dad9fa833f86cb7a324c9d452f5c0ce94121fbfd7635f908d6710aac8c198e499e2a42b00a25bb764311c1c35d860358cacecc49e2 n113_25 s113_25 (by decide +kernel)
    clear s113_25
    have s113_23 : Nat.Prime n113_23 := Hex.ECPP.compact_sound n113_23 0x2bd38719165b08db156e37ea30877f2421c3bda92475f8886c3b95e1cfb093539008b1f8d872cb248d7f98d59bc0b5280e7d9b91dd1f6a659 0x124a2a747e864059bc8b98ea77e32fefa964c80ab30715fb70361bb0a32a6eb82f2073a0cb8a6a72b87c50e34ce7d1a69470c51a803fe6220 0x15050f7027214ac0a664dda58573abad6b2902cd4425c13ee4d87c38dbf24c8ba95ac4e680b266aed7065c19710497ed835a730ea7dacc341 n113_24 s113_24 (by decide +kernel)
    clear s113_24
    have s113_22 : Nat.Prime n113_22 := Hex.ECPP.compact_sound n113_22 0x0 0x12cc3cda4ab2ae5c852bc752871eeec19c6c531cc7d0142bc8845b0709a233910d2c823c0bb6901aa2f52970a0110905764fbc092ba40f85b0326bc7 0x1cae4d48faeee9fec7b90f7b1dad0979eb018e206c242c8f9cd628c5d4cffad27417e639e9be82fb9fde5d5e15741617408854c480d8ead512d87810 n113_23 s113_23 (by decide +kernel)
    clear s113_23
    have s113_21 : Nat.Prime n113_21 := Hex.ECPP.compact_sound n113_21 0xbd2b86bce60a63f487af7f0f20e4d26605dbb6c6799e9d6f677a2e0a5d0feef0691a409a6324f6682db67267df3ba4370029ec5ea5afdcaeddab62fde9 0x16a3ad25cc20aa3991f0e69fa2b4c8506649fd4dfab5ba9024e2bd01d014af38c384d7af4b32c319437578fb1ce222acfc02c92f9ae15ce8fb84307cf0d 0x16df90f289d78db999d2d9d0dafb339ef7a724f73bfa5bd3d4d6b5470fcadaa1bf3335aa80ac4569b84826b144655e8c9a751308ed02bb91081ff8a7e3 n113_22 s113_22 (by decide +kernel)
    clear s113_22
    have s113_20 : Nat.Prime n113_20 := Hex.ECPP.compact_sound n113_20 0x0 0xd4ea75cedc2f3fa11fb252875d6695c8c7912a22339ed54a43f57ba09d4bb1182180ad4b7ff1a01f13b6742e65bf8bdcf5d0360b8df765cbfe3089b4d27acedd 0x1048f469ae6b84e9aac17bfcbaaf72f768382a28619f10964270ab901f68dce96ab5bd679d364601ae8f5d9757c14ab3fe091210ee72f289d5ccfe5621b0cbc10 n113_21 s113_21 (by decide +kernel)
    clear s113_21
    have s113_19 : Nat.Prime n113_19 := Hex.ECPP.compact_sound n113_19 0xac129c84a8b7f2a1bd3253266be32493dfef362d9681f80f205be507a9e974ede7c9190cd0be343e85af25e76bd2894b3e5ae8558efc5699a7b280cc932a954da08891 0x32ae0f38ecf444e0644f38c770f5634b909f26b7b534eec957ccbecdbd21f189718a50339b43fac9dee4a5bcf7d116dc33e29bd80012dd5cd2524e1f09fba668612daf 0x54752a91983101f7e9fe8993165282badc86ac826376718f2a0d697dcf2fd9e1f34598ee54e351b3fbcbabfede0dd14c256452b3ec6c57d1f46cd39f7349283b398cad n113_20 s113_20 (by decide +kernel)
    clear s113_20
    have s113_18 : Nat.Prime n113_18 := Hex.ECPP.compact_sound n113_18 0x0 0x816eca001cd6f4bd611a106f04181ea1e5da424d03c4dff8dab768c2be6012a91a6d3b0f293ceb05bf25c0f7075d2a817be22496b5ccf428721b99d2198871fb6f65076 0x10cc6f1d79432fe9a1e814a1e553c20f2def4dc26e116ea78e9cec7e29a810c46698690c7311094170a93362706148ae7f56c8dfc41ba4dd23014e03259d2eda1bd71475 n113_19 s113_19 (by decide +kernel)
    clear s113_19
    have s113_17 : Nat.Prime n113_17 := Hex.ECPP.compact_sound n113_17 0x1fa7a982e1ad2e15e722095d9322d68d6115fa40853cff6464508bd39e080cd9495f1936a64af2158fdff00638300fc8b42a0672e1069d23eb03705a88b524ce6a42e0fead 0x51fab37b2b0079837d73f344ee8e7b1cd888b7aa27069a2fe047afef611f63e852dca892e4ce921fefec69935a5a6d1c0f3608f6b6c11f6787473897c4a87b46b53732a5f 0x11abda9d58fa03c8aa1542d7f546997c491c67590b49acca78754a27e39d27e11d373d2a08c4b438ef1fe0d12a855553b2172cdb7986aba40436d67b6207c5d20f6c1ec29e n113_18 s113_18 (by decide +kernel)
    clear s113_18
    have s113_16 : Nat.Prime n113_16 := Hex.ECPP.compact_sound n113_16 0x0 0x411ddfac164b2ddd7e42d98632695fb9a498075a5b8da242f770638fdd27f0c62ad191b2b9c139aecb8e68be8f71d666f805003b7f9c18439508a62f61b43274a3076a1410b836f9 0x790c5a2aebc31fbea743a7c550615d84b8a4a2820698e1fa9fe8f44e144fd6057f8eb816568e47155d62d0ce7487c5796524b40e0638274cd201a8174126efa329767aef395a4acd n113_17 s113_17 (by decide +kernel)
    clear s113_17
    have s113_15 : Nat.Prime n113_15 := Hex.ECPP.compact_sound n113_15 0x966b4e4d238ae5099fea1d5b33d2d9bbf42fdf90512b22f22f173ec76fdc8d0db06dccc844a5cb7245b73111fd2a81a2cc2d9263b838af9af40e4300d541f020e05995a84f1f2e48c1e 0x7ce86260d6e58273ee5753a5d75a8d2a24a4577734517c20c2cff7a83b0fb35b6fc99e48dd18bd514c934483a0698b9e614da30b7b25b52c020d0995c213c707dd31e4ed76d2854d8da 0x93cdba7362e7f1cf4655595c328be43c8fabc4a7ecb9efb619d4dab5b2097eebffc5d519b08f7f80e5bf567f7673169cb51e6ecf816c1e8bc0039da96e992198601a22319b9a167dc14 n113_16 s113_16 (by decide +kernel)
    clear s113_16
    have s113_14 : Nat.Prime n113_14 := Hex.ECPP.compact_sound n113_14 0x4d1fab13beb69d014c70a029e60ea6876cf8c83e10d58818c6d3b2715e58200aeceaddf6437c371e18001c4b84c57f0036f3e74dd5e54ff44e20b9b5fd7ce6665f583f25d4b835043e411c 0x8250344a7b64ef79ab2d90fcd1d2f4f0162e2b716adda13a582f7584966d7c4ea457d235ad87b2271652e91d87d95516192b4b337baa2ca3706837b1b5335daf1ddd6cd3af8eea5476ce95 0x16095205db15bba747bb8b053f7aee0a71dbc1c4c77b27b3f14dad20354047e43ae15995625a1a3ad3ed28bbba8fb21de4699d9e19a6228e0518a5b6facda0fded8e2aa5a1c613692a92c2 n113_15 s113_15 (by decide +kernel)
    clear s113_15
    have s113_13 : Nat.Prime n113_13 := Hex.ECPP.compact_sound n113_13 0x9c5a0e3b1c0d15cba13873671ed8632bad75495e55eae0e91f5740afce83c1819422fad1cbb65e17e12402133c823103a7f054d77038b84c26cd6d334ecd94b4acbfaaf838ddf01d33a9596 0x3f21ae9c0f872b8ba5f7597362950f8110222e7f410f145b35d8d8f563b387a5cd0ec1469bb7ee282330363b3ff921d817104ec4fbc35b122f8298f3d83ee689e281aeb0561a4a5bfb164b 0x83260e4004816cc0428f987676128e1d13b787881f01d2958bacf55fae9a4150583420c5559f1c3db315f1fae4ee61c660f0e81d53bd93068a970c3fccbc93cff3d810b42c0926e3e34a59a n113_14 s113_14 (by decide +kernel)
    clear s113_14
    have s113_12 : Nat.Prime n113_12 := Hex.ECPP.compact_sound n113_12 0x1 0x2898102c2201caa42ee3efbe13ec9a5fe80ee56044ffc4a052f67e06f627c5568d36a8c0a436d1549865ed7d1e63b6e79ae7c0ade8881cb0ef1d70e57c0a1f0fa096626a574819ccfb6f43a3ecc4 0x5c3670d67b184806e684aa1db3fd677b76ea1c2944f7072611940c80a090097b939257559cd50ce30ed04a47772612c87e3f750991f3e5ca9099f6e368f0ade79c334d54565ab1fcb43559b9253b n113_13 s113_13 (by decide +kernel)
    clear s113_13
    have s113_11 : Nat.Prime n113_11 := Hex.ECPP.compact_sound n113_11 0x77c8c66dc42b0eb789dc46415e079519db9a018e2dafe7509195fe527c58805205d784608cf6d3184f823f33a059c51b9cddfbef4940e18808cbbe9e874bdbd5dc258cd81f3814c86984794073ea20c6d4 0xb55772475164c53738c62acb7637b2c273e48a853adbdadcc5c6576da1807723c63d9fd867edb2a1d9848882c19302a71a404515b8920abbea4c810ea377631f4c416e9a6b9ccfb8cc408eedbd7f7a818a 0xb8509bb2dcc4d0fc42fecef7178b495f8be01758a2cef241bac9d0bcd7aaf7962ea9c81d4e9e691c4ced616324867d0bf4edcd19674b227f9ab111ccd10bfc3a15a8ec739144a04e63ff885fd67206a065 n113_12 s113_12 (by decide +kernel)
    clear s113_12
    have s113_10 : Nat.Prime n113_10 := Hex.ECPP.compact_sound n113_10 0x11942fefff6bf2865fb168606fc64d6d71dbb3aba7579a250b599a4e7fd94501e383594e15a334d5f2b3651a787ca35de34caa24adeb34b1df9cb34cc0bd50d2e86785f62799c16aa3b9fbb85c94a9208ce 0xe002d18e3f6e375b844ebe5148be734d502434e1200f6a0c8dfc7657efa586c11f60c3d2c58b4b8f95e99a1689d438a8d2e55548247c7a3392cc3d65d13771f523f56165cfaba2ac6d4bd01893820ef90d 0x4864e4a1b4c3cff678594258ee071218496c035841183bffc3f194d934cf9437be4ca3906f4c0cfa41ebf57ef992366556f80d3431d3dfbaa2037f30433cb878d5f62553301daa9dd66a24c460d1d8ce4 n113_11 s113_11 (by decide +kernel)
    clear s113_11
    have s113_9 : Nat.Prime n113_9 := Hex.ECPP.compact_sound n113_9 0x0 0x2020840ed9634336a5214cfe3b2556e23b6786920d4f5001ede3821fee2452da7e16817ac832b67a131f2853c9ef94f2f257ef2dc2e9869750f10d578f71a2e83a80938481be6c90e022584ebde6a9e6cbb0 0x22f98a6749baa9addcaee48514de60707ee9d005421c740032199d5125630a7a53ad08d6c6f8093ba951cf0c0f391f0afae2eec91b7190597a00878fc45c1e557b62bfecc884d706ef226a1221efabf6c0e4d n113_10 s113_10 (by decide +kernel)
    clear s113_10
    have s113_8 : Nat.Prime n113_8 := Hex.ECPP.compact_sound n113_8 0x0 0x2e8aa8253a28c5ee28d7d35ec349eef4aebbe908de4747b48fab97d2941655454d7a7703e66c0415171099bef2be3d6bc49cdc10eac90277b0ffee6aff6e32318afc30c862c01090ed6947bfd792f86ecffc8a 0x7a1e355f21b99d04dc7e425f49281d3243e821962ce2aa08343f61553f5a075b03b93b7d25fceafea50a748735ec814666432fc99bea5130b233073db3245f8fcb022e964b42717b183bde32c615b4997104a n113_9 s113_9 (by decide +kernel)
    clear s113_9
    have s113_7 : Nat.Prime n113_7 := Hex.ECPP.compact_sound n113_7 0x19090b339ac9f63146e1d601499e6c21523123a0fdbc662041ba92f33d8b2e2a09c300f5c2a122d4483256f392936aed4301855c648329b06eee219e95af4c3311a7f83405b766dc2f1c575889a61b22522365bca6 0x2cfb734ddc8948c5c02fffc19a54c63f4b4fd8e99e291671ae474b157e7e9533aedd94914820838526cf1ccce756e982e03bd6380c28a7c4e26c353e15968993a1e674e95e5cd8a18b4c9b39eeb4559768311e1974 0x253b1210713b12b8829be59d4079cb3c102aff0dd087b6116b8579aacd46ca70f5153417234f39fbfcd81a96ce37f4c13de6e4a015887e3bdf84c28a1e90bdd4c0cded5eec82b02e69cf3295da2c2ce24f2dffbc6 n113_8 s113_8 (by decide +kernel)
    clear s113_8
    have s113_6 : Nat.Prime n113_6 := Hex.ECPP.compact_sound n113_6 0xce7c62dd87bf6749ab6e60254ada19a463eaa8141ebf5dc1f68e62a3c749c1abe59aab769578d2dc70fcafd7f0000db7a88a7e31cfd54d1475425e0d2bc0f096775982966f22264df455817ab62c85996a63179535ea 0x1ada26bbfb7df544e23e426408f73459dbddbb9c6babb5b80cc4721a51358469608f2cd7cd4ff867a0a3ed1ac2b23c1b35bcde4461e8efba597ab98cfcc941a3de2f0ffa880b78a1d6262c90e262b8b9356fbfef11b0 0xc7f5a14899265f55fabbc6353f9482bde5a0d498c5319072dac3c4d4bc6105140cba4dec275e90a546f493f1ae074f3520d73c9668a114d394ef6bc8cb5b51c00ab851509ec59a472c451b4441b8170fc685fa578018 n113_7 s113_7 (by decide +kernel)
    clear s113_7
    have s113_5 : Nat.Prime n113_5 := Hex.ECPP.compact_sound n113_5 0x1e31d3ae438264798cd48c31d33aba94045cf4a5c407cf8b3f57b44209c3ce010460107345b7ba5c9742abb778f44c478d99fcd4a0b07e66e68d3bc966e0ac7b878b23df20478597bd5ec68bba86d10b1d15d74a916c43f 0x3facff963897829d6c7b5a1c09458edfa42b0dd2e63d762555b3912e0342df185f8bfe9528dacd3f0b9f9fdeafdc88aa084b523bae029df6de60fa1e05fba457df4552efab2b3d1ccbed1f495a2232542ae0c5e12273feb 0x1ebaa71ddd514517c47b3d51e49e6786afa949ca379c997be81cdfa1044f6f376237fc3243ff5cd30322215301f57b89400747e87f55b3832c70b28ace42c46d1b82b504118903f36378f0bf3f914be3adaa82391cfa899 n113_6 s113_6 (by decide +kernel)
    clear s113_6
    have s113_4 : Nat.Prime n113_4 := Hex.ECPP.compact_sound n113_4 0xd9c5315fa310eae43a89aa178ecf42544c3dc0a75b1bfa48920eca28a53ac738a49e959d03ce226e33bfc88ae0fe03eb4356874777ba1a2326f38a9334b0267ca988e8f62259a3848747f31c3045e3aa89ee13ee14c0edf97c 0xca102162d9c0008ed500e7030cedeecdcd14e85acf2ab7a9865f4fba154ca16a84f1b0f3d943d14cb1729b54cf07bd3460958dd45e598aa2347cd492ded315a3bd1c87fe6d7f910c5dee42a0d5cedb8efbbea6a1bdc2152c6a 0xa3466cb1f83a32fb318ae34583ae18705f4c0f084aecb021923736448b31dac925a9d99ad92954a34b3864dab02b8e2cd3d5a65aa485363f4d8fe4bd89bc8371703a1de31a90e5aac02bacb1150a9c37ebfc4269ea63d760 n113_5 s113_5 (by decide +kernel)
    clear s113_5
    have s113_3 : Nat.Prime n113_3 := Hex.ECPP.compact_sound n113_3 0x48f0e66a6b43cf946e2580ee1ba38ccfdfeec2a802faf24d88b7ee66b16412f78599008f3bd6e2d4ab72fa4dad6870cea15877f8dd0c17701b0099683c3a8db17077e33b20e9bedf9e74fe1964f01db3aaf200259fae636dc03f849da5 0x25e6c00d920f918141e3485189bde29d70f4e2d29541c71c1db7b2510477361361c0f4c3361efcd90967f56c93dcd9535c2f37859b8748b0e9573368893f7e68d0306de5c7a182a75c10742e6ce85c2a3a305e13c426cf3612e1f2e91d 0xa014e65956c485996f3610286b1284d1d865a821ccede20d0322fa58810375c5595bb7af6d6c033292a30d92361c98455c243ce323dc207b59617ce9e69d70c679995c95e37534343d2e90b47b7519a7c69501204c610a5ab51dc93cd n113_4 s113_4 (by decide +kernel)
    clear s113_4
    have s113_2 : Nat.Prime n113_2 := Hex.ECPP.compact_sound n113_2 0x1a252bfc2664d82573cf2af11ad74bc26dc66efa2e4ac08f1cc703bf093a893f40ec56b9e9bc0a8aeea028e48d6971ee3a5724eeeb3500f57ca54a5e76f32369d1c04b4774abe1e583880eca4f11f84e5b2ce8300aab30c4152e91da9f436 0x14f706c20733cf75ebc58b46f7152d1652033233f0d5e96fdfa1c742ed68b14457d2a97bcc26a51f269364d95de1280e9635ccc42e2e99a5b2b7fb50afa902b5727824287c1914b13cc6ffd2ac83851fbc778c74dd6bf8b877bf6190f3fb9b 0x19cf60f1b4af3c8011b3c5739fc0fd9d06699bc2ddcf95c9415e6bdb4f4afa33e7432156e285c015987c2908856ee6f2830a867555cebb9e55ef0b7d4b849adcd04b4f09e06b0961216c444cef73563b288e32179726fe050b1310205c6d42 n113_3 s113_3 (by decide +kernel)
    clear s113_3
    have s113_1 : Nat.Prime n113_1 := Hex.ECPP.compact_sound n113_1 0xd0d06bacb533d6834baabf78c070aa950bc9927e02de7a64890bb4211b10fab8942a8215fe7cec6bca67cdabce21fb51086204c2755c027739eb2fe980543b539559ed285d597e2664d0ecf28770b3d7cf3a6f1707af33cbc0ed9d79e5d8e943c43a1 0x6e1aea286c23411926a449f6048da0c066a40eab8e93a2c87e7ebd23c2af0b4448fa4b223b75903d9fd5226f0a506f1d8ec5684de8add46aee692c243c49979c981eb0c6804d41101ac0f1609c8e93b56c3989cd4a7f8293fc043826c7e09befbb699 0x8568e39e6d64a55db6cd1c1ccdad513151000696866e0b9c3eea678f6087c959816d0d0a744bd6884ff51a35f829a9d7ceb96f835fb260502085ccdbef7e6617147fd06779966382dc068ddf5db814f7faaf3acbde41341fdbf62f1ffc1980c197503 n113_2 s113_2 (by decide +kernel)
    clear s113_2
    have s113_0 : Nat.Prime n113_0 := Hex.ECPP.compact_sound n113_0 0x1bfa48c9381835c7ffe99cdef102a86eefc00e2367a8e8748bd7a42ea6851ea3ae8411056be4a35a3232b7efbaa29010dba85294fac4cb44a11be297bdf0c420a683a3df5bfdf64772c82b26d270ccaef319e1ec4e8643facf3079aca43d98b5fdbb5451d7 0x1a20e56e6e524ef85b1c20e196f759de8f0710c7df2e02bf76ad885e6a43a209cb8d3eb1acd7327d8957104a570783ea176b92c471b205ce84be8e13facd54661b23c2f3a56de43e4d0b5099d044e2ea0c95d1ed7bdf0a41c32a51476f34d317063b0e8f65 0xf1b40272b58e720df947c645c486c21d1b1d3d2067c8edaecfdb51c8f4fc44faa41ee448a81921a103b639489f3051d16026b85d268964d53b424285510c5ef2c00d15f058a09c330ea8faaeff20b48421211a9c44a2c3b585e95229d30a613d001a6caaa n113_1 s113_1 (by decide +kernel)
    clear s113_1
    exact PfA38771.pock_of 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228038348031 23366534321970 2 850 [(n113_0,1)] ⟨s113_0,trivial⟩ (by decide +kernel)
  have c114 : Nat.Prime 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146750764149 := by
    have s114_29 : Nat.Prime n114_29 := Hex.ECPP.compact_sound n114_29 0x0 0xa38e24f689357a0f97a7b0c38f850f67c7 0x84a81d732d5ed1fdc6b6e0d2a46d20d4923 0x1e890864aa6e5d241fbbe36bc3d2415 pc2536772173625356348016167278044062741 (by decide +kernel)
    have s114_28 : Nat.Prime n114_28 := Hex.ECPP.compact_sound n114_28 0x0 0x1fd56c115d7097300b37062dc0f4d6424892 0x407531a5fc793297f82f85fa3f5d9e77f23 n114_29 s114_29 (by decide +kernel)
    clear s114_29
    have s114_27 : Nat.Prime n114_27 := Hex.ECPP.compact_sound n114_27 0x0 0x12e669579f1eb0c067fe2a7120662efdd421db7 0x11578078dc4df903c98700d8f6db21f04abc168 n114_28 s114_28 (by decide +kernel)
    clear s114_28
    have s114_26 : Nat.Prime n114_26 := Hex.ECPP.compact_sound n114_26 0x476b3a4aba76499258e7c14f0d2056b00542d044e64cab708 0x4b90f5e4b343fb9ba9f96230188b7f9b0b29895141c5cafb1 0x42865e25b2a5adc04564086373e19999a4b6fe71c193a52d9 n114_27 s114_27 (by decide +kernel)
    clear s114_27
    have s114_25 : Nat.Prime n114_25 := Hex.ECPP.compact_sound n114_25 0x0 0x701713e676a965ce9d0e373f47ac1684b412d4293a75cee78f0fe48 0x4a6975903bc654fca018f3958b9a7071889ca61fd8017605826597f n114_26 s114_26 (by decide +kernel)
    clear s114_26
    have s114_24 : Nat.Prime n114_24 := Hex.ECPP.compact_sound n114_24 0x254f758e46065426a098ecdc4d474ceaabb46ad823ff8f347f41364b87a1 0x1357730cd261e9f3a7f68aeecf003490d4c97adc36c677aceba926f2ae3d 0x10a3ae9e12ea868c23723e2cd030f7b1e324ad32c70cbb7458ada161351a n114_25 s114_25 (by decide +kernel)
    clear s114_25
    have s114_23 : Nat.Prime n114_23 := Hex.ECPP.compact_sound n114_23 0x1 0x192d32754314203b2fcd5da451080c18d34bb67dc6827b329d010b93da3a0b498305 0x16b5ffd98304700ec30a49cad7af1c17c9de980ff86e5f42b4c46aea6a22daecf4b1 n114_24 s114_24 (by decide +kernel)
    clear s114_24
    have s114_22 : Nat.Prime n114_22 := Hex.ECPP.compact_sound n114_22 0x1 0x1cfe7ae62a30955a1cb3a2de9536d084ed4af9b2c33f9e8469be52829fe29951a677dd27a8 0x3c5e787d26037da8a7bd70bd1f8a4140397a3ea5e8213841d8bf338a62443186feced2376e n114_23 s114_23 (by decide +kernel)
    clear s114_23
    have s114_21 : Nat.Prime n114_21 := Hex.ECPP.compact_sound n114_21 0xd89d9b2debe5db1cf2d3b87f93e3bcbae812257291a57b163e0101c3a500974308b2fc0762f73d7 0x57ffebbc91fda5e16614ae03af479e3bce01f556d06cada581149aad6776dafc5ceab3c1f586ed8 0xc4d668625b43f60b0564ea9e7d3ede9f244f0ba9c72985139f43fbda36254bf0d643fb472dcd14c n114_22 s114_22 (by decide +kernel)
    clear s114_22
    have s114_20 : Nat.Prime n114_20 := Hex.ECPP.compact_sound n114_20 0x0 0xd26b3dc7f929da13ece0eb750b78a3721a7c59dbc71351937d94c079a3f5c2e1615a2daa62a561956ceb 0xd7dfe634b54d8bca87cd18a33e54a11e8e4d8f1df90b9bf1b0a1f5752869412f54ed8c5d8d6af73e3ff0 n114_21 s114_21 (by decide +kernel)
    clear s114_21
    have s114_19 : Nat.Prime n114_19 := Hex.ECPP.compact_sound n114_19 0x0 0xd656584d9af9c1b5e81f8cf335f34342937bc83336a9ba622424994a2767d184103d5fb5252791e24cb1c7b4fd 0x34d7e06c26b5b46c83e31577ed8e2fcbdbd05f3fc5804273a97a5fc08cda85308a2c1fb2c7b3c0888c12decc380 n114_20 s114_20 (by decide +kernel)
    clear s114_20
    have s114_18 : Nat.Prime n114_18 := Hex.ECPP.compact_sound n114_18 0x284adc4b17ea5f1e26cd4463888a301920e2f2b79cbfe02f71d1c5f558cf27190d551404e10d9cd99cb4d00f51cd0ed8ed9cf61 0x360ee08bb11414af803d5adabe3dc6b9b04d1795dff4eea15e16b83e7c0c0327486b18333ba1579ed0bec5aba73a689eea50d1f 0x4e86e2157266bf680d3a3f4b7677675a632b2cb13507fef34052a7f3386309caa67862e2ac382e098f6365711c806f55f5de907 n114_19 s114_19 (by decide +kernel)
    clear s114_19
    have s114_17 : Nat.Prime n114_17 := Hex.ECPP.compact_sound n114_17 0x117cebe8a83abb4fe0ac4002e35c8e7ed05e70dc9bb6debac07d7cc3d946a7699c71d90fa993f73db405c54b3c708fa2e1c6f3d7d6087 0xf2c6610a52d9970597d132fb3ab237b033eb0db01764851fe8b76597fe10c65693ac14c586310219454995a783f17fb91864bf09088c 0x1a2b746a2a999f09af925d231812c26ffe024fbb3c333449e198afcf174b85e32cea821100e645ff3529796bd3a3bc555a85a0ca73ba n114_18 s114_18 (by decide +kernel)
    clear s114_18
    have s114_16 : Nat.Prime n114_16 := Hex.ECPP.compact_sound n114_16 0x5f6b89f144d550c7a3de43e1846e7e1f8f2388241bdd0c4b1c3a77f8167b0a146177f5f7462acd2c6f054b0b39460c68e9744e11b906011c1 0xfc277f2c79b008d6981c5fc274705c58bfd72ec5a2d6b88e6e8980271de213859ae6f228206487ac73bb4049baf5533335a481450341fc83b 0xb32d97409b32885f615eb9c30e38478ea782f9bfe56c499d1c36a90a16508aaed646639d9a499f95ae522ed96d6e2cbdc71bc379c525ae779 n114_17 s114_17 (by decide +kernel)
    clear s114_17
    have s114_15 : Nat.Prime n114_15 := Hex.ECPP.compact_sound n114_15 0x4827610de3610f86bd0905b4d9ea8cdeca7c2b5026cf448309365a84e38e7d04759e85c60ef574ccd71b3a17455ecf9bc821436dd440477f4b 0x2be4faa1340f8b1beb2f22520227ff467122e162f07c58b48ade04b90ea34a07faf263212ccbb0ef9b6bd43c1a6bee9b80c6d3f9e73f017a91 0xb751898aedaf36e17876a3cd2530ca8c245c738b1991df0b7fc7c936dbaaa62aea332bc26412ad75cc66f496d851458a8af5d35704f48ba5b n114_16 s114_16 (by decide +kernel)
    clear s114_16
    have s114_14 : Nat.Prime n114_14 := Hex.ECPP.compact_sound n114_14 0xb14799d8c0fb5b8af9a16bf22f6b19ba7f01a0a5faca6d848f790b9f317a72b13756e7f158d03f6f8ed612938deba75afcedbfcb4eeb0010eb748e5137 0x8e1e46669072eb1cc55ec3d532240525ed0924db6d063048758c4b681e71fed03c9726e2cd21e53048ef0326bcef641f6ac637fcc8fcd0558a51fdfeaa 0x1201613465e3056ab99a87f7a50f5296e1b6408c59eddbf7ba5952203b80d4aa656e06bf982032f2b7912d7ad6e0fae542fd2bbe78f1aef472c625b500 n114_15 s114_15 (by decide +kernel)
    clear s114_15
    have s114_13 : Nat.Prime n114_13 := Hex.ECPP.compact_sound n114_13 0x0 0x150b4f3345b26e571ee3374809c5db15e6318b20f81c28beff8bbe9da6771e66bf753c234e6e3948f65daebf24784a8604b5b0cc55a275046df19ab1eefb1f9ab9d6d 0x36dc8d1298157c0cdcec90c86bbb8613cc888ac276e574cdbe14407e6622765bcd47f7635c546fe38406e2f7d601a2fc23efa5cffe42f6631227b4e3bfca70fabb54 n114_14 s114_14 (by decide +kernel)
    clear s114_14
    have s114_12 : Nat.Prime n114_12 := Hex.ECPP.compact_sound n114_12 0xb8bffa5d6d5d4387bc7185685a7da52b1d69afad98858334ca1f16733fa13d7d30ff124ce08a3607fa62c6496093ad62da198651dd81dbbc8d941e5ddfc6579cef7f5f47c 0x244af66c70ff78a1fdd3b3058933070ce599b0d66d1ff46f362d3a605cfdc35e449b43511c17498281d6ff9a55f8cbc8b42da37ad006d1be8c1b24878b1c0a06e7f042a390a 0x1a8505e2a999cba009de3583cb9246d3424556003b596f56c10e2ba4f1a6f5b64686da410fcadfdd040121fe038d39446ebfb81f2f6e6257b5701232519c87c784b333352b9 n114_13 s114_13 (by decide +kernel)
    clear s114_13
    have s114_11 : Nat.Prime n114_11 := Hex.ECPP.compact_sound n114_11 0x13825622d001e6fc3f899bf8d53f3eea96ec81e48dcc4a71162032efb33f5bc35bac480226e0fc3d1d7e4b92e9d0485acfe038137f2b28b533f107f1448fb499acb3a5f725d54 0x8de9e6859dcfce7adbf20252e241fcfda7a1323162c1d6387954eb15b212dd61af062a42c75e1f26040a847460c6ad4d0dc1fa46a9a8f2a125890adc2d569164b4591bcd7f50 0x13861db8bc1f3d3cade3d81e71087d055bf6a3af323e79fc9ef1c1a137894bf0482652f2d0e0228416eb878daa1d0b708a2126df73deb70d31388854fadc7941dfb340e8f71fe n114_12 s114_12 (by decide +kernel)
    clear s114_12
    have s114_10 : Nat.Prime n114_10 := Hex.ECPP.compact_sound n114_10 0x3313a4c325730d880b362c53138b8f227c3ede9b7e9031aa387328945b0a863c7e019a4a3724cd43fdc3ea30c58fdba13c88c1980a2f1548fb392f95cad8d13ca0d5ec0f9a8c0e9cad30 0x10538db80fd3642329ef5eda1c91f673414c1267e3a5e1bbe134dbf56125c81748820ff0124a4ee8ef22424b58c2c300651ff319d0345687805a66f92322d03e8705d990ac2c44983e7e 0x2c80464c9995cbd80b91c34021b620a39566947a1eb32624ede08a921c4068e46d47ba71e1d9bca4eb0746d87552f92f4a3f2f93b301ea9221729fc26884fe886cf05b6a4a0f18079f2 n114_11 s114_11 (by decide +kernel)
    clear s114_11
    have s114_9 : Nat.Prime n114_9 := Hex.ECPP.compact_sound n114_9 0x1013972f239d3b576fed47467dabaab821000cffa1d1c5c8f7c99b17208303ccfe0e16c07d4d642daffdf563670df69bc46ed7ae1555232e258d085d420b3ae8349a90549d088add76b69d23 0x91db03d69fdbb62c23baee463bb373054f61af7229eadaa70a91074ab27910383261ec9dce49abda1ac068bdf4265dd2c14764e0c9e3a07523a6b678a0a04cc49036335d7ff1a6619f4892a 0x2e7e28f295dced0d2681ee346bb27de314fb6ba2ffb214c8e160f21d7cdfa75055c8e2f8c366adbc6e5bb645cccbd1c524f40f9038fbf906ccd06786489c33e5671521d57421ce07c5fb149 n114_10 s114_10 (by decide +kernel)
    clear s114_10
    have s114_8 : Nat.Prime n114_8 := Hex.ECPP.compact_sound n114_8 0x5138f9f1c88e7faee11b69f9c32b2da403b9a1ac042d32a236e22fedf7e1eb53cc0c6e32c10edb9832977b64d4c78032fe551a497c4071dcb3b3ac41468cb7e3388271690e4be79d618586a8f03 0x33aac4e95b3e4d30e4e012e8c6371ac261f81ad267e48d380b09f641da6134dc87af69c5bd744017095ef57a452eccdc3a8339a13f60dcdd3ca4287b55ccc0ff7c8b44d40af2688b75d423710b1 0x1cdfaafe7145c1bfb56aca45ee558cddad8e0302c6210f8a993a6afc17c7b573b31869556be2371f49d206132eef394182f076ee89ba3fcd5eeec4298bfd29ba7658c8b6688b7598041ca0dff90 n114_9 s114_9 (by decide +kernel)
    clear s114_9
    have s114_7 : Nat.Prime n114_7 := Hex.ECPP.compact_sound n114_7 0x13aea27eb3b22620d363d3adec44da43533acfb851dd824546ef6352497e9d1ae0ac61c76011ab54c8ed3ff0ae9cbcd6e8cc26c13614b4e65a4710930f339d4c727497fb3273ed00fa7a1c048d56 0xf84a308115721203b43cbd1f85173a92353083918206eb710fe673886c81a7adb1c3d3586863d9ec0cc1ea637a5ad1c74f382af745f8bd0c951ebd3127c94385709bd42f379c22852706cf9ef9a 0x124b16fe9d06cb575f15e380d9279a6e419be58950f61e03cc3b39815eb47323c0758ae6b1d2530d12e58a59f8ff79312008660b4c1adb8cd908c2a32beb163b50f545a027ceb1fdcb164a7ab068 n114_8 s114_8 (by decide +kernel)
    clear s114_8
    have s114_6 : Nat.Prime n114_6 := Hex.ECPP.compact_sound n114_6 0x3facaa64d0f33724adc8533af881c5760499099844ab82be083e1ef984712b2da4ac7b7fa6324c293afdfb00c9e0d12fe38a0344a3197b3d2cbdb286cf7e450e7ac5e426dc266fe62aa7bbbd78d87d81f 0x23e41380b1040ff74d530cda812d9a2eaa65e22b53af70d1acfaa5a8bb9c18fbaf94a0cea8820099169974970fd542800d839218e2fd4036cf24d81a995c992fd44cf20f1b8f2132d54a445fce9e8d857 0x271500f558812c559ca73f73746265fe7bd2b81a5619108535c33406bbf46112916ea4bb66b2807411b5b7e46d463cc145d49adc2ec000a4c340d67ce307f384cbfb9250d2cb54c1003390502a9557a61 n114_7 s114_7 (by decide +kernel)
    clear s114_7
    have s114_5 : Nat.Prime n114_5 := Hex.ECPP.compact_sound n114_5 0xaad4a4c9e033e696f3d05b3d55baf98f349b3eb22b64a0c60203f49ffa46209897cdaaa3cbede0f08b205b09253a6dc54c8bc24142d26615d62be4f2b317b97f5cc4a81e251385d5be00dfd537fcfa756c230d 0x3f21149337398c7a60391d8e53736745b069723c89236f00b2e3e3608ab7a647516df910336bd628d1a803d7986f9a346a9ca1bd620b15a6d08a44cb6a2d6ed46b61f00a63d30f06de5f57e75224bc66a73375 0x33a09bbc4dc4dfb958e6af6e44a3ace959bedac5cbab74857f4a55cbe3d889198d7c6f16adecc286750a4e2eaec253e90d42eacfc0be5464eca90b947f59337e96b0d708ddb896cdac5eaf47912c9e8c33b0f0 n114_6 s114_6 (by decide +kernel)
    clear s114_6
    have s114_4 : Nat.Prime n114_4 := Hex.ECPP.compact_sound n114_4 0x7ec1b7ab6490ce3a73af85d10e24cd84dafe0e38d87b5f7c8b8c461c5cab26e2a090565e86159a2978dbca55044848a57b050c8f5ccaf0bfd2c5909c7f6471e273f2490c522afcb4429b1e1e231fd1d800bd493cfd39dd33 0x2b2e82f1feef1c7b0098f4fc045f09a331cfd41a2e339fd753e41fd2513bb8866cfd70913c0bd1d9d68b1db442a4533cddce5238cb51b94e855e3d1a4e3b203c4523c2a7d0e30b759953aebfe028ee00ee395391b58300586 0x3e2eb3024d75b6d0ef4f38cc536a355f5738979ca6b43b78071cd31ad3c6696375bd36880da98c54c181ee0df5fcbaa1dce86f0126c30dc1c43e9aba2f89c8d1fae0951637bce8ade0f940e93066ebef2084d4f3fa0018d9 n114_5 s114_5 (by decide +kernel)
    clear s114_5
    have s114_3 : Nat.Prime n114_3 := Hex.ECPP.compact_sound n114_3 0x2c184fdf58c19106f8341d2ba7dfce84a5b0470dd988a8cbe3c5f475ed897498c1010c14d60f5c224ce8ee7027ce034dca38588265dc6e049b0ba17157b4577e67e33c463121067dbeab37b10e4f92871eea8ef64d32eb0a40a7 0x645047e5e8663b24b62f3579eb3584191ac25faedc1f070f76ae9f4a26528a53cb673ea783d85023f856cb96f0890157d5d20c3850fe8f1c3c3d7676ef7f1f163dd43fefdf4131e4b778d42f9e33b01b85f40567b9273cf49289 0x7ac5c90d301a1398d85080dd705bfc95fbe54b28b941d5d8d8d58c053ccfb343858cc21006bb1274f3b388e0c27ff4c8d54b693bafc7ad480bbbb6e38ba3aea9e5d812d6d547106cf131f8c887bff4d6e371f161a5bacb73f8e8 n114_4 s114_4 (by decide +kernel)
    clear s114_4
    have s114_2 : Nat.Prime n114_2 := Hex.ECPP.compact_sound n114_2 0xa7b75b0f0220a0861b4079e5eeb000945c1b2804f8363a0fa0801f6f3c853b976432e80a14dc21b6a9c5486ab29b850a3c8decce4acbe869c2ed9619a7da8b4df196b6ffaed3cd255d84719d1382ea4776e17cd033ace46d725a0ae2cf77f406d 0x1ad8d1db97ea27e50d36c834334eba2e121eccff19bf71d87c86d9f11672e7aea2258499c62dd2c5ace667402b1a112f3c3fc39dc15820cbca991812cd671c098f958705509cd1bd1d8db203f6aafec8c81ad07438b3aa77fa388c698c0505ac9 0x721d80c15385d328352d5b972595451b17da77a0ea50ef1926dbed2f0f9458ef45a07eff16da7a43e805535d0c93ec1d5e677cd2d36f2d55292de466b2039bba875829399d7a485f9ee4b1d3433bfa580fef8d7a30d48edfc14491c70106ca39d n114_3 s114_3 (by decide +kernel)
    clear s114_3
    have s114_1 : Nat.Prime n114_1 := Hex.ECPP.compact_sound n114_1 0x4e750a26843200c187e00521b92991b2a78d118f9bb026be30603a71d28683aa88038edbc190d1e6603aa0879682d3e941a08a963b141ef1ba98ab3cd0c3149f271884fe3ec3f62cf04c53349aebb5469fa23a052fc0742c251eb09d5670651d9d8ec93a437b6 0x594a56e9b3b19a915ab0207b0fff0e528feb0efd1d6c6bd362f91c157c3e0d174debbaeeabbe209b72b723f5a34c239cfc6bce5f8d51e420bb1074c844247d6e173a28de9f94673cdbe3e3e45b4ffc0fd5284daea8418636e4ac366d7d764f75b2ddb2e78718d 0xb08cd6c7353143293e544ae88efc1ed9c7dc9765a370e71ee7180026859f7ac0f4c1faf611e43367e49c8da7e6afc84ac9e637f6e6676b56d8aa5ba416a4cea376422e58c941c01c146b040906a8ac7345cbd8439b2f507a059a91f7098ccb3d2b2479439f12f n114_2 s114_2 (by decide +kernel)
    clear s114_2
    have s114_0 : Nat.Prime n114_0 := Hex.ECPP.compact_sound n114_0 0x41f398d984a10cfc497d5a0ecf1098b7385eef513601c0a06f4200bf4c64cc6a02c78379321e52c06aed4e5a001eb61fa15fcfefd7fe25b8306e4c32d2cd57c7a67bba663fec6e95c962cd900225aba394fd0beb453e01e1a92c659cfd628d96e5b15dca80a12e 0x432168e792bd5aa2bffe85c02e7cc1ff8df43ff8fedcfbc68d65c79b93379ad0e619a630536c7d600ba97498822b7431cd54aea58081b2c381cf332f83cb74c900df7d8e4977f2721d3280c0e8317fcbbb2aef7faeb54bc072f3f1fc6474cd19db7c443f03a5f2 0x2f042164076d487c4b5797fa05935cd70d3b531c2edef10bd0383d649ede85936cefad0453c41de61a295cf00e6f386005355d35f63f8c09968988ae5b132a184dc0695d090d3a50c1929d4e7ed727d2d2ea79df5a6fedca3c2a3dc4a1f2240a6a92bc5aef6ee1 n114_1 s114_1 (by decide +kernel)
    clear s114_1
    exact PfA38771.pock_of 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146750764149 72046663644 2 859 [(n114_0,1)] ⟨s114_0,trivial⟩ (by decide +kernel)
  have c115 : Nat.Prime 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587238055633 := by
    have s115_22 : Nat.Prime n115_22 := Hex.ECPP.compact_sound n115_22 0x1269274710a1e7c50b474b6c2ae375be77e4143c 0x95a486f786e6615ed8098ba6eaae8983b5b551e 0x65eb4ad8cbf9443d4b0d4fc916e890b802a2924 0x196f11ad996885879d135cee9 pc125942391905312259121859645161 (by decide +kernel)
    have s115_21 : Nat.Prime n115_21 := Hex.ECPP.compact_sound n115_21 0x0 0x103196551d32862201734a46b0b3fe0a921cb1e9d2e79e9 0x1339f8a773bea2df6d1841165deaa50ddb6addcee167563 n115_22 s115_22 (by decide +kernel)
    clear s115_22
    have s115_20 : Nat.Prime n115_20 := Hex.ECPP.compact_sound n115_20 0x1e7e35fc325330602de2781f86170f14d1d80a2ccdba1d3e80 0xd78925897cd20018425e80a926cd264d86ceb46f710e0f444 0x43ab21e5f1aa291d2d2404fc8fff4464afa1433033713a6d7 n115_21 s115_21 (by decide +kernel)
    clear s115_21
    have s115_19 : Nat.Prime n115_19 := Hex.ECPP.compact_sound n115_19 0x527abef3e27ec5ade0bdbae977d8caabb3bc8ecc1c4e7102fa0d8d615098644b 0x1661059cae96e7fe35532ea16fa64ee0f1d4aa5912e70d644d596174118fbfd7 0x1e8d1690015964efa07a3c0a138c99b976851c356cc3e38ec8dc2e3773a7efb8 n115_20 s115_20 (by decide +kernel)
    clear s115_20
    have s115_18 : Nat.Prime n115_18 := Hex.ECPP.compact_sound n115_18 0x82b26f932cfaa6dd58c8d97d29e82bd7eff483ac59ad5df731823068dfb447e38f29e1 0x3113fc2457a263b854fda4dca672459d37dc0036a562d35dbf205ba3dc7e1dc4a65ff1 0x3eff57f899966f6fdafd5afbde54d89f203ba6390672e632b738ff6147c4cc59fda373 n115_19 s115_19 (by decide +kernel)
    clear s115_19
    have s115_17 : Nat.Prime n115_17 := Hex.ECPP.compact_sound n115_17 0x1c771fd7f468594eae61c28a481c0e68884565130d7ff4debbcb7dba64a26e7cb6232e2be00 0xd7b9583c9470b3eb503d2fafa4f02035c8f299f636c43f65382042dc322dedf1626ef8857d 0xabdd2a14c55d9d97502047516e8692fe93bf88a12e5e00ee29d1f55cab86f125c13937673d n115_18 s115_18 (by decide +kernel)
    clear s115_18
    have s115_16 : Nat.Prime n115_16 := Hex.ECPP.compact_sound n115_16 0xa8bf1367b19ffa85502f4eda30e2d78d11fa004518188e57aa0d011a648a2f24bcfe40475722d222f3f7b 0xd30f824071fda0bb97a033d7f69c86f402acc615fc54ec56d221ee4ce89fa9f97a94617ff28c25c2e7771 0xe551a5b1d2b789116d61fe238cca72365ed4e1c3dabdb501f3ff640d97be6157e6adac0a4433de4aa247d n115_17 s115_17 (by decide +kernel)
    clear s115_17
    have s115_15 : Nat.Prime n115_15 := Hex.ECPP.compact_sound n115_15 0xe0c02f70663aa1a965899cb0994a9da6dc7321ae15c1ae08cea29ae87e1db7ad8c9b863430679be8fb13804b993e189 0xf46da0a2a8b261916dc0e3b8b5ec6857a95cb1197c44e2e09b465c4bd07d5169fbdf0856dc37d8e03a0249f358f8ad8 0x3d3a7f69483b03bd1efc0fb893ac504fcdbe464272ac0e98f7fab19982a47e2b22ca18db32ee26d9009235c9ea2cb28 n115_16 s115_16 (by decide +kernel)
    clear s115_16
    have s115_14 : Nat.Prime n115_14 := Hex.ECPP.compact_sound n115_14 0x4dee17dd11b1241a0c7c9c1cd8c77fb86888d4084f8799850afdea6e6922c2199744245857fbffe1ee31b61fecd65f7791a00 0x7b9170f2b5abc2a4a68f42495dd5a9b8fb92fdf198caad9f9fc79fe01b52fcbe53f55825c9913ca6fb571867aa7bb50d50ac8 0x97cf0034d5b96c784442166d56f0b663ccdaeccff9d617b15b68d0c0ef232a7d40e856517dea0d2e57e3c21c80b8464b5e218 n115_15 s115_15 (by decide +kernel)
    clear s115_15
    have s115_13 : Nat.Prime n115_13 := Hex.ECPP.compact_sound n115_13 0x1436c2727b97fc7e9455de62a9d8bd35108d40ea07155dfb99ed00a21148929c9fc6858a1e0fb1e9d3998b4b961fa2f09f84943cf99 0x12e67de9171c8ee3b868d77ccd3387714dc0df1f03c9c5f4a088361185a109f57add6ac32b3b3ff4c5df5a9cb31f9864ee3f6a7a88a 0x1150b9179038065596ab4abca4ddefea90556deebb0e32c8b462d6bd61b00dc6666f07a89c8be7cf7f488b86b8254fe56c26c5a7139 n115_14 s115_14 (by decide +kernel)
    clear s115_14
    have s115_12 : Nat.Prime n115_12 := Hex.ECPP.compact_sound n115_12 0xbd60a424fd8de6fa95e8e651f6be75324c73cb99c513bd931c9acbed28395058dedaa9de7a044796f62245a7f4a2bc0f732e845d2d769757bcb 0x7ed9e9539c961fd7e2bdf5d3e3bbec176b5e07cf648a02a811d692bd423b363a7ae77f7b481ebb09d61284c6e4cca72200e48fd2a93a6f182f6 0xf3d83472f21f13733e8d14d2e172d6a1e685d7a30229b3e456b60504bb97535b7a06f915c0e84fb1a0fddba8555f3d96bccae46d32947a454e n115_13 s115_13 (by decide +kernel)
    clear s115_13
    have s115_11 : Nat.Prime n115_11 := Hex.ECPP.compact_sound n115_11 0x2ebc41550462e7ece6863b0ddb6c8749b61b6d12766894e8371ef2454b696c77b4f113888c9ffc54b54e2bbae2e55ff49180f06ec8a8e5793209285 0x26dfb3fd6d16e5d197d7343a00e7a5606bc31ae8beac46bc56f33790d827182a42817486350fbc32cdd1032d47cf6a597d217250440213e35091652 0x2c5d73de832957bd437eb9eb68e49a0969ae1d780a06422c7deb2b7185ef5f9cf8ec47b7ea24162d48b54891f468547839899ce13c7ddaa5527f44e n115_12 s115_12 (by decide +kernel)
    clear s115_12
    have s115_10 : Nat.Prime n115_10 := Hex.ECPP.compact_sound n115_10 0x88a10d33a5b66a145b2224101ae200c289c1c04943626e9046525e813aad0164fc9f3c603e00b4ee88c5db9da1bd35828d3bd5b273d507e7e61843ef29d2656e98c 0x448e2a67ec2d5b61cd6fb9decbbf59e24479d3b3cee918ff834278eeaaec4f661f73d0c0e0e832112522ddd914557bec162673b12924f084deac3918ec6f718f22e 0x6147589ea440d0a0340511c1041af15a4f479cec68ef4176d2afadb3a4f79dda4279cc9c2fb33d0ae23fe33445de06fb746770712b029f33b5731f5cf302ee3bd6b n115_11 s115_11 (by decide +kernel)
    clear s115_11
    have s115_9 : Nat.Prime n115_9 := Hex.ECPP.compact_sound n115_9 0x10cc8fa4c4f5aef3d16dc56fdce05bd40a76e8ae154094d2906869c3404dbe90b1d26488c20c9884d4498b2de30a5009911c633ea19686757e2bf5f8dd40b83b801fff56b731c 0xc3003d8950ffe34e091d436e64dffedae2555578b6fcd589cd5422fa37c5888aaac90e44e5d55cc9d3bb688f80197930be3c6043bbc2228f3c76cb71596e6ea6ec42742f323f 0xe48e00bfd0c252e78fdf680873a164fbfd9fef1b40afca4147a3262bb8852eb00b4226e48559663cee0fbbdcd811c9eb85189177cfa5094443feb4cdf1cddc2e9f0ca72c71b2 n115_10 s115_10 (by decide +kernel)
    clear s115_10
    have s115_8 : Nat.Prime n115_8 := Hex.ECPP.compact_sound n115_8 0x17908968c6a80eb72ca6b7a7f861442513edfe3650df442fa8c3e3d7c2eb68674b2e810a997569f62d822ff5f40212910f7e95d15dbb44a7cf16c71a68fc884ff11ec66e0b26592a275 0xe03d1be15b40b1bd1054ec79cff9f399c384e0da57596bf22f1df8c9878a5b98ea2346baf452e8acd69b0097b00954d6d394a829a8c3e5f2e71c82eecc6390ee1e408cb26bb1ee23da 0x15c09bce22a46535ebcd1a6826ab31d4faae280c93bc279375bf88ff226d2faaad706e95bbbf94f25a4072ee5fdee835e45529a8776aaeb9da43c32b3e94e04b1191f6a371a0d73a42e n115_9 s115_9 (by decide +kernel)
    clear s115_9
    have s115_7 : Nat.Prime n115_7 := Hex.ECPP.compact_sound n115_7 0x4888671b07cbc592b8f765536c26d9cc96206a51f3a1748dd30fb1c6ac5f3950cdc423761e47c67f5a7bc968f67a5e86f81068949d1da8835ef27543afdee81462621bf36f008492fb9cc2eefd 0x7205876aa21abe1539cf90cea4e7709cbf475f09cf93d2ca321457cf9d0bde427684032b5ba383f04b6d28f078eb50a269cb306348adc039a009c3c76b363109c1e1048f4e77882801cd9bf232 0x594a69f74018498d1b7149ea2b8445dc842c2b6f6a3359cbf25051763eb26fd722050949c8ddfbae378f77fcffb3c51dffe493ac18d78bb541083ea966802f7d7bd027c05304a0e976a0f56229 n115_8 s115_8 (by decide +kernel)
    clear s115_8
    have s115_6 : Nat.Prime n115_6 := Hex.ECPP.compact_sound n115_6 0xa99e0754befc9c142697d4de1516cbdfbdbafaf8cc18ed8d88da8f5faa6de39e5fdc6bdcce2cf959c47cc58fb485baed526f7434353cdfa2dc1ff2b77df7edb3a7b0900d3ff1d8f95b2437a6c070ef 0x1c2d68d6788fd2c854be4ec905932dffabf5572ff120eaede6555232743824ffb6b4ddc8fb04db38343afcc5a3f65411d0e3fcc8b1f737d3640fe4a4ab2cb46e8b014b8d45b66e93820ed86ec34e475 0x5c3acc0f2a0e0630614da9e120829fa4f2cb860477b864746a4b992ad5fbeb1ddac999fc95485b048d1af2b52e9b78666c37b3330bd9809c8601f9434cbeb7daece6b2de933119d4e5f8bfdc80b5c5 n115_7 s115_7 (by decide +kernel)
    clear s115_7
    have s115_5 : Nat.Prime n115_5 := Hex.ECPP.compact_sound n115_5 0x167e2a58767387a59a25d2cf8c3a590702708b7350e04073a137c8f006a9b7d17819371eacd30ebe60cf9b7033730a186187a356865b17e3efd27446ecab8460a0f8753d6ef426fceb343bf3d83ae9a28b6 0x149e46dc917676e9ca3b50d3e03c3e835f842e36a0d809c0efc73916dda09eecdd9bda01b83cbcf9fd9f04477de8f56b1a25f6e0243cf0850c53a4d5079db55e257f2133dd9db89d1b802f9617017e73b942 0x5ab3c9ccf9a7068522d81a25d247cf6ac4229462b7c1a86736e97b5413e3614ec409b8d8d24a442835f393d1bc0977a498a37e347b0006a3775f4d7dbdf1c51230348bdc4141256a3658222d90be75de6f7 n115_6 s115_6 (by decide +kernel)
    clear s115_6
    have s115_4 : Nat.Prime n115_4 := Hex.ECPP.compact_sound n115_4 0x942635d6daba7ea76b76f652943e9cbf9f9dd5d6a22a47e0502c75a350e2eab51ba658849fdefb368380581b06ca0e793dc9ed73cbbd6139d4d67076d90fe8c6dd5993a9cfa7c3e7b3e9c855de1d04982e21e9e594db6 0xe1b6d62917bee532b4995682494b1a481c8ce4110a07f65608578c33d32338a5d98f5257b29b102761c41dfa85c0a6e1a9318af4b0aa27cf657b56fd4840de02e41330e588860bfc6960fe9a6457022715f625440da6f 0x327a32b5e8043937be8149ae1338962c038d7254945f221e52287564a6b192337dfbf74f8203a0cf63632c7e36746bc4088375a99533a80f191002c52947e06934ae8d018b576e1f63f6909168bd6b0622ba16dd19056 n115_5 s115_5 (by decide +kernel)
    clear s115_5
    have s115_3 : Nat.Prime n115_3 := Hex.ECPP.compact_sound n115_3 0x94c7407b4bf96f3f0f544e81cfe37c5725d00b3f0e1274e3bb70a1d250e187107ae68b520f4efb187ea9beeaa7a7e351a71bb77cf6982ba00c84d0e1cced2f15e3b3f35b8cce08df1029365cda1af5280cd7fc16190107b9d5a6 0x23bd934e76d5327f87267a0ef65fc6224962ad4891d219205f8cda085eb057801c804ebb40bea6266bd45c0cb40c34340a89c85616679077c923faac9578c5b36a598707dcdad9a3dde02e44e9a24bfa5aa0a55d5d62dedc6b044 0x736563f18f87d0619f16ebf2b7184492081b0370086d2f4ee7f53241ccfe1413aa0eb28cdadb138992f7424ba559b76cae36657ef6674d43332c34ff867b9ea060783ced5cd08cf0da2174f7ee1c0e9672859e04d39a7161c471 n115_4 s115_4 (by decide +kernel)
    clear s115_4
    have s115_2 : Nat.Prime n115_2 := Hex.ECPP.compact_sound n115_2 0x0 0x1cf3a2b70dfb91235ae496d25b679f3fe4916ccfbb84f47f3704799bd10e011fc149dcfc4acfc952d6656aac60859cfe884c2d0cc2963eda080516e3eb0471da0d576edbe8d3aa27ac0e8dbfcf013542ac84885263693b2618ec440e7558767975 0x2955aecc1d44df00c9fa4db5fa8d9ccd0c122f5cfcbab6dba7226882cfd8274e0606be8b567f2762bbfb7931a671258f3c5aa122f56bc68a874112ea5a5d72178da27c074e016aa8d540437d9ad505e1ea2438b2f7d64b50a44cb577623a7b87e2 n115_3 s115_3 (by decide +kernel)
    clear s115_3
    have s115_1 : Nat.Prime n115_1 := Hex.ECPP.compact_sound n115_1 0x1d3aad668f8989e37981df978b48dfaaa3a37a56ea6dfcc280024b22be3b5d5826e4806d371c15f4998610c3cbf3d5a435dccddc7a3f11a627a46ef3b3881a5361ac36037f14302e33db84fa1bab2fb33f57793a62de3d14c88df35f997e0c21228995a 0x87cd38b802e799018c8f0d97564bf7c0348341e7cb94fa5946ef15b8aa9453ece0197479d6a7b955933eb8bf52615ffdc50b74e85a885897c2a24dcae18eadc1fc42d5f1196b1b251c2f49bc1679d5d740622b963dc7732b0752efd1ac5407ec7d68cb 0x39ffffbae4068a5cee30a2d911ee33f32f367d27d89b4757565b29e21f81c59fe338f5ee41bca12558406bab728beaac6155f52736fe0328f90685028792d5621bc4f9493bf76c5818080598282bbc4d4ac1dffa174bb0db3dca70d545e0754dda2419 n115_2 s115_2 (by decide +kernel)
    clear s115_2
    have s115_0 : Nat.Prime n115_0 := Hex.ECPP.compact_sound n115_0 0x98d71d6ae1bb556215338771075b73e4debb078f90bade61ba1b5619103c72790210ad16a708846156a9f94f5eb7d3650870fb85e43d21b233d4d43c7095b18168b2672f55d871934a559def202b81b375a09dba2dfc7dce3b69d48e274712ecad4ef7455ec9950f 0x12e347fdf950cebaf78ba3e9bfba059a9f03b5ec2bd5aee5c4f7dabd59d21a0cd7ca5be9eb6337ae52ca966ebb48ece623fd2c7e884bac0f20c16470d254e8ce8e2bc23cd5c34060ea32193fbd0ba0830df0874428855d5e32b62d3f68e69c64f9f22571eae9c6e3 0x12b4727a0a601fbe0579898cfa5d60bf887b8282a4373425aee11db55dddcab20b3c74bf30c7733c96a83c1bdb836cd29a3a4d15960e80e947210d4c152d2634d7c3ca4183baa7cd2846d68d3c39585dab1005ca7996c6012cc3b079b09339392669ba82982909171 n115_1 s115_1 (by decide +kernel)
    clear s115_1
    exact PfA38771.pock_of 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587238055633 41303447568 2 868 [(n115_0,1)] ⟨s115_0,trivial⟩ (by decide +kernel)
  have c116 : Nat.Prime 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411427560481 := by
    have s116_29 : Nat.Prime n116_29 := Hex.ECPP.compact_sound n116_29 0x0 0x3499d42e0e9afdd3855d926f9f51f8aba209 0x3b786e5064899b3df08aa176ae6a711e42c5 0xd9c7561966c9097b926c0ca74b5d0d pc1130771439296545554260886822106914061 (by decide +kernel)
    have s116_28 : Nat.Prime n116_28 := Hex.ECPP.compact_sound n116_28 0x0 0x68863bd483ee3ac10d5e4121266a4e030964f 0xc6baf739770eff1521cf1cecf954fa126c195 n116_29 s116_29 (by decide +kernel)
    clear s116_29
    have s116_27 : Nat.Prime n116_27 := Hex.ECPP.compact_sound n116_27 0x0 0x75192a9c33aaba0a04677e602e3eed2000976a7c269a 0x1c84c439c32f7156ba638df1a29c63848b8b13c0919c n116_28 s116_28 (by decide +kernel)
    clear s116_28
    have s116_26 : Nat.Prime n116_26 := Hex.ECPP.compact_sound n116_26 0x0 0xd048fde88ff25b89656e70738416460ae035fd1cc4f17ca48 0x86e35f11833c4800473555c521eaf49cb67acddb4b99e32bc n116_27 s116_27 (by decide +kernel)
    clear s116_27
    have s116_25 : Nat.Prime n116_25 := Hex.ECPP.compact_sound n116_25 0x0 0x4c95fd4c0dc5c3d5d4cc4ecc89518c5d04a9294b2dd93ba11a0c 0x5e99a2dbe9357f112acc2282e24da1f991c49cc9612186f0f9c6 n116_26 s116_26 (by decide +kernel)
    clear s116_26
    have s116_24 : Nat.Prime n116_24 := Hex.ECPP.compact_sound n116_24 0x1685f2ad0a3bfe81ddb6e0c76b5626fa24f8835ceaf4a7afa8c956 0x15b23ae8000682c5dc3e1bdf65fdd5353f5bc572272b96dd7329d9 0x2c64d5f4d264bd482bc2ce77a0939f3cd649afb26ffd0c9deb3c1 n116_25 s116_25 (by decide +kernel)
    clear s116_25
    have s116_23 : Nat.Prime n116_23 := Hex.ECPP.compact_sound n116_23 0x93b66ff5315c052858ab8906aedeb90a3a210ec0bc7d3e816574e74fbb 0x6c30d3494767b9091450dcd4d41e6ff6cd4d1ad8a8cfca5894a46e9517 0x45ea97502d6f77972661cb348474ef1ff288e3535eed737bdd1609b7dc n116_24 s116_24 (by decide +kernel)
    clear s116_24
    have s116_22 : Nat.Prime n116_22 := Hex.ECPP.compact_sound n116_22 0x668241607e2241aa5be4213999c8684aaffd9245954e9248f2d61adbf60071f8d 0x190879001ea32bf075eabbb9b43332adc81c9cee7ece1d8830d972c718a74a34d4 0x14e49053c8cc4cb89e02ecb50b61579661790d27da0e5fd748e2b6452ee3396d5e n116_23 s116_23 (by decide +kernel)
    clear s116_23
    have s116_21 : Nat.Prime n116_21 := Hex.ECPP.compact_sound n116_21 0x0 0x4cfd161025a8adae2264a94f5d5919429919c54c5b0660280caeafff591b326fa96df9de4af0612d 0x2b9fefa1b8dae6e5f38c6b77c1f8ffc43e58352358e83799d7c8bd5a9e3d2f3f0f0eb4f0b780192f n116_22 s116_22 (by decide +kernel)
    clear s116_22
    have s116_20 : Nat.Prime n116_20 := Hex.ECPP.compact_sound n116_20 0x0 0xc8a066bef1691dd835c720df4ef473def5ac1ad5ed0eba81bc5cfa4b50663a15c9a2ecee96c383047 0x41f61b8707026ae1d487f137de1fc2e9a1785140919c8ae0324702b2a9e9616ca1ed0395d077c74ad n116_21 s116_21 (by decide +kernel)
    clear s116_21
    have s116_19 : Nat.Prime n116_19 := Hex.ECPP.compact_sound n116_19 0xd2c107ab27945522dcda8313a4e1f6532c8b47bf43e55e2a4acef02db57d1a1a8ea20c807458d4c9365300 0x8c7b363032ff092bc6eec12a01ffadeceb88b287a51b2bebb894aba91711aad9198bc552e95c0db0fd430 0x1fb6124c9c21770c7a0b0321bc6d49942659fe692e233e039a853c9f186b6f74af2bce29b20789cd5c776c n116_20 s116_20 (by decide +kernel)
    clear s116_20
    have s116_18 : Nat.Prime n116_18 := Hex.ECPP.compact_sound n116_18 0x2e04426c17f276e6a69f9d3a471fce106b866e10c1c8a6127bf1ada3104387e3b91593be66ddc436fa73b4ecaf1c 0x1259bc13afb24bf5827722ff9cbed6a5b93c276e90ba32530ed05616af8d2fa8d09cb8623e049774b22f2295b2a1 0x2d3f893d6f8411d06cffa537ae47385b951f6abee98f8502cf3b11b0976b0342890ad87fa9e1b2cca52a15c93a5a n116_19 s116_19 (by decide +kernel)
    clear s116_19
    have s116_17 : Nat.Prime n116_17 := Hex.ECPP.compact_sound n116_17 0x7fce92fc586f623c9cb14441ef6dbe8b83354d26b6ad6ad15a1345a1721fa0e330c941e17917eb4630c65747f4ee569cd9 0x6967f0328ee6426e39bbb44f332365d8ceb0fcb642c0525cf2d63d44f17d56de1756b0670c9b7259d8d11eecdae97f288c 0x2942d28ca9cb1ad71f8769ac6bb1a4ae2f914832c1180bd5aaf99a8ad1bd3848c333ca1344e36934f4acdafcc728f7bc1d n116_18 s116_18 (by decide +kernel)
    clear s116_18
    have s116_16 : Nat.Prime n116_16 := Hex.ECPP.compact_sound n116_16 0x27f08deedba2ceb2f0f765549ad24b8b9900a81c191631616eb66ed9b68764b3427b816f0394bd3d174cb9739acb598865d 0x19432f8dfbadf823b8f57950d62cfe77b2c1560a096f7d23a877f8d2a8622daf6170682fbc956b22d38dde618aae1e644d0 0xd0f9dd27904cfbcf6f5a86b7187336a05a3c1518f085b3e37d0bf1d275ff182237dae778435c075f07d2ca025f8faa1a46 n116_17 s116_17 (by decide +kernel)
    clear s116_17
    have s116_15 : Nat.Prime n116_15 := Hex.ECPP.compact_sound n116_15 0x1 0x100a7b55694fdf2ed5cef076b2ef123b7a5482bbf4f3f0dac9b504e92767c795cc66e4a598c81042b903324ca354b5484a4e09 0x1bd3e2f4515cab4856126a99178c287e525c76610945a44cacec1475e3f296d3aa0d91d418bf57c1315208163abb4235378b65 n116_16 s116_16 (by decide +kernel)
    clear s116_16
    have s116_14 : Nat.Prime n116_14 := Hex.ECPP.compact_sound n116_14 0x1 0x71cfaee3659ca1286b69574e9c4c0fa5b86abf0fb1a81cecf10b511bb24dc0c88723f6b40999590cf14d609482e4c337a3542fe9f01 0x1d3d21d73814ecc7913e992dd482b51abca417cdbad7cebf43501a818848a299f9b4596551b76971c08e2a66c14fe01dea87d5953d8 n116_15 s116_15 (by decide +kernel)
    clear s116_15
    have s116_13 : Nat.Prime n116_13 := Hex.ECPP.compact_sound n116_13 0x340d19ab52ec542b821671791a3ec362c9f40b095f0e9619acd2c9e4482ee0d6cfe321615410617105c68113561ca8e131f50735491053aa5f 0x2e804626b137ae8f3bc70630bfe850c09605a51e8ea5433f5df5188ba175a7bff3d5fbe24d7d71c93de0b67c8663d6d467533140fda24368a3 0x7ac406a3154a7716c4ea630e96846a09e5f617a97bd11f72a2f35ed04e4557171ce0e5edae968362845f810aae0b68d44b79e4ec1c52029bf7 n116_14 s116_14 (by decide +kernel)
    clear s116_14
    have s116_12 : Nat.Prime n116_12 := Hex.ECPP.compact_sound n116_12 0xd97c833f0e9cb7fc9e3d2d6236d4c6df9e5181a3b035ef0728b09c7628b352dd4ed751b6d2f51693b9f182c4afa5977ecb2dc8c5d2d42ac66303 0x81ce2ff89a82d7cb118172c62b9b75173f7a008ecd87677342364b5a3465d2be14600eb9809bd63a7ca6d980213dbbbc3528b9caa1ff80f14ba5 0x9620a965f1943dff21f8204a2248e979684f809346e4dca3ea5c46faf35d661cb14367b3a9c968ebd7b9fe43010880b3276c5e84c70705878a60 n116_13 s116_13 (by decide +kernel)
    clear s116_13
    have s116_11 : Nat.Prime n116_11 := Hex.ECPP.compact_sound n116_11 0x7a83c4ec8be4c8237df37a960cb6fd0ae9495af2d81a76284b82901f55f9813b15b430cfc44f4d4110af3c650bb8e0a3739a406e65f3071af1a5bb083b9cf3e5 0x1e7f5d60aaf4da2a99961292289ea09572c1d57beb9604deefb6f8217f54103dcc51692386ae9f4863afc2472fbb4e86220e3ab10374b17cea8fd9b10c3a6a46 0x1f0fb990587f39534e2165e49b2318e6df821224d6436fc83a04dccbc51217e307f52049412790b9427df044db3a18bd44fdd0b378831d1e3ff1b7d7153b838a n116_12 s116_12 (by decide +kernel)
    clear s116_12
    have s116_10 : Nat.Prime n116_10 := Hex.ECPP.compact_sound n116_10 0xd28a3dbc796488386181bb0bb887472cccc09cb0b82100ea78cae3dba85243a8d3ef964602885045d2a0042694e54ffac42979b2eda497436bb6ea3a1a3aae69e100274dc 0x43ebb14d29b01903a783b8a66d859c58fb57d5aece1e9669f3ac7ac28d01c8df81c5711609bba7d0d8e4c79f5d5c07c9f227255f4b061931375cfaa9169b7ab990c30237f 0xc7492e23a9e93bb3c5d4cd532c78bb00e6fb71eb015fcefba09928c9b494bff654dad90e33da2b38427dca9da2548b5b7cc711a5defec0e0a268d91486c4c02beeb21bf9a n116_11 s116_11 (by decide +kernel)
    clear s116_11
    have s116_9 : Nat.Prime n116_9 := Hex.ECPP.compact_sound n116_9 0x9ab4600e978cf2f89cb3d5e73e92cb78a9a9b692cef1f74660a2d8c45e722a24767fa22bde0ba945625362a169a04d2442de607f9a782be130b41aebe823991bbed8d68a39d979835 0x3309edc1ba7e410eaeed74cd3aa9d52d20c6233582bb7e6b885d706420b48b820e6fc102eeb7472b586bcdb13399bf0e7bd686e2934332c8ed550a68e4bbe5d8b324a94805d3a30cf 0x8644dae9d0fe63fe990d73868295578942627dade2bf61a8f1c9ef5ece0f2a6c4ccf0ebdf44a35b160c7b30a3c9e1ef7ce2b308222c911050d9b154ae314d1074b6c39f22c486bb4f n116_10 s116_10 (by decide +kernel)
    clear s116_10
    have s116_8 : Nat.Prime n116_8 := Hex.ECPP.compact_sound n116_8 0x13707e4c52cc97db3e4bb49be6b5efe4be9bc3b977e717e7e101007cda71d7d38f3a16d1c19588c96b9dceb638f4842edd1baf5a9c34a5e71fc43c9024ada59738318bc515aef953a5520282ead7c2 0x1c50bf27acdd76a76bd26f33525188196e4e2f4a1d1dcbc173fb7ee1329d27b3ac58102de25f7edc609de31b044cd8cce1e29842f8efe64fcd0dcea2f1bd08c91c4fbe0a826a3348511970e0b58776 0x222b8d160e89dc1985d9be5baf3b40f41c97c82105b724a0a1f5751cc5b614a98857496bcb6dab8edc95a6ec19aeb401dead2406ee581b530bc43a43cccab950ac4809e42c1a18785b3661f3778c9f n116_9 s116_9 (by decide +kernel)
    clear s116_9
    have s116_7 : Nat.Prime n116_7 := Hex.ECPP.compact_sound n116_7 0x97da03a4a1514811bb093e642e5df6389c0bdabd82f1d3f806735b60dd855370f6127ceb6986b667a94456328c9bc79d6692fcebe8ce0757e7555ca204446fb1bfea9eeb9674a977e6cbd170d34ab8c 0xe423e64db713af6053685e20a0d1e8c4b438331f9f0be2bd6e89ed37e280cd4145bb41ccd514b861e048b5a29d506873140d968156f6f1abb07d067725865526034b1108d5c149c157ac1b4fe250fc9 0xb30286b8a9b52bdef2d4d255d009c90e03bea5757a9bfa7f9fb3a4658ae06ae958dd5f40d0da9ca1648e6ce892e7490933cb8855fb43718369036f0d0f83bed905ecb09b44573009ce7e95ec1c9835 n116_8 s116_8 (by decide +kernel)
    clear s116_8
    have s116_6 : Nat.Prime n116_6 := Hex.ECPP.compact_sound n116_6 0x0 0xe964342c8eac20cae3562dd4826d2a2fe272d878c00f66413bccd40f7702d029cb0e3ebbb0164116c58e1050bf79562e233b6d144001602c5ec1e44aa6f08b6bc48e359e85818f4a3f4b5a562c25cdf086dcfc546 0xaf9e71b47989378ce9c8fd81d56cc2cacd30a6da295cb6d02b23e051f2b856dc45bc38bfab3d92f39239af400b431552d4f3d45b4ea41bf9c4cfa2779b04bfb57bf51af4031187ac8ebebb08ea8752afff8b47b9c n116_7 s116_7 (by decide +kernel)
    clear s116_7
    have s116_5 : Nat.Prime n116_5 := Hex.ECPP.compact_sound n116_5 0x1dec3d50876ab28ae29523e060fafe15cb52106061564a3635b33042fe0db97c8ace4f6a814b05a08988de11b33eb70328bdddcb8c4756bbb565786bc9f4dbd578367076dd24abacccf7c78535cb6cf9ffa6787fe457d00af99 0x29dfe847215119566070b651a85df9b6593af2a497596dc3e0959e045de65eaa466f77d881ba762930c19f0a426ccfe700f42163b6a6ebc8d902d335a59872af545edf20c0560ea678f88052851c07eb5ae8d6aacc80c0a68c5 0x2ad6d8bf665ba8b1fd2d74750921781d3ebad2fa8f4465623e825bfb78e8e90dbca500fa10c417abf1ffaf5fa86cc3d9e9426156340be29cacfe638f49db0d761879f16254a02d2e568c8e227a489214ed90fbf60e98f07c535 n116_6 s116_6 (by decide +kernel)
    clear s116_6
    have s116_4 : Nat.Prime n116_4 := Hex.ECPP.compact_sound n116_4 0x2d53f51c24b1834e824998a1ea2ce7f77218312a6d445d0d46e1689584ef03773129b8ea2f549d6482636abb4a6e1c92f683222933297a150f1c81e3ac11fec7bc94abf0be1a7e5188222ef31d837be40573a7ec468645daf592c9e4 0x188db03f3359893f69e3dd6b898a535cdc6d0a6cecf50965e8f379aa1b076e6f502689ec3e7d9e4fafe156d996c626ccb14e9fa67653a20515eb3317d036e585801e03c3b37a1e3f4eb098932d723d3acf9e6a677cec09c512e86805 0x7d249aaa1fe300f1c0759e0714205a6c346dc1dceb4e9a835743245bd2240a951007ea1cf537dcb6fc886bedbc7035a34b3906f197cbe5d4a150f171c88a8426e2e05bb7e7cb7067f5780ad0eebf91c1d2d28bd6f2c2b0c0170db4d5 n116_5 s116_5 (by decide +kernel)
    clear s116_5
    have s116_3 : Nat.Prime n116_3 := Hex.ECPP.compact_sound n116_3 0x4170de4e4e26260375080221f9976a6b424e8f540a1b5a79847c8485f703a19efb2f0a432da8eb7f00283f4803f9948de9dba1f4625d48f51dc817d1cacbf4765ebf08c2adb22f79d0deb3ed07f0a8428ab001122ba1e9710ab91d7f 0x9c7b28989f22ab587028c0cbf0f51a8ea3dd5d3ae8d4f2ba934820932a076c6706ee96e498a1f774c073e2c5bbe8586f57863214bded898c1d1edf6422b0b75b5610862111f9247a696b4d89e7e3872f1810bc274c0cd3bbad170828 0x1dd5a956cfd0fc02c4518138870a2580bfae3da5aab0a1f3924602c2b95143354e2224308cf3e985be018a3d9f0bc36eb7bb55ebc4ae1cfdef865b06a8779443ec4d7617307611d81b52644e1c3623fca98f7a9d96b70fb4a8a3185d n116_4 s116_4 (by decide +kernel)
    clear s116_4
    have s116_2 : Nat.Prime n116_2 := Hex.ECPP.compact_sound n116_2 0x0 0x9ae7ecb876f958cce95e4c1dec933db8b5bd91ed49c871cafd873b0d5c2122450ec53551419832faf0131dd3b0357ca0c01d6e7dd45b5f94f2ce7661b4b0c5eebea20575ad5a2d5bcfae7df39ad1bd61eba815c3a8cc0969b60adade9fca 0x205d51797d2e69cda080582cc8f1730943a6c8d6495bb0d913a801bd886f202789f5b5698517bc01a22c2d53a609d0b0122f071ba4f1a5a380171e02a64cdebd2ce9e6674ffe3f343bef9977d407fb24695474091ab8dd3257760665aa1baf n116_3 s116_3 (by decide +kernel)
    clear s116_3
    have s116_1 : Nat.Prime n116_1 := Hex.ECPP.compact_sound n116_1 0xa02ef2d0b3a5ef7c248d42e8575a6b16fc28739873fd3752ba26a05f1089193614d220eba34ad565c9bbb571608474c88987f9347345c5c4fd85bb1b424b3dd46a14a2eb3c9a6147000c336fd0a212962b155986e9c63ea2854bb3fd93e70e2db740293 0x41accd3ea854dcf292efb1a8260d880cf0394ccd60b8144757adf4aa691cade28146c8301df39ac31c24a88330bbd453d29f8e06ec886af7091b7bd595e0797591e97e5e741d284fda2145f8b094cbc06b8ce794ca407dc21f2eac99eabcab2732d7ab5 0x5252c13afa6fc8c2dc2aa6c94a6048e2e2564b2e29221b029c4abeef14789c962db7183d3bab73b4a1d4c877f8d967ef9fccf52db3defd9c30e4ff5cf4c27c80092b5c044f99dc2d72398bfdde7f4e7f07fedc922807b72f648ece5f7cf4c12c32b5fbe n116_2 s116_2 (by decide +kernel)
    clear s116_2
    have s116_0 : Nat.Prime n116_0 := Hex.ECPP.compact_sound n116_0 0x13c47b892c68810c4d7cea4555fe377d4ded62ecab0b2da359b2f649356592209d5fde84fc7da7d9bc87140dc2e0e37ab5182412f5516cad13524ddae333595b968740953b4c7fe9253961442f754d0cffd239a121212abd4bba2c181f21c2687370791a82df41a5 0x56726da2851ba49bb7eb2e0e7316688ae894f7894f71a8eda52dec9f643c0bf5a16a3c8fec9a4252912f65e57948614828b3ea5158d253dd4346142cac74008fda6c5ae27677c6420cf12e83e3888521a4cb313548ccb9bfcea6502f3e051931f436421546ccac1 0x3213d3497edd2b2e657725c9fbccedbe35d796a2c1883cac0094a4d1f6bb4f1a5c66fb65c7bda382f279315698e9d6baf2992cb9653b063db3d006c3597fb4625cc5e36545d0b4616492174dfa1d8f955d7dd1434534063f4eafa6a32dd688502bc0dc54813f931 n116_1 s116_1 (by decide +kernel)
    clear s116_1
    exact PfA38771.pock_of 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411427560481 493528309899680 2 878 [(n116_0,1)] ⟨s116_0,trivial⟩ (by decide +kernel)
  have c117 : Nat.Prime 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543111741997 := by
    have s117_34 : Nat.Prime n117_34 := Hex.ECPP.compact_sound n117_34 0x0 0xcdedd99ca49539551c251240f7d90d5f5 0x9900c242b6039996bf4edc21dd4ace8c7a 0x59e2cefc7114aa78b361b30ab pc445093769176894721486600482987 (by decide +kernel)
    have s117_33 : Nat.Prime n117_33 := Hex.ECPP.compact_sound n117_33 0x0 0x140c3d438b21d49b6ac733c6adddc75c5ead5eb3a1f 0xcd7d2d250a501f4cbf2bebfceb97874e876889318c n117_34 s117_34 (by decide +kernel)
    clear s117_34
    have s117_32 : Nat.Prime n117_32 := Hex.ECPP.compact_sound n117_32 0x0 0x37ccd6e65ee2cb335569772af103cfdfc85f4ba00b340b 0x42efb1e4cd19ad27557d95a122b707c1b316aa21b31b7 n117_33 s117_33 (by decide +kernel)
    clear s117_33
    have s117_31 : Nat.Prime n117_31 := Hex.ECPP.compact_sound n117_31 0x0 0x4c65a47924593fea8d73e6a657dcb8b33f942a1abd5ff013381 0x35b658e70d8d275f789bbfd845e102a61686025672b33d0b1ec n117_32 s117_32 (by decide +kernel)
    clear s117_32
    have s117_30 : Nat.Prime n117_30 := Hex.ECPP.compact_sound n117_30 0x0 0x1de4684c8b826de3360af6ef66558a1798277c16be3d43c796c2cb9c6a 0x1ee1f45787e62e52f0d5dbd9582e4fe4f741259001eb5cf94550d1ba08 n117_31 s117_31 (by decide +kernel)
    clear s117_31
    have s117_29 : Nat.Prime n117_29 := Hex.ECPP.compact_sound n117_29 0x5d102e2879f9a132564f7c011953486e5d3e5809f2f6a4a36aa25f3906f60c1797 0x152f13e8e7b0b7ef77497dabe745bc544df4cab4cabc08f2e7dfc98f0ff5b4481f 0x55673b7b42e3d7a4885e8450f769cb93b9ade4e1643287df07c43afa045944160 n117_30 s117_30 (by decide +kernel)
    clear s117_30
    have s117_28 : Nat.Prime n117_28 := Hex.ECPP.compact_sound n117_28 0x4085bdd4524a39f5ec6eaeb033f6a48592e66aad715e6fe741b2e4607c8104f479eb67730f52 0x2aa91a73a849f5966ad98b7f46b437e8c9b58f16de1932b030da426ca6210218cab2cf3d31e 0x3f05061e07402d6fd0f28c687e8f3ceba12ae4f70dd538ad81cba52fdcf7a150cadf10814b87 n117_29 s117_29 (by decide +kernel)
    clear s117_29
    have s117_27 : Nat.Prime n117_27 := Hex.ECPP.compact_sound n117_27 0xde5b51d64fe8e2774565b0593adab704ac87f1cf97383929363d2f565b774cf0b562dd6710a88083b31b 0x762f358ebcec3728a6985d453ecc9cc2ddd88830094a8118728bef59cb917145841b382ed38ac53f48c6 0x732f7417da4665445508e139d703e746d8bbd0422fb5b48c4a2c87da840a0046c4c5e1b0d9ad01201d3a n117_28 s117_28 (by decide +kernel)
    clear s117_28
    have s117_26 : Nat.Prime n117_26 := Hex.ECPP.compact_sound n117_26 0x0 0xd615081f0e94b31ce364aa9a3b7662125a7335d29e667273e82ae040daffde58f4edcf9f708bedafd8d094213 0x485c738a02a0c0ca68187e0a3c697a98e6ff159e8411c0e4a5190fd42bba9412fe80cad45bdaf19e3b871afd1 n117_27 s117_27 (by decide +kernel)
    clear s117_27
    have s117_25 : Nat.Prime n117_25 := Hex.ECPP.compact_sound n117_25 0x0 0xb7f235a45152725f5f26a03b584cc03e3d0816ec2624d5dcd6ca8e5a18ddead0cc53e6801a1bcabe7503aa33510123f5f32 0x1fc0177e9f3e4f6423a41b66dde6d0bee1b730086b44fd2e7c71fbc0a4a6d7e7dbdad35c0c590b5c9c2da67805b9515a993ce n117_26 s117_26 (by decide +kernel)
    clear s117_26
    have s117_24 : Nat.Prime n117_24 := Hex.ECPP.compact_sound n117_24 0x0 0x6ef7553508b12307e8143e94385b724d0c403ac5ff76633a40102e83f74ac9e76e88f8d184d6d147e9a62461f0a4a8d8c93539d71c774 0x122a500862ca25083aa1a2d598830ecff24a381e54c02fd8a2782e0374e37e7c021a4de854d21d427aeb7daf6930ac39cbfaf26e7e88e7 n117_25 s117_25 (by decide +kernel)
    clear s117_25
    have s117_23 : Nat.Prime n117_23 := Hex.ECPP.compact_sound n117_23 0x5ec9f10737104cd902ecbf18b8d2523c9481fb0af32fa3413a0afd294e00e37515231075812dccf4aa462626217d1e63c1db1bfad58cb1247aa12 0x44b75cea454e99adf8162796b398a1f515a12152f552522a6c7349048146be9ec5999bfee97a43145b5dec1390602e0e68267106cd01599232b2 0x51e3e8028cccf54d6c350682efd393525445fd9e89dd108fe49ac3f30c73a2f51a832b5dcbbb1a861b8ed2d271e007ee6c95e98e9ef26d736d231 n117_24 s117_24 (by decide +kernel)
    clear s117_24
    have s117_22 : Nat.Prime n117_22 := Hex.ECPP.compact_sound n117_22 0x0 0x19aeff09bf5d0d52cfda4c1f605c4c58e0ddaa11c9bcbe9a7e86e3f9a4247a3f4eb869dd187e53ded49caaad8ef4013e5c01cda9364e9aca94409ca3 0x20ed33cb4d7dafb18a1ecaaa849d87af9d7d2d97575bdd542dd0b7de84412ae9df10a7a6c2aa2b951cf8eff05be2c34d2d8ebb269f64606e16f8ed4a n117_23 s117_23 (by decide +kernel)
    clear s117_23
    have s117_21 : Nat.Prime n117_21 := Hex.ECPP.compact_sound n117_21 0xb656afb7f15c7669b180a03ec81ef2cc58835245286ca13905682f7b6944df40cb10567796f5aad04c013191d156c17c84e31fc9bb9df1f692c7d4b2741 0xa786ca79dc687328ae57741f67559418dd8d1c1a383c97ecb63322cf14201a2b2563cc8614ae340ac18eb0e5b40b9d9cf7befa159ca14db63c23795cc0b 0x106a7358fab6552ef5f97c1efe99026e96cea18b4ab95b1e865ca7904d7921e34ad5a8a236feda715e9a53ffd0e502edaffe83b180fa6f0ac60a27170cff n117_22 s117_22 (by decide +kernel)
    clear s117_22
    have s117_20 : Nat.Prime n117_20 := Hex.ECPP.compact_sound n117_20 0x1 0x3b6ac29aa9b1ad2671f3138769a7e1e8cfb4f021d0823b996ef2b01381289b7269452184e2ff73be72dd59472efbac5265ee6a9ec15b8e91b28c6ef4ac99a 0x17a7dbbf99dec6a5de71fb54a7018b81ac413dcf1363bf8362b013b543086eba3dc697ae9f9bd48c964d7265d2dda3c9430f83599cc9de09892c976905d0a5 n117_21 s117_21 (by decide +kernel)
    clear s117_21
    have s117_19 : Nat.Prime n117_19 := Hex.ECPP.compact_sound n117_19 0xe17e893ae630cd11e004405ba75e3ede90e2e4522aa162f4997cd86c745339cbaa2f27b6fe0d5585f50e2f9d87109ee75095bb822ebba951d6db168552f3ab003811033314 0xae1f739a0e377e10ba484b4e6ba6f01c749f534045a414eddbe88931809c01bd81e0aba6c0824a9f30069e9269933d8885f17047844799a5e5e7a7f1ce60d2f80e5a6bb705 0x69b9b8bdde3bc866d0df54f89e91a52f2676f0d9f2a783a21fe9522abd639966970922272d99e0343d8aacd3d3130d5b6d2cc554f60653f430586deece4515478629e96b82 n117_20 s117_20 (by decide +kernel)
    clear s117_20
    have s117_18 : Nat.Prime n117_18 := Hex.ECPP.compact_sound n117_18 0x298dbfa94a339a9efa4f747fd2075994afaa2676e5e9c364c94b92cd103c9313ecb6079c5fe5aa895ccb51cd80353d6a42c9693c19147899953e6106575e56dacc1af5033904cc55c 0x29850a92597d66aa07fcb428290cbcf8dba16140d6463b302af4c94b5ebcd4b5790a9c53ab8f2bf5854439ed624ae60b5b9aa29a6ebd6848a6250921e134d8e804d5e3c2bb0e47d5a 0x15547ed054f3a2afb4d44f38f1c8fd50f34797cbfcb526f79604bab712559b9fcdfe14cce8f4d90eed089c8be6b29a155c5d45504f047a86e246f1ac92bef0cdce9ef37a9afb48d5b n117_19 s117_19 (by decide +kernel)
    clear s117_19
    have s117_17 : Nat.Prime n117_17 := Hex.ECPP.compact_sound n117_17 0x6744581d88e6eb37afb00afdac3b4acad1ccc8af1b83e9cbff2b0f45d8aed06bd660d30acbd9705e031a9123b0c1016ceed9e22e22efb121ac9c9d5bd485b7441448eb77c7832ea3990 0x5d98970c2c09c17e11cb75b1ff9400ade6deb5a5e1cba60b74023f8b0040c1bb49c102bbdd5ba5b6356e9edce9885060ddd87f11d8a787fc82d877b7dde4c999a0468920a2f50383d0 0x53292a8073b7eb8493201b23b9d695e55ca527b0705ab9a894147b2b42997bc2b15a6eb812cd0794aac4775ccac9422da026f51e00643ae2cbcb4cb3aaf0db284442ec69848ed2bd4d5 n117_18 s117_18 (by decide +kernel)
    clear s117_18
    have s117_16 : Nat.Prime n117_16 := Hex.ECPP.compact_sound n117_16 0x7323cbb690a75bcb2c18fbf42a81cc736c0009241a460f9860ad1f9ce266c1b3e7bef40ae7554ef9465d0d3cadc2633085e3291c3bc946e0b9386a5a52629cfe0866e48f8add4c595b17f7ae6 0xa87a5221d88ded94ddf5dd5694859efcb05993b3dacc91374a2770b6b2e433427e08009be5563b2a2cf994d32fc08c91ba7f9f61c6c2b42822d0aabc281ec9126ec825c759dc8b5275fd8c10c 0x2495c2631811fabce7626ef799ffa8063f654b68548d0913c359e1319300b1d29c56a5d18ee9cf6ced9f8e39d5edfd4da355278f11f658fb3810d8ec239f6794aca9a1958e27bb151dc48e72f n117_17 s117_17 (by decide +kernel)
    clear s117_17
    have s117_15 : Nat.Prime n117_15 := Hex.ECPP.compact_sound n117_15 0x2820c868b09cb068b3c352c401b87e07a9c206f413eed2840bdb88ac5c0d09fc0ced6bc7b2f6e26a4474b52ccab919025a9d2cc9ab132b5c50b4b2cc0f1b64e7cbb31c64c94efc44e29edb994a7711 0x17a0ae30c626dfbc3ce3bf7775a422d334dacff8a5c512238e1b1c5aae92f50ff61c3999744f4b2f284c99fa391ca16aa0ecd365be5e6e88134758268c18947c95de7b45b62b79f68e8c7b8f11ba83 0x2bec2fac74330a99bdd49a36eed00215d45823beabae1e93c35c691974d245c4b8adb80da35e954248a6771adc0e8740817521fc0a66c772dbdfbacf1b24f4cc16db4243ecfe1ec163e3ef0ada89d5 n117_16 s117_16 (by decide +kernel)
    clear s117_16
    have s117_14 : Nat.Prime n117_14 := Hex.ECPP.compact_sound n117_14 0x0 0x1a80711df90007354dd87d1937aaa2f17805af8cdb62a19ce06ce598719377dfcd60d380b22af6810c43d8d671fc73e6bd15d0c8a09bb3066ab45fef7e64a83bf61ee0d3c54b707abb7da1e13b56271c54 0x15de3db665e621452c7ffa521fe9422cd4e12e2c33d2e2ad1aabcf0c4a1eacba9f9e288deccab8004310e394fb2c2c417044ee446fcb2b482f265171860b6b58415f6974f04a8a781e3396ff1c4026f006 n117_15 s117_15 (by decide +kernel)
    clear s117_15
    have s117_13 : Nat.Prime n117_13 := Hex.ECPP.compact_sound n117_13 0x0 0x12b5f1ec0a8dbc5801ea89e885a72602ad637887124a1d535f2938969500b20ef119e0271a7bbc60b7646644118d2260fcaa268be7385ec106cff0daf1ffc872cc879ccc80e2e71b17ee20b93a9f1695dbaa 0x16a6ddefb63b35cdd5e36f4698d1874d95d3a7d820fdc6481cabc498a5dea8318abb24eaeaccf175648d36228865cf71604b8f48c7a631a69a740afd62fe229b7f5df19f483f3c4d5ee5df6eeeea95eff379 n117_14 s117_14 (by decide +kernel)
    clear s117_14
    have s117_12 : Nat.Prime n117_12 := Hex.ECPP.compact_sound n117_12 0x0 0xc3c29675bb185339cbaddc85a03c818300a54084304ed60d563089cb2b77f3348568cff6676297bd89f05cd21a03de08bc4d3a82add7615748512b349f9569fd8b6c463aa5f39a618419ff5b4fcd80784168b9efca 0x9368e23d452a0b33f2f45c5aac8f00232db61b5754c2bfb9a72d1259ab9c2e5d2bf09dd090693c6ce59e3c31b50e7825a715d6667fbcfe9b007892bd2724580be57c35918dd6fa36c81e8f8d89a5bb4271ac36c8a8 n117_13 s117_13 (by decide +kernel)
    clear s117_13
    have s117_11 : Nat.Prime n117_11 := Hex.ECPP.compact_sound n117_11 0x5b79c8319fcc20558dfca2e6d4c723b5308347ed693015c1cac6f3349d74c68e51273b372297964f691dab8f9ccf14dbd799da46b40989d95313239c3a4e8566347175432aaa87042835ddfc4f7527dd0be67e8f553df1 0x1cffd3328f89c6e0246f49108ccb891fc10740b2e0ccdad800244b0cc84c7573dd1d1d02c2fd155700f07787fffb9dbe340cb0364ab0ad5bb472cd0caea414b2112aeea44c563c1c927ed234e03b44cbfd445147bbc6c6 0x20761cf27727702ad1776688a31ccc12ffe5ed59dbc8d2aaec14d7bf63ddc46c598a296b67b7a69696aeea422ad52b0561aecefe45c12e9f9332622d7a9155e2be018f8b21403b6e51c6f1d862d8ab6f93b20860e685ac n117_12 s117_12 (by decide +kernel)
    clear s117_12
    have s117_10 : Nat.Prime n117_10 := Hex.ECPP.compact_sound n117_10 0x61ea2e82cb393a845c8c014b808cfe21baf41b42a59828bfed8148eab29d140d52462ec7e9fd996366497cd5f135135bc9b6b5c71fd14ed5b154995e77919724c5fff1867eaed20e8064afeb1d92fe4476cecb9c93457b585 0x26721e16fe684b361becfcdaa6bf5b1df37a8079cd3f46abc68358557bf7b312b8eebf07bc147f6fc41fa896e0072799eacebb6377f006797692675451585cd81820c265f19e245ceea9e1e59837e851023ba2444cfebdf674 0x463deda688b17670021cf7c620c55ec264ca75503d475aede1e9af1be1e2063b6f109882899f379c99c28bd1630aad8b2421d32f0d2ebe38fe4498f8623005dc8719ef217ddcf4516292dbfc2b7dba6d77b58fcb7b7362f170 n117_11 s117_11 (by decide +kernel)
    clear s117_11
    have s117_9 : Nat.Prime n117_9 := Hex.ECPP.compact_sound n117_9 0x3782c78b5b69ef4ac7798bb31e0f3bc61b41ac7e2c51d5bbd27699cb40d02596d8a1e2607a3dc0d1b62354f32f3438c9aca03b29e2e9c6a2bb657adaf7c2ccda2d0362957c21c3cbfb7ca7ffe79826e65ae782c96267e1a125591847 0x4c53cd0913191389d80c936002169545799e87ee9cac0090a269b5af34d00338a31deb4c7d76f79b289c1408f1ebe9c2fee41c8f880c1a3313e9f9efb8e05f371cdc05241167f5a9719bf850371e49a18b88ffad1c5c0a58b0354830 0x4e10a41de903b87b23524930eb4ce37cf9e0e9a690792ac88754eaf0996a9b780d2c2f46145cc45a17e42e5c948c86d1b4f05dace238b974b6d1b0b12cfcf6a6c53dd0c4ca4abbc2e9a3b4e931d3568bd6256fd9028d278b0799d581 n117_10 s117_10 (by decide +kernel)
    clear s117_10
    have s117_8 : Nat.Prime n117_8 := Hex.ECPP.compact_sound n117_8 0x143a5eb751199f5b2430b7aa0053d16b788135fc956868a9c5cb7eccfeabeda6e15e2241c0e98cac2a6fa20cc8dcd5119bf2ec0595b3ee126999fd67d9e877e1a5364805de1956787cf4135c4f9c4f9505bc9f6b6231131f51959b97eb 0x1bcb71527f23a46ce1fabc7d0c42707315b33e9426db2e38df0ba6075ab194ed6a3834eed62341f5254ebc0a91c4dee003b97a5c5bcfeac1592cf313d4d0691736f59c55a72a1181c0430e9b48717a149837105da243d6e01753d42add 0x2aea51e1eff0c195f4e2cdebda22ef57131c3f1302c60005f49cd510f9a5f69f2d4d9bed6030dfd06e674ede3c2c58dcf894b598707d99ffc1d3de57f8a89f9f861dcd9df70e5e36a560c0671b670c5724bb1c17d4d6161c2c859e6078 n117_9 s117_9 (by decide +kernel)
    clear s117_9
    have s117_7 : Nat.Prime n117_7 := Hex.ECPP.compact_sound n117_7 0x766d83fc5e62e2479409248d32fcf460fd2afe2b8431f64343a3301f6d6b19544a7de25124c00f9d311dea2fca6a3ed5cd5f9e03c658f5c403e3589a6f01ef64e2552aadbd8655035e1fd52d67ed3cd9ad29f830c2455a3a9de2a0b36 0x1fd5536e897d62e0bf33b46b3d06c2df057aeb645182049c93d80b69724439ad1e8d5e74acbf7d4bfab938c5bc9fec8d83458dd2a28bbe077bf58f5960787f33d82d2600f9af91ec62600f2a421285d9c9773f9487e70010b87edc84ea4 0x3e5bd147c4c0b3c38e05e3d38b869872f8ae5452b7c29d873efe49312985302be4e0f1e128974a2df3211873477fdfef961951080214dc3b1e447f6a3eaf22b75618ef320ae27030e704dff91f87db204761cc271e5eaa980feff2e7e78 n117_8 s117_8 (by decide +kernel)
    clear s117_8
    have s117_6 : Nat.Prime n117_6 := Hex.ECPP.compact_sound n117_6 0x986a35b33909445c6088516924e46fc9931a8f82c29925b7fb1f5608692f23a4b6f5abb535b442212847e717b8c90112192c3ece08a0d2ae060603a6e7f1590dc98b57460d7bcfff0058a9a780de7a173fcde892cffa3aa77279dea5008b 0x11a7748b03b309ce13112f67dd6da7bbb22094895410c273e4f4e77e417506f0e7ec3f3dc8bf4e08a91d0a65da5a5f6e7c1bc4a0ad414f0d9282c839fd1542e9883120105b5ab357ab11f605e60edad60535d9de4d518e2b49681b39e832 0x2c21d62f3045d32d6381e2ab5297e41d273512e9c3a6b2493b80ad6829b9d906ab14904809b592b48832ccbe4e1d68fb04fbf2239b8977a49a03684a5878a39bbd38eafa3a07f142d8c97b5ba4c6dd92eb03241ada3a5e712a16a49463fc n117_7 s117_7 (by decide +kernel)
    clear s117_7
    have s117_5 : Nat.Prime n117_5 := Hex.ECPP.compact_sound n117_5 0xa042b79768ef8a922e47012ce83e1c8f2b1b35c5d39315f8313a1fa7ccb9f12b73a8e4094e327c7eed68a247f06bb6c16975f8ff66322ca0c9fbc94eac2f26bf963881e8f57cfaedd365921f5d6d5a4fd312400866d62a3c24cd877ffe53e2 0x283f6e098faa5b0f493b30cdf36c36cbc8d72bbd3dfd2b2fc7ea0d1ad01dd16b3a2fb07a54d41c01b335d0b9473eb3b89cf8205d3b4fac99178a5a86d6f018b2b4846bf10f59e1c72417202597f4eb055bb327f84d041e4ae1511f7acf60dd4 0xbef1395742f86f12e86cfad77626a6597857ac6ff873a589f5f5ccbbbbc59d6ebbc1145cfd6745ea76558eeaac54d436d0aa00f65fc3ccff15226782b3ccc8ffca8fc4a08a2b387f79eb1ae8e039973535e9bed6eec1a8f3bcdba9374386ff n117_6 s117_6 (by decide +kernel)
    clear s117_6
    have s117_4 : Nat.Prime n117_4 := Hex.ECPP.compact_sound n117_4 0x21dd4c9dc6eae2509845a309d0cf96069957d82f7a3b217d3b661f8126b8930cf6e35dc5fc9b692f6db9e8879f716a797ddfdbe95e03becf8e2d9ff9039a92e17432b3e30e094650fa2d3266308e9514548cc7c81d85d29c151f42b4a6bad29c7621 0x29c350b931d5648f957edc8c960c25f7ad4952fd5181a6bdfa1138e12538453e848bf68f3bdf814aedee350515867cf60436cb301e5cfdf9c271256164ccfddf34a3e388cddb5e3f0692e9f6bbc7f798750560f2ec9a963c936d92d2f3036da2d9b8 0x12a35a7046b417c227c96b70410da0c5b2bb6ce2dd19848e4c229607a9a3d2b806f4547ff7500f8b95f62bc017aadad42585a0e806e399d68cdcbb939ebb8f843be57d38451ff98614252b7d5bea017866bbf66fbb61653a5c79988d0d2e5b612ca7 n117_5 s117_5 (by decide +kernel)
    clear s117_5
    have s117_3 : Nat.Prime n117_3 := Hex.ECPP.compact_sound n117_3 0x9ea418d0818f4ac86e8ea2e7691ac97ccd915203a97a550f7eb1783ed495f26c76b033b6d3a812c1657f9f6d3633d1a14bd16f8c25c75537285879cff3013a92369aca19e0ef8056104651cf6c631cd37d2b8671715fbd40d1458d828d481bd4c6bb 0x3211026f443c0ca7f5a38b39d890259cfaa69250f35f4923668c35b32b646539dbde508ec0cc5fc1888b35abc3a590d33afebeeaeb48453358d47c135d4a6001a0595c526737a027f6ef13ad8909547decee6807aded3c07cf1c80facb3c91040b92 0x282f3138510a8d0201f9af3ffb0d85f8b1c5b95ef1d2a8b569e7691a6c9bfcb81c7a6391fdaad73c897a9f540d96b8b2358a4c43e5fe6f80843fe136353458d3b542274c5b1e580b5fff4303de6fe82380abc7e8a109b435aeb1e7fe28d46ab85b75 n117_4 s117_4 (by decide +kernel)
    clear s117_4
    have s117_2 : Nat.Prime n117_2 := Hex.ECPP.compact_sound n117_2 0x0 0x8a5a02625c63ec318113da52bcb0069d6a7fb46532b7f5adba4b5cc44a2ae2e177427b90ad641402110416a82c1e2815e20ad629b4750684ae6b10d8aeae56dc9832ce2cbedafc77d45881eae1be2e8e0cafeee74536c34dc3e68801b19d319cc70b6 0x8066ac3c901bef4a85eee97a31cb51281c0bd89163f5a719f6c098c5f3507d24c5e17d1f0c73c5afd04e7f9446921c9947213cb29cb4afb47ef58c7598e97bf8150ce233f7fcb1af12d7d4b633b05132aa58c34fdb95d6baea54476b917d808e04b3b n117_3 s117_3 (by decide +kernel)
    clear s117_3
    have s117_1 : Nat.Prime n117_1 := Hex.ECPP.compact_sound n117_1 0x21b58fca86cff2fe61cfd1715ad81039dafadcc0e0e4509142c3610e3e23103c9bd7950e583edc8e8f0138ae062a1b8f2b7b3a1252a11963783a5ec2804dcdaf10d66e50c3dd5802ce50df325fa4e43ad789bcd9618f4f6b391f2a560adb0db49907537e 0x1698643f0c9d97c60872ba9941d721a534aa5b259cd0afac37ec36dbc9bb3205cf991cef452e0e910f31187e67022581c3ac0c878786c8fadb417fc23d8c2a3f3f06be9dfb1904a9f5bc622149c64d26244399c4aaf4ca95fedaf0d65bcc72a2ede8392f 0xe4260566df90efa647a99f74ef671abcd34986240884225c34215be13adcccea58b83509885cb512ea25dcd540c050eb31b62baca14ae06fdd20def5a5ff9fb778e53a8e1fc5b73e1f3e32e919d30e00640a1d3cc94ace3c8815b2e877aa71bd1df64f4 n117_2 s117_2 (by decide +kernel)
    clear s117_2
    have s117_0 : Nat.Prime n117_0 := Hex.ECPP.compact_sound n117_0 0x85871bca8a704302ebb923d56c58d923ec1bc8121c0c391d103c4b5667ed97ad39972ede0f48f301f20ab4317609a8715c62fd64250f8811e5d5b81325a1360763df2bb89fd3e994f772b62201490c4360263c3ac2536f0e5bb4e5dbeb44dcf25cd94dc47ccfa5e88365b9d 0x2141102a774faa94e79d21f74559f640a15bc66b687c00ac400c3b89fd23fe74d406a404ba276dcc099c762407eb97535bea984c9fad724ba0ecab2a62c199c2b7b03f5164a64fab2042c667b7ebe816a284a8b71c89b243765c7278f46d1a53d15fc502ce2afc88b8c1e706 0x1a5da7e685493d9929ac6bbd8e08bad3d3b333cbf878226df7388fd359c561d2ce9abcba5f6fa6ff30520f4cbe00cd6297268558b8e49b2c0e559939e51f7373e2b5a367af521b9c130f88da2a56bafeabf0680f13d2e21c4ca7a2e0e8b4561f02d00b848c094d184a96f1fd n117_1 s117_1 (by decide +kernel)
    clear s117_1
    exact PfA38771.pock_of 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543111741997 21731116 2 887 [(n117_0,1)] ⟨s117_0,trivial⟩ (by decide +kernel)
  have c118 : Nat.Prime 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391264651367 := by
    have s118_44 : Nat.Prime n118_44 := Hex.ECPP.compact_sound n118_44 0xaf5dbe8048ec0ff0d93c8ccf2def07a0bc7a4646071 0xe153ba200e7ae678f39a106106ee74bf16b393ca50d 0xf7ccdbea3f45bcde44cbb84751a25a031f1e329133a 0x3a6c76677a1c647660697bcce8d pc74060815180656764431098477072013 (by decide +kernel)
    have s118_43 : Nat.Prime n118_43 := Hex.ECPP.compact_sound n118_43 0x2e15b9586378700d2e4096b579470aad06aee50363a4c6bdb 0x1c23c5bf9599f3738423e75f4a9ce7986ceb01d5819151e8c 0x2517305ad935635ee29db37b4a8bf63e90cdeb5235f03e433 n118_44 s118_44 (by decide +kernel)
    clear s118_44
    have s118_42 : Nat.Prime n118_42 := Hex.ECPP.compact_sound n118_42 0x96b422d95a9e6c5ed70dab7764e586c0cf52a03a5fc0a4ff93dd77eb 0x6cf7921736073bfb1fcda50f46c213e8f5cdf174d45d52b7533ce6f3 0x5854da4ef0561d4486c6f51ff7aac9eb67c7419b44f0482ec88f640 n118_43 s118_43 (by decide +kernel)
    clear s118_43
    have s118_41 : Nat.Prime n118_41 := Hex.ECPP.compact_sound n118_41 0x2db7ab6661be792e114b14991b2aa4e22869c94c7c0d4b1978c999ce3c65 0x29fe6e77c6aa334a507f4a77ec49934a52745fb42d7bef345e5062d995a3 0x25b2740d016bb55b96d837dfb6734c3ba10f54bcf0d3776f42de2968d909 n118_42 s118_42 (by decide +kernel)
    clear s118_42
    have s118_40 : Nat.Prime n118_40 := Hex.ECPP.compact_sound n118_40 0x415f7672dee7cbd774f86d6615ca1ba9ebda04759c6a9a03dc3f02afe49ff6 0x4510f5f9d3ace51198651244b2357bc580098283c0b348f1fb06bd3222a57d 0x3556e577e165cdb888ebd9f78c3872dee0c261db6c0461308d51fa5a653bb4 n118_41 s118_41 (by decide +kernel)
    clear s118_41
    have s118_39 : Nat.Prime n118_39 := Hex.ECPP.compact_sound n118_39 0xb9e485697f7f9a3499e2c1ce6e6bf6ef442f657fb4c0b5b434686e530a1cc45ad99b 0x6c860e83e449ed136a34e9a468c7caaa5971862dfd75a9b51667fd454420debbcb5e 0x8b196c8a0b9dcc0309e89cb251a93d5bde378b548a427fe031ce031ca7109b3d17ff n118_40 s118_40 (by decide +kernel)
    clear s118_40
    have s118_38 : Nat.Prime n118_38 := Hex.ECPP.compact_sound n118_38 0x5876f44d58a0e58e904b9d631124791f955f880fb3b185ed4faeb139c3633dbe3547d557 0x91678fe8feac0ac8dae6dd2ccf35fad97670f5a6f900ad58371a83aa3b04b0f89bd5a14 0x42fcd0ffd87eac5354831f6dcac2be9745ce2a2c2df4582ba09bfa67a4d06e4f82b1904c n118_39 s118_39 (by decide +kernel)
    clear s118_39
    have s118_37 : Nat.Prime n118_37 := Hex.ECPP.compact_sound n118_37 0xba07950b183f0c0734ebcdb3b89f3b1d436f37105ea86d2c64c721e30abdf9d582e93a337e 0x858a5efb46a6978e0f19bd5090ef7bf58452fb202ac87fd26ae975b8f90827aad61a50edb47 0xe7c1823aad93c810780eda31f145a2d6654609af81bd71d8a28924f4c6f1ed4effe47bacb65 n118_38 s118_38 (by decide +kernel)
    clear s118_38
    have s118_36 : Nat.Prime n118_36 := Hex.ECPP.compact_sound n118_36 0x0 0x87622e7224d4a5a61db76f4775188598e11a484bb61a38c47d41644bd2eb08dab23a3daea8188514c 0xb59d0d09981ccdd3f2e1eb57f0c51f44964baad1a416dcb01994d08b1c610052e1c606b7d74d46018 n118_37 s118_37 (by decide +kernel)
    clear s118_37
    have s118_35 : Nat.Prime n118_35 := Hex.ECPP.compact_sound n118_35 0x0 0x42167af69abd5a7d953588b66739d27a6542c6c3378ab7b0be5cf8e73a74b121831d7f72d640d68c6a 0x3d47ceefefb5cfaef00a008ba32cdaa2a02743a8f623cb30ca80a8a9e0d5f4e9d9c2b4406daa5a8ed7 n118_36 s118_36 (by decide +kernel)
    clear s118_36
    have s118_34 : Nat.Prime n118_34 := Hex.ECPP.compact_sound n118_34 0x0 0x6ecdcbef6343257d871007977e2fcf20b0a1927753c64c721bef55fd58307a1a79acafab9196c1703da 0x40b46386f8585488f353f91d92c996506d2f38ecb9df20c773b25a7cd58b2c8fdf7f1be5b54e6d6dceb n118_35 s118_35 (by decide +kernel)
    clear s118_35
    have s118_33 : Nat.Prime n118_33 := Hex.ECPP.compact_sound n118_33 0x20c748e00a636490a6c0479bdc48c4616ad5b2c97178b02dc556bc760394679a99d9b62227063531865fc5dd 0x78fd3e03164c381bb5362dbf814f911d6af3c6919d05999e9e8b183ba6dcf2e6dd9fc8e2d6aa24bfe07836e 0x1b1d94532a053300fd0657fe924920c67b4ea78111b046f7e01089018a72f2d80c5b12fa4dcde37de0f65699 n118_34 s118_34 (by decide +kernel)
    clear s118_34
    have s118_32 : Nat.Prime n118_32 := Hex.ECPP.compact_sound n118_32 0x24363ca39a0289865e36c5500056010eb3cddf778243670bade110987200aa1f5de6115d305d9c227b303fbe98df87 0x1ac8077aa67b28d84603de262ad32dfdf5fbf22176df2e83b748c7487c4ecf4c23e6932ede7e2733a6ff5c60441e63 0x1daf1ea1fdca28f6c1688690c3b5d3daefb7a090d5d7f9dc9c9bab95b26b0886f3edd123040bffab719e800fde2ad7 n118_33 s118_33 (by decide +kernel)
    clear s118_33
    have s118_31 : Nat.Prime n118_31 := Hex.ECPP.compact_sound n118_31 0x0 0x1a5ca4e14b0d2a978c72d3d63fdebeb4131078b7c6708928fb4cd1af55e4160590d3982af4298007387a2f3789467316cfef047 0x59b06cdee3d0aab33ab0a2da379016f0e777bc846600df33427c8260770d7c59d562c06789f68cf97f6ef219ae1bb1a12449bc76 n118_32 s118_32 (by decide +kernel)
    clear s118_32
    have s118_30 : Nat.Prime n118_30 := Hex.ECPP.compact_sound n118_30 0x2b6e44ec64559ba15ae17998ea82ab14daca90f7c2be9ec08c3cf699413f9e30b315261509488db2d70de4e453d887499a02a28631e3 0x21f6cbb94df37e344306d93c2a8c33fbe342128595b7e8927a09b7ed15802a8bf57844b790146e42930f2d0842c1f402b426bec765cd 0x7cd9560b8192fb7baa0014466d55ba21bc1eae45062a57a2d46d0a004086b58db7580734d98b676be949c743d21ede577e08561df49 n118_31 s118_31 (by decide +kernel)
    clear s118_31
    have s118_29 : Nat.Prime n118_29 := Hex.ECPP.compact_sound n118_29 0x1e898876368c316d73e6897f84e3e04aa9d66dee34ee079f629add58caa8b8519250dd2b5a69af9a44abe1e368e8811477f0543c96c397 0x1c752bb3edc856ba9984a1d7ab43d8d14e9f66b351582d1ea72d807ee15ea9a9ee375ff4c1ad8bf8486815a7d60673ef559947a67939c2 0xb8392e5b6cbf247e7c8c1b1b607d4babb944ab8edef14e17a511c62056b3fbf977b83274edf7e59d0fe94ae38761a4395879945e6f145 n118_30 s118_30 (by decide +kernel)
    clear s118_30
    have s118_28 : Nat.Prime n118_28 := Hex.ECPP.compact_sound n118_28 0x174081011fe7834b1bd4203a09f72dcc2379456d33cc101181d8796db3a7b8d1f47e99cad1a5a8d930ee16f311085ac4e48450e30b45edf27d8f 0x15e77d63c852ac028ffdc1de0489c8c92870e72b1630e1486d813eaf6ec1b552f17aa53f51616a55bfd83160c4dedfa8b900b5235321f31b4e96 0xf8d2277ec20ff0adf1f2e45a852927eea021dc8d18bca4d378dafa65bc070d04f0d25dbccb24e6595cfc5142dfafb2dd1b2531f96a4af3905c0 n118_29 s118_29 (by decide +kernel)
    clear s118_29
    have s118_27 : Nat.Prime n118_27 := Hex.ECPP.compact_sound n118_27 0x223d1600000 0x281d885050dbc70378d84f915e9663d89895b2146cb5acc8a6aa2e91d22baee6382871765f0e14b57ccac341452051ebc6c794246e094065589a1 0xd9c2f7d2c04f4c58dd41e5949fbdad8a7f6d4995cb36d844a139e2c7692a671dfe405b44b3cae30748cd29158c5143b1b6cb653c137d8a171277 n118_28 s118_28 (by decide +kernel)
    clear s118_28
    have s118_26 : Nat.Prime n118_26 := Hex.ECPP.compact_sound n118_26 0x5677dfbc2ea4f03f4f7cd7d7d50f324f23eafa2e189edbc11add038ff452baa4282bb9a5dac4984f4c8efd16047a362e1f25f0f1b54b7e23c227bc 0x2de688b97300a0c1d77df94cc204aa4fc5a2f978d6cecd3ea1a90ad1bd70e92d44818e599cf7412cca5eb53eaafc7cc16c72cc6d60b8ef7d7dc2b4 0x1158a31bd583816c5810366201d5ddc8dc7379619fb814fb8fed56a55caa035ac2e16e52b2f3eda8b36e26abb9cb394c616b30100a0dc1a7deba2f n118_27 s118_27 (by decide +kernel)
    clear s118_27
    have s118_25 : Nat.Prime n118_25 := Hex.ECPP.compact_sound n118_25 0x5d9c2999899f9bf4226ed3594743c5020df74a9649c794129336b5db90d867101dcb91f7e5fd24c5410c946d74ff4aae06d412aef0a9f00620385db7 0x563fb5b0e9dd18d3d1ac8685d17f803db61641b03f41ebd7635a7cce6e437f9b58eba5816170f880da672d5e728ea98a742f9353e67eb5adf05d4647 0x163ca4fc8f7bf8c1d0a80d0927d9b537e939b6440062ffc2f1e150dfd731af03ecfc3c9c20a740dc189cea8b416ce065a51d9111fd4caf7607a4ab4a n118_26 s118_26 (by decide +kernel)
    clear s118_26
    have s118_24 : Nat.Prime n118_24 := Hex.ECPP.compact_sound n118_24 0xd05b6df0823a4994e48c44622526d21c9389dce5281dbcc59d288b3e9412ef8ab928e4f7b6befe8a7fa12cb218cf5abe1e27b0400095970a0444d4cd 0xa7ee164de27a16bca7dd05825b23d71c87c036b68964936eafa5cc29b7230539b79c230a908ea11dd5f6b0816be8b7906b3b686210f12d296eb2efa1 0x1a9b3a292d6dba5afd88acc8f9fcb060a1d1337d15b9d28486bd734bfe637f5e4379cd16d99f2c689b6c5507e4ae593543c856f153231f02d55525f86 n118_25 s118_25 (by decide +kernel)
    clear s118_25
    have s118_23 : Nat.Prime n118_23 := Hex.ECPP.compact_sound n118_23 0x524caf822b8502810f513d9633b2cbec8f709d56a1a0d3e7088a226de5ebc4b33658bf0513598685b2ac2ed30ba6147df093621e72cd5c4d64897ff2b0 0x5e42a04620cd1745bd1ef5d886f7cdf8852718f0d5652023a8fe327da77b5a68236a65f02d9092a40050ae91633d493c3e981f105220381aff8838e883 0x53403eede6bac5959e5bc396617096c823fc8eb52bc732baa37b3a131f928de71e0151cd93d19bef86c96cd4e2604adcbc2f67630b14d76533a899d55d n118_24 s118_24 (by decide +kernel)
    clear s118_24
    have s118_22 : Nat.Prime n118_22 := Hex.ECPP.compact_sound n118_22 0x74d32f8f21080a27a3e39da7b7400d6203f1f1a1368830bccba6178a4cd0f843b7ee8e872280717aded9e249e725815b74cb39106304c32eea98e5bedb 0xaf8e58c569e6ad67c601db26737ea848495e01ce2d50cc3ce64e97ab5fc238a436c1cec542c46b27da1f4d6269aba0c816a2d16e39255365e89aa6f462 0xe3ae87d0896dca3a706d89aec87271319baaabf13a7187127065dc44a00f04c842f96635dad62a2d8f3fa4fc957bacc1320783c18787a9d5f0cae1cb76 n118_23 s118_23 (by decide +kernel)
    clear s118_23
    have s118_21 : Nat.Prime n118_21 := Hex.ECPP.compact_sound n118_21 0x29d5b7619f03a98623b2434487f5af7f51344c3479010a8ff9b1f730d4a4b0ba8c7907c08cb8f3bfbe5a6378eb3c8c02d1b014b77b79730523893f057e4aca210 0x1d412951a23459d74466463c01390ad7062c7f4642ab1e9b7629397c88a1a035e97eb2e068fa32df6ec4920160e6dcd4f21ba172c7c8cc73615b3a169d4a69ac1 0x123334401eb99056df2a637187f6abd87d719610f4fdf95282a0ab592eb7e951fc2521eb656e169ae517491d3e72003b87a1a9d2d41ea91604bb4395742343a22 n118_22 s118_22 (by decide +kernel)
    clear s118_22
    have s118_20 : Nat.Prime n118_20 := Hex.ECPP.compact_sound n118_20 0x0 0xe82da7de3f60c3d5863c28e3ac854dee9932184c2f10ccc0e7237fd2cd576d2e11ed2c1d2642eec0852317c48a877e90f2f63c09b4c30c0c7e9a4c892e3c3aab 0x4cbc70f52bb64c854c66525e5b380268fe85186a2b61c834f92987805e230b15e5351b4badd2c09e18b690774e3f07eed311e6b1b5aea70974e0ffe18e820fdc0 n118_21 s118_21 (by decide +kernel)
    clear s118_21
    have s118_19 : Nat.Prime n118_19 := Hex.ECPP.compact_sound n118_19 0x0 0x2d61f496a9a1f8056dd0465ff3b6e2222a5242025b93b5dc2440ab534ab1a83d02f9d8ddc999db35e7fc0f77d9d8d4a19337359ebbfa07a91f9a66345269bc5001fa73 0x340e765903a7efd09c8e75f31ee27fcc293c30d07069b3c3b537ab09b996ba5c6fecf3a8a88cb198675c822b2524384cce5218e70e27bca8c7b2e8e8f7c6398f3e342 n118_20 s118_20 (by decide +kernel)
    clear s118_20
    have s118_18 : Nat.Prime n118_18 := Hex.ECPP.compact_sound n118_18 0x0 0x91899231704bae31e5daae5304ad6fd0dfeeb5e92ac6846d65063bad8df435c1951ca483cd3585932cdc81ebb2ce3998a83624ae63a6da2f686c6f780ce935b641dfd94a 0x94a4a3130256e42d454b35832e7f1991c037186e3cafec037f9dd7853e34c1aa226484a52ce9bac63cb94fc3647263f1c285e55130d394f38f4baa1a4f0d42e942d49d33 n118_19 s118_19 (by decide +kernel)
    clear s118_19
    have s118_17 : Nat.Prime n118_17 := Hex.ECPP.compact_sound n118_17 0x0 0xf06f8ffaeae5dbf4aaa578f5151d456c4a2079296dd5ffec2983b23a8c03d9e4ebe5a8e53e6d72d7f103b14df59daacbda2b1c1c9349776d49b65f53caa69d91cc52da81ff3f0 0xe5e93a279704a8f7e0ea4c37b1b8f41299c5bd93aeb396abaa874a828929c2746fdd780ee84b0642838a85ef820d5c06584228c63088f3fd118a184a9f6cb306a3d3bd6102160 n118_18 s118_18 (by decide +kernel)
    clear s118_18
    have s118_16 : Nat.Prime n118_16 := Hex.ECPP.compact_sound n118_16 0x0 0x32d5804bb6cda84c6e836e8e7814ef6e1540d3b8d0c827ebd410316c4fcf3a955e0d2ac52cfc0925efa722a5d76974a0fbf9e513e8fed100127d70797dd9fa2f5b5cca877148118128e0d18 0x4ed6d505530d48c546bf1c47553178649201e7b3ccf2fec37a8601cb2b4102f18d1dbce0c6f42c5895cd51da5b7f3e1d02f4559e01520888e72f2262323d67aac922ee4c518dce2fd57c51d n118_17 s118_17 (by decide +kernel)
    clear s118_17
    have s118_15 : Nat.Prime n118_15 := Hex.ECPP.compact_sound n118_15 0x1a7059a50d31893bd0a63348ae25642362595941a35e2b1caf90ea2fc1d60c316ff316bacc712864d4f5c8ea4f990d2c3193a2cdef8e23ec5ec2b6445b96a22e2ba54aa58714115c9512c232f0 0x10d8249fa0da27436e90966eab38a4a10a8b8e692f3fde8b1c9c7626a17fe65638045d5da264d01854d229584cef85db638a76c8f330a3a2ab70a7cf3eeab540795bc67ef60dd24cf1d322eca2 0xc7d8cd897a11594a950dc692c6702029f834297c0c3db7f7a77b972a82d72631792e7448900542cd16fe8a0444c5ddcd0f6e1bf1b3f748469edc05989ffc132bbd1f80083c724020d89fc4898 n118_16 s118_16 (by decide +kernel)
    clear s118_16
    have s118_14 : Nat.Prime n118_14 := Hex.ECPP.compact_sound n118_14 0xb85700c62b51573122e51d2d9ca9adb12b4e1197ad732ac474f6627b698127bd9371e4ae509250568cb64dbb25f86c4601d6fab4c1535c732f664ec2e2a3cabc309541b9788ab80101bce32d46 0x3a4b3aef5bad8f2b1ec30a64de457160613bbff38bd60c6925d052aa667acda44a28ac571b7357f974a4da1d40dfdcf4e3ff989f3e8c2b4a6ab168693d4e618fc03dd5cff52d1f748a723d9219 0xd10646c266f7f3c7c02bf978b47369e2b99cdb49829604d83d104202165eb309ab1f8560adb2a650181d2fba30781da2e4dd5ad8ec60b50ca7ce995bc4a815e7e30aa6821db92e495c6f812e36 n118_15 s118_15 (by decide +kernel)
    clear s118_15
    have s118_13 : Nat.Prime n118_13 := Hex.ECPP.compact_sound n118_13 0x0 0x5e669ba7df47e48eab934df6972365c56abfc61c9de9439625b907d2e367b67af1f952f6ad522015ece582b2d29daa12f95ad2741cc7eefb39970cca4e12e1f32dc0deef934db7a81e0b39bd002c 0xb41e77625b1f2bc4875dd36c890ebceb3713f6a7046802fb1bcaa05ba6e1996da031f5fe7495b23b17605266daa69d91a6e5bd1ef9183bf87454c8487b0b16b2af12dab13a3a4e1996f52eaf1b6 n118_14 s118_14 (by decide +kernel)
    clear s118_14
    have s118_12 : Nat.Prime n118_12 := Hex.ECPP.compact_sound n118_12 0x0 0xc793cb528bc66f4cbc94d0400ac9c16462865cba8ff622ba2130a67df9d2199db5d3a93d9bde821cdf5ac1410b132a60d06b7a4c5c5a56cee18b87dcdb13bb4fbde99b6f7568784670a7e8c06067cc 0x2ced2524031c23aed70dc8677d462320254ba6a0e79238aa2e63112e2b04cafd82812bca0918c8136c8f55ab8ed0d9ff99e85f9582b9360854ecfc05d671cfdb0e1bd4b935e44fd594ecdbc87bc670 n118_13 s118_13 (by decide +kernel)
    clear s118_13
    have s118_11 : Nat.Prime n118_11 := Hex.ECPP.compact_sound n118_11 0x1e8b3ea8f42b3faaace0f438295f733b9c695ccef01840ad2e0041048d6f19d50ccd28a78279e6537f5846fc3db7680cd141944197a9e78d8482ad45c715868c4c22fdc60b09759d31a38d01e80ceeae81ff 0x215f50c29b859bee0ccbc1dee965d3e4d754ef303c3a185973248d63124d53beb22518e1fce4b7aef300a9daf5f2ca1cc2cc8dd5bfcf95b500f0122aa7b72b88bd88496f2a901d0b76859511bda37182ddc 0x106d5a3cf82b2a276f049edd180f0b98a030d9b41b81250706b23a6e0dd09183ca338a3ce0765a64545c0b418e9d2bb38ccc4f7ef2fa21fcdcd98a5015ff9009669b04ea2b731d91efbc1e555f2f15633e36 n118_12 s118_12 (by decide +kernel)
    clear s118_12
    have s118_10 : Nat.Prime n118_10 := Hex.ECPP.compact_sound n118_10 0x0 0x3b007edb8b37bd9696d1cdc2c30eccc179a826dafa6b213ff920d3ba7811ed1de4ab023f34f5613038f57b110581449ab6c05e233bb6d48ae6b198d6ef1a16cdf7f29fd776d617cb6fbfc55559c5a602dd1b412b 0x4b8ab4078af01f727b86510cbd1d88c6e554b67c5ebbb03a64e1968f1b2fddcdc82256353ba537f912c597ed3e352003267ca9a93729ea54e010f07c9f82795020fa0e340d153158c3a0f99d8d9e3f73c4539c68 n118_11 s118_11 (by decide +kernel)
    clear s118_11
    have s118_9 : Nat.Prime n118_9 := Hex.ECPP.compact_sound n118_9 0x0 0x2dd3fd8b4f6b268b3a3be0ea60629459b85060939de2cc7146fea8fcb358b12fc507464fe96a8f5c4b0750c929f384d199a8dc0e5a6f569dd78cc0605627b028f79a8d28b8e2eda3278624817aa39ebf6e01d92934cb 0x2e8c859875ae3289e1da664291e8e4960310c3b6b13b198d38abbead0bc8d66d42ce2cefd30e29c636408df9723c8b4078803a775abbb0d78a30357e2008a8aca4fa2b1ddac9ce9aab441ad53c47b3cf8db28b9bb7e0 n118_10 s118_10 (by decide +kernel)
    clear s118_10
    have s118_8 : Nat.Prime n118_8 := Hex.ECPP.compact_sound n118_8 0x42915e9baad7a5ac64f28d681b6bbedc8a8ebba3778bf87e5a3d634519f9888570b0a4c8df5b8add3686bd78e8f3422922929163383b27c8719dadd4076cddf8cc48d73490bae9679fceb56339fe6b512062f812cbc4088d446 0x4661130d670c1800d6a02fa9254fcdd0c2fe24c6f0b023773c1c63da8ae767d5b214d7e1bd902112cf380f0eab5bc880d907425790b34aa4063e76fb6b7b4ba39704890250356e853c4396a705e0c92b8207396cf19e4eec97d 0x3e0c3107b278481a606da194aa784b1b1b60e16648e150d677519f72bb918d31b3a849b68c44f4f543343a0ca995dbb138c2b760340f86cc67af8fd18991a1f6d4e6e8404a5c7ad381dca777a7d2917eb1b6fd656f202ce4f7f n118_9 s118_9 (by decide +kernel)
    clear s118_9
    have s118_7 : Nat.Prime n118_7 := Hex.ECPP.compact_sound n118_7 0x9177281e85bfd37a996f46c8cb86438574ef89486d1ddd19d669c361ccd6eb9d804a1f8703687343345237b7d345e9af2f5e1a7c43deffa02e905028c7984981c17f0efff9766b7463f92e425f1e9cb12ab64c3773626bb58dc12ef5f5d 0x8d8b4811b1339df1ff915a86febe8ae0a95a32423105fac9457d7e4eb1e78474e74d84005a53bdb7b87f553c5793307eb226b3e2c1eaf43442f62611d0f2bd0ca850856e5881174dc86e753fa9158779c2e1978f1709554db50d7c1c0ed 0x448409529d0ec0e1e429e7de7d30d731f4b1ff336b94e9b8c2921d3243258ac7e499ed7b04e9b11d1cc00eb6cdecdb41da4aa19043c0462c20310236a089a6ce4815483775e12e5f2b09ac74e5c22958d85e428937d6e63e311d746e10a1 n118_8 s118_8 (by decide +kernel)
    clear s118_8
    have s118_6 : Nat.Prime n118_6 := Hex.ECPP.compact_sound n118_6 0x115bf7446d964c35e961f32d47d69a753b34419aee777e16ac8165a5504bb17e1695b4c610464e0e7da5db77aa67c3a2d2161e2f413e8a0729ea58bbe2783a0b3dab32bbd170182aadd5c9abd3428e260bf58565e8fda66c7e92bcebd468a 0x233e07dbf733b5f01d7b1516cd95fe2c3ca2c28f825f91f1ddcf46ab1f7715d814ad0b4efd739a2455785992025ca347bf708d28232c4fb79574929e76e36f21395af82d9e03ad07c91f09692cdc0f49f0fd9a5f5f0b89d91ddbc9f71237f 0x315cf9278c0235fb3185d9707725ef9ff9467aa1afd7246b56f97256e1dc6193d38493e0872e46e3bc0393688b46a552b5d03fe777de830f638448cdf172fd2f054656cc240e6522342ea9916d40b6a7f672a6e420f256c34c541bdcb2bb4 n118_7 s118_7 (by decide +kernel)
    clear s118_7
    have s118_5 : Nat.Prime n118_5 := Hex.ECPP.compact_sound n118_5 0xbe4a990ae813f71f0d0e2ab4b3121516c91dc792824402ea1eef67be85780fe7af394b66cd566842f472bbe4d7cc8fef231e83ee833fbcd9c1be65a8776641bd067f77de8050ee0e1e64f043e2ca9373bac18b61b22c06d859bc2ec7cbffb 0x1cd7287ea9a6e538133f9586dc5c9031b24f5259dd832fde094a5cebfee330be13f0291ea23d73583f55a79444b5f929ac932eb8ef1adb8bea73962f0ab9433c52007077bb95d448f4d24282837bd16d2a3aad8f132b7a2a0c23711c98613a 0x1399e6a2f2c17200cfc2257dc7d94a0e00d0e02c0f515b9a6968a2a672d5c0a683b4544046a2028a4dc36052d97fb7d90a85cb73ea810bd717c9ac0efb9c7555495a080a8711c4e34b7aeebc17cc1f4eb740473abae9831d79d708730dde1f n118_6 s118_6 (by decide +kernel)
    clear s118_6
    have s118_4 : Nat.Prime n118_4 := Hex.ECPP.compact_sound n118_4 0x53888c2f70d93cc5628c52bff21f93b91f0bba21fccc7bda8f48c161392aca3fac29b56a33ccda125fa589bed9f337295b381fa3fa1444e86dabcc314b86139accc78d51110bfa5bd2f83d794ec496f073fe0eb2bf2c0d804f0beea49f540867b 0x4e8d4431991d4af61d0aff02c4372d45380d97a00b41724fd6e7b915168ba391fee502b0693a4bc1e9a8d7420a70f0da41a0bfbf5b4a92a2ea206dfff8b3e79f87ad8e9d9e07edc386b15e36b6dd225822cb6b5009e6f92465182fb2254704261 0x18f549e2a1a588d5f5e3a9c9da729bf0e6e3ee8939d3d1a1ac9d28eaa5d303c94f1ef42bc867a44d880e4ff2a9069bff93878879a669f51a6a2faab19ff94ebec66bbc9f090d58bd6ab49f325df6d4b52d4fcb09f2203eb0726df658ad7f0d84a n118_5 s118_5 (by decide +kernel)
    clear s118_5
    have s118_3 : Nat.Prime n118_3 := Hex.ECPP.compact_sound n118_3 0x8cc9856f6e0e1d6fc99e8c9dfda08c50e2488e345969583d5a8ec1d1f9dccec504706367c3d4ed0444da45027eb92281cc326d77fab6f2f5c806cc848b5d1a35bd52c24d3b9a7cda53bdba544e91e230ae42f82afa804f4e33c00975b9c72f7c5361e2e1 0x427c2e73fc14ba5762a5d180d05e0d405d8d28f14a3e453fb66b6a51cd3c5dc35f6d6c92825ee8cb9838f3bf5c2ab867499b00af044878913a01ac98a41eab2d2aea345f42d58b3fa7ed8ba5a3544745ec36175339035a16969b0454d8732ddfb10aa5a3 0x63465e62ae0e60f49ca355895d89ce35da834586df6a3cdd8d85514261260cd5b10611f41f73cad94b35bcb952f95e0271359ce1a3c7dc3d3181a24783d40fe7f3dd65bf1dbfaa038440b83708e1c4242819faae615bd78fb547870079554e5d5bd08936 n118_4 s118_4 (by decide +kernel)
    clear s118_4
    have s118_2 : Nat.Prime n118_2 := Hex.ECPP.compact_sound n118_2 0x8a4d7b8c40f3145f40f5d9fb8c66189eb9672497185d60581bf0c25dcd3554fe4b5223824daeaff535cf0e4536418e322d7a61b807a0bcc4471cc10b8f11e1af676aa1b129b9a3b6a1a200d5ae45a5e76ea318ccd6c66b2c97bd776a848672037d1c624fd8af33 0x8788354fc72034c92f7cc463a40cf01aa90630e9acea8fd582f1a28f54bbdc0d6ac371f76264e604a80ba34272f1e7a1f51509d16005f4c63051bdb02cf7cc524ec3d1510a232e170f3a568f95a3756f4ccff41100d1a8192562ddf1e260ef2438d1686b92940d 0x7dc3ee125ee8f7f212fd88f169f5e2a05cfcbe9bfcb033386bacdca7db84d834d98317d8a6b9c0dc6fb3088ff6488827dfb31d83d25b043c5d25552833ac946e58dce0ed49f31bbdac3d475f6ffbba4144fe33bcc697141e5dac7944fe34b54ec2b64e1790f631 n118_3 s118_3 (by decide +kernel)
    clear s118_3
    have s118_1 : Nat.Prime n118_1 := Hex.ECPP.compact_sound n118_1 0x4315ceeb1370e3eaf70ac18a870ffc5497b8d0d139880c29ee809decea95cd56cb5ae1addb83c13832b593c5cf0f043e664680dbf04bbfb2879b9fcb8592ceb7b2ed9e70d0f8ee8a7797658d4f2db67f7175d46d51b7255f93511b08ec316da748bef39e33a5a02d7248e7 0x115481f7e99121b98f8c60ba395e5bd378e1766f86b082684c2a74db23024883b8bc69d5d664ffed1210284023a06dcc7dd07c094d2cdfe953cbce8a3546d64ac8eb15f79f0165e279403e0bf16bb087eda5bac4b28b857beaed62f31e58688b4fcd4edfe2bdc7f151d441 0x2abf831b3f335d505c5c29ed3c01ea3be319045f9682497bbdc15dfae83c1899876086cb34630b1c47c861a0aa8495cbb78259c6c636701f04ade1d74d40b3371290a12d405b79388dec6850c75a6fe85b930a845a8474fda630b83463609b2fb6b1c0e1b92a1d887bc7b0 n118_2 s118_2 (by decide +kernel)
    clear s118_2
    have s118_0 : Nat.Prime n118_0 := Hex.ECPP.compact_sound n118_0 0xc1902dd7faa6baec637043c99d3dd49c73c91082e64c8055c3afaed18b8d65cf8f835a402ed121f8abd6e34598566b88846f3d86cd5341cd4362e52dc8d4a237c0ccc5ddd7db8e71bab31b187dfb782af8f6552ba885a4eb5348eb5ec3d8609f6d44e1fd7b89d24172a009 0x112359f379f1561ee418627396fda3076d712fd27c0edb540877fa626e70507123d13799e0708c90d9b8dd5c131173fdf36d0f7b7860e307de7c6eb899d9c0500152cdc2534af5ad8647fabdb97c4ed43bff946b7a7d641b0fed9eb8ec9b8340ea19781a57d4ec8dc7ece77 0x5a6cc0a2766e79aa37218226b2cbabdcc18c1e9e6eead54d991d1de1c7e6dd80e5af9b58b3ca79f4c37b7699edc08bfd326b88d47920c9d620dd7188aaa61781988f499aae85be782c86b8bbf0d023a76f7a8eb34e72b98383041263cf27fc72f97a36a366a423ed79a438 n118_1 s118_1 (by decide +kernel)
    clear s118_1
    exact PfA38771.pock_of 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391264651367 326029174278 2 896 [(n118_0,1)] ⟨s118_0,trivial⟩ (by decide +kernel)
  have c119 : Nat.Prime 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481084929363 := by
    have s119_32 : Nat.Prime n119_32 := Hex.ECPP.compact_sound n119_32 0x7a74be1bea9f03cc44c85729ce97c6330 0x126f77e6e5efca4d506de6fec41271a5d 0x49003251d44a2baa27ff3195ec87a63de 0x19024bca79a48241ab1bd2b729e413 pc129853991057795442876330460444222483 (by decide +kernel)
    have s119_31 : Nat.Prime n119_31 := Hex.ECPP.compact_sound n119_31 0x223d1600000 0x12963e84cd55ca1c5c1ab8ae3687ae10044 0x9294aaca1b4715a68c61f860bdc65f2ea95 n119_32 s119_32 (by decide +kernel)
    clear s119_32
    have s119_30 : Nat.Prime n119_30 := Hex.ECPP.compact_sound n119_30 0x0 0xf52e380d1ec0ad8c9a6b63c2b570802bce348dae01 0x600c6b1e7817441dbc8ca2f77f5cdd6170a2165bf2c n119_31 s119_31 (by decide +kernel)
    clear s119_31
    have s119_29 : Nat.Prime n119_29 := Hex.ECPP.compact_sound n119_29 0x0 0x17a08f880d328d1764a591c98ef169c12ba6caafc41fec4400a72b 0xbe0ddc5fa9ce9e8692c66ad219fc84199a2f770a9647fbda80d21 n119_30 s119_30 (by decide +kernel)
    clear s119_30
    have s119_28 : Nat.Prime n119_28 := Hex.ECPP.compact_sound n119_28 0x31463a3 0x1c22ac00a437c915072a908bcf4281a126cfcdd8110bb23f263abfc8d8c0d9 0xa63721ff7df806d9c30d7956167d89afc321844292623b1b43dd339023c52c n119_29 s119_29 (by decide +kernel)
    clear s119_29
    have s119_27 : Nat.Prime n119_27 := Hex.ECPP.compact_sound n119_27 0x0 0x5b6101181fe1e10f2dc7507b471e17d2a0727013e764eb5ea91d63e1fd4cf485f7 0x507512c5132c5e3db08f99dacb460d671b1284104cbb7de06be16fb7b13772d631 n119_28 s119_28 (by decide +kernel)
    clear s119_28
    have s119_26 : Nat.Prime n119_26 := Hex.ECPP.compact_sound n119_26 0x1 0xe3f898acfae14181e02654d5e97e52164eceee2cc59fc6d426b8bef19de864350a 0x9c050746ccdb6bede66ec42effd7ccf2b794a1527e9daa2b399122076f82a4462b8 n119_27 s119_27 (by decide +kernel)
    clear s119_27
    have s119_25 : Nat.Prime n119_25 := Hex.ECPP.compact_sound n119_25 0x6fd14e4a92ecf7779773dc1157fa58870def10c85933c195a52078b5ed4f18765998510b 0x202cb516a61ffdbaebfdd95aee3bd0854e7e619583fdd724729b93f266db891dc4c4e228 0x2d4a1a8eec613621dcdecb29b168052e9e822d343514ad72963927f763576f99f97275f4 n119_26 s119_26 (by decide +kernel)
    clear s119_26
    have s119_24 : Nat.Prime n119_24 := Hex.ECPP.compact_sound n119_24 0x2ec9a4239cc53c37f558eac56e579b5e08d444e968931b7ace1a5735c8c903c45e464d2d36b0d1210b68ce658 0x2ce561cd801d6ad1fe7be251cc06ef73af96036540a5b4fc7e1a48115dbb6fd776692174c5cda9ec9bb0c80a8 0x1d9a3ff1cba4d1da2d84913d5b21a93f44b09959b79042be0c55de2c60335f28b662241ad64ca227bf52ab985 n119_25 s119_25 (by decide +kernel)
    clear s119_25
    have s119_23 : Nat.Prime n119_23 := Hex.ECPP.compact_sound n119_23 0x1012c18a6dc0e6c87214f1f551ba017409974744e8c6a731482508cada9a3c5c981942d4ffdeae13dd69a98873678c29636fe8 0xeb8d869772121778a0bd2312761c719d8e72c83945de762af6f4b5bfa317cb011abb8269b32c12eea35e5118bb11a8c1164781 0x71067f8f7b6faee49040c9c87dc234c00ffb87291c18c96bc0b20c3459468c05a758022e0657bc8d8dcbc1c7dbb434904dd5ce n119_24 s119_24 (by decide +kernel)
    clear s119_24
    have s119_22 : Nat.Prime n119_22 := Hex.ECPP.compact_sound n119_22 0x29fda929518a13046460a01e0613955da8a1debf65522676103285bb81aa1e07e6d269ee96bfa2321eaa9c6a82752cc6ca7ade52135b4eae9bf 0x17b98b8283417c294b76a49151da0134b01461f64f1c80adb6b81e7ec617188e3739dc7cbdd24989fefcc466f01988f32e98aad2abad751a9ce 0x108c5403b3639bdc9f3c5cd4a0928c3495e0be55eb61d9c31f93f427e15e4813c08b093d5fce800f871bbc04fdff55361563872018ae0ce65ee n119_23 s119_23 (by decide +kernel)
    clear s119_23
    have s119_21 : Nat.Prime n119_21 := Hex.ECPP.compact_sound n119_21 0x11d078f859c27f2408177b9e5f24642d27f08335637c1fbbbe947c7cedf697eb7f3ff48e563f1035ad465714b1a287e97835f3f6716933da362fd758bd 0x5e2a41b8c914a1ccce4d43b30d4d62453d384345dd4934536d4dd73fc43fb63a85471f660e2fc6c1a8fc28969ea295338c02faf6e3c3a5f1b5c95ac11 0x9f2d351d46e465f2e8753a3c88e6ea1ab4a33d725f906acaf23874413644e7a4932b7f6e608d4695aefc85c8a4c3a0715f758d713ecc847af0fba1732 n119_22 s119_22 (by decide +kernel)
    clear s119_22
    have s119_20 : Nat.Prime n119_20 := Hex.ECPP.compact_sound n119_20 0x278164b8f6b1fb85ddfa2b8b1ecd5f34181d2384240a5553765b45a700f3595de69290520ef60cbaf3f981cfc7bf0d3a5f2670094d1337634723ef01f1ad7813 0x2b8f88a7f37857a4cc7c1a2de60aaeb9549a8ee4d8d42c85f606bafc25335e2d1accc03514fad3ef4ed3a9eb06654ad53276213a4164211aaea03ae502717f6d 0x8dbaefdaa37e5d2dd52a9b9fc89094f857d9835faa6f9a68d526565a2b71f49df73697f59345eee66e81873a0a414aadc2918dfb38c83407f48762d0bc9ca7 n119_21 s119_21 (by decide +kernel)
    clear s119_21
    have s119_19 : Nat.Prime n119_19 := Hex.ECPP.compact_sound n119_19 0x7dea33a28f7214e64b98f717f4be7a04922d6f16ce29e2622191e32b1d05c62aec895834302d4388c0f12c7d4f168947a1d6f5e9d411ea990d2dab8a62e5265a6c704 0x254d9c0550992a59a9929f18f10cee2ded92dd722a498df005e0a17672a5f50f61603ed3696af0540d5470768602f33f3ebfeca5bd9b98c97cbc325b3ad17781abdcc 0x466d14be1446085845d16f9947f733cd5bcbfaba12b810a16a79efff8857be18ee0b890ab5cde1bf3aeac5f578ec36bfcc72bd202f4bec471b20ca9d2742300f47e99 n119_20 s119_20 (by decide +kernel)
    clear s119_20
    have s119_18 : Nat.Prime n119_18 := Hex.ECPP.compact_sound n119_18 0x2592fa6089b6118f6e9e196f2b68ed01085445349b0c6889dc2c0d5d9eccbb758499518dce1ce73377c4a36fe3605024d553cd1cc4d0328e2c1c34ce32f6d7ebbd97b9f4a 0x2bc41686d5dc214150c9c6e0376dcb70f20f36963bff7bc12541045fdaabeabb57c04863b82adf83734bcdbb87db7ac254d309ca5928d77ad0365daa3a68da3f370e835e3 0xc0ef6c31dfc1f1d185233a56d1c0b7da59f3859f069dc9b715113e59ac0a0e10589a28837a78be7f04cf9d68bc313da5f38e97a6de99b87e7da5f0611011edfce973fa3f n119_19 s119_19 (by decide +kernel)
    clear s119_19
    have s119_17 : Nat.Prime n119_17 := Hex.ECPP.compact_sound n119_17 0x3d9cdc8989dd384771f6001a8ef987ccb54fc6b5c2f682aa95a984111b2420f9009f1cb54d4c91ea79583d248bef7d54668edb5b5130258dfcdb166d40b978d6fc073a9b65eec52 0x91a5d9188b0e0a20801906700e51b924b7fa7d030a58762be63aed3bb2ebf0c440249ce2daa3dc9d7801ab3543fd01fb0a6d4cd70221387f9c02468ce1070b19fa427e284e517597 0x8ab3d10670bfec96b9e1a1f285ded942adf9b5d1e7e784dd0f4a95e80a7a66d5ade5999b93fd89c10cf9da6381fe3903ad737de2c3db05737eb202fcc521c0a5893501746b63ae86 n119_18 s119_18 (by decide +kernel)
    clear s119_18
    have s119_16 : Nat.Prime n119_16 := Hex.ECPP.compact_sound n119_16 0x43cbc0c2c105e3b2bb3279ea707286f525234bdd9391b85267bd43520c2c1259e5bc9046635a9bbe416a3aea42f827657e46bb01b5158a6f17a786815f3d2f8408a307cf1316649e0ceff75c0d 0x488fe7710b185aee5ac8da2c94471bd9f79f7410747cafb2846949601636af723120d537e45c69308aba51c655403a5ef1696e453e53f3ad38dae6d26e11b819f562bafc3e950cedc9106b818 0x2540a1c7b4888f8e25d35f2d3f9f1f48bcac67251589c096e59616fc4a643cc243d8b3bdfe2ce270eeb65d2ee94cb7b27e86f64a50f8fb1a82ff0ad786c472ce0a8b08fc3b30c6e15cd6739a64 n119_17 s119_17 (by decide +kernel)
    clear s119_17
    have s119_15 : Nat.Prime n119_15 := Hex.ECPP.compact_sound n119_15 0x42bc32ae6ec8657b6c5695063791ba16b08e3d914c855dfba296bee0fe31c00ef59b24e5d0084a8e4568f6042856b70f270897f8405a907724f0040a133f568064e83945e0aedfaa4750842265c110 0x6d7c30de11164add60f19d170f87c7e0a67ed4d931ee19cb4cfc79e6e54c37ecd05ad9d6f61021cdb19824f40c74b63002d17eda8527282378fedc25bd9ec79a04e11262eecdd6389ad2297537a3f8 0x363df2b2a4bc11ff4134d05aac14606cd24689213f8abc6306f9802b78228f46209ce668edd61024a24ea5b5d7ac604c63e0a69de52ab620023577c2d194a70353f73af6fc909fed015519c3813261 n119_16 s119_16 (by decide +kernel)
    clear s119_16
    have s119_14 : Nat.Prime n119_14 := Hex.ECPP.compact_sound n119_14 0x27174f18ee6fd7cb4befd0c4dce88d4e94d3f724f78d24da5307b1feae419ed8616de73e30368c99bb7abf17c9f56ed5dfe7da48365448b1b9f2f8a8fc4516a0cf11f84cbad41a058b8aa185c910b2f6d8d 0x6dc000a03efb3467d89d63ae8fd91a5a7f21defd2921c561c20139429002744d4c36f2bde071a38539ec6e8bb51ea7be5b14400013e3bf45c23a1271d1969f527e0cfccac87c29b2ee4c8de7eec2d22b9a5 0x6ae2e1ad6b4557511a127a7573d220c678a66ad54fb9c48c71ba249cb9db79a03fb16f8495f1147ea656e7025781ed8e1a0411afd4ff6f5de338634cf656d6a93914db870270d90326387f19170b66f6fae n119_15 s119_15 (by decide +kernel)
    clear s119_15
    have s119_13 : Nat.Prime n119_13 := Hex.ECPP.compact_sound n119_13 0x4671b4517e31a67fb0422efbf8885f5cfa33cc61f782d065a50c8837f63dc3c1924727f3ea7c88afd97cb09ec4adf6ae1edc1c21b64a7eb424577cfce49e0044c8477228084035575713062a4b07d80491f 0x4628eefe6514579234fb8c80360f6fa94468a3df4221047b9d64f261dad97dd1894eb64469544e31bb1d9ccce8515269f310eacef3b5de7ba051dc0a36caaeea41989488f334a6a3324f1377c6b05aa48e4 0x11576888f10700416daf014a1117002eb242906c1f00356dc292c16ae4060f121c14f869bbeedc67697ba549ac229b187235b6abaa3074f3bd2c7938e8003385f05a051015d45dc48261c1594714ba36d19 n119_14 s119_14 (by decide +kernel)
    clear s119_14
    have s119_12 : Nat.Prime n119_12 := Hex.ECPP.compact_sound n119_12 0xc2278e627484839b4c2ed973c657da90f08c3ffe31e30f31ab9889d7e1622bf8fb41537379568517e0b11409e62bcb94c7d03d5f1174aefbcb5ff50a182f9a55a4cbd3db313502f3e32bf2aea22905c5330f26 0x1de81bcba5c1181c03e7b066f370abdc45fc993b7bee1a7b4b16366ed9910c497112a08e49e2198470957bc143dad213c582cf46b81e6bce490e079684479d94b37e130e3c8e3c6302879905b70f1735fb25ba 0xcdd553ee4f9d8e54cc0a90b03c18124959683a3385f79643cd475d83f919af5fd1748d26e1e0975d525114f82d0a48021ad3200283b4365e07d4c63e8c824b61a4fd161981ad383cbaad379893f1c8ac327f99 n119_13 s119_13 (by decide +kernel)
    clear s119_13
    have s119_11 : Nat.Prime n119_11 := Hex.ECPP.compact_sound n119_11 0x5628d779d09cda1769703491cd3baff13e6cb04d80cc9edf2fe9b5860d5c89c138b057893c879645465d8aaaf938d0769ad33ba6b0e4c8ce57faa13e4893aa1d42dd837cdc8070e93ec9f00f1b9e845a3aa01861 0x2f214e93c52e1c04db95325ce7668b0286d3b80a29d94450772b851c7d598a23bd6d5a2877ff50085fb7dd3e461b88706e75a70a1d7cf69456820704af091de84d3f44cc5c685c4dd25b3bb78659d4c142ab74712 0x10a86a0ebbfca01fd6d750c0a4e104051e548059348b5295a6a58e8b19115470b5d36600b536112c16909b1bcad9bb650b78df0e98ca1b4b60df1fd092d68234f98157ae0088eff695c1a4f797678835979a91823 n119_12 s119_12 (by decide +kernel)
    clear s119_12
    have s119_10 : Nat.Prime n119_10 := Hex.ECPP.compact_sound n119_10 0xc72e42f016cd77ca4eccaa15e93df08309c8cd44ad352a205e34456106165d1bd69339e073940f30e1643419a8ee95d761c460ba367a1aa9d322ec2728590cc0632f658d283396d762f5c5ff22c235418f62dc703 0x12559717eabb0e29cb0833072eb45d4ad3f2bfea17ed31c0220c9ba1f3e2dcaf6298c1e142d76cf0119f2b908dd1b49e96ad57e43f6219e6f5085f9707991ceda4ba33d7d77290a577c88b3edf0750197b0d09c7c 0x3baf0e17c97745dedf05a646d75a3228824f56b0fc9ec67d00edf79ff0d881b9ff1a2d4ff0c26a4decf5bd3c3772f3c9823d1b8ca0ab51fe1802c16761058681f3cd67611627ee0295e426cc0d97c73bfb79a8dc6 n119_11 s119_11 (by decide +kernel)
    clear s119_11
    have s119_9 : Nat.Prime n119_9 := Hex.ECPP.compact_sound n119_9 0x1 0x1764dfab84b102579873de0b9f1e38aaa8e68342ef5fb2bdb114bcc9d65a98516b9355e2282df2abcb8cf30440a999323f991d7c0003140144a751e2d16253256071f1fd8e72a56e1baf8743868fb88bf53c0a7bc02a4f9c672 0x301c603befad3afb6fe40dbac84245954c0b7dbbffd8b4062e0d0c7ede4bab06fdd6b8efd452ec4e823f95a38b4ebcf6736f769535e391b0fe0e472959941fcd680b99c75d41e6e4ac01e3126cbcb7b09d1997434dafa12340 n119_10 s119_10 (by decide +kernel)
    clear s119_10
    have s119_8 : Nat.Prime n119_8 := Hex.ECPP.compact_sound n119_8 0x39a7d313c01947442de53755ea377bbf67f49398de69ceae9e49c14e7c5de77809f678d0332eade42e21d3d9a5a64f19464d3cde2431b48f7e449b202c3d8652efec49f40c4326a8c64a91c70b726e1fcd4096e0099fadc2735 0x1bb68cee75aff66e9ea54d3fd5862d7270bb0a8679435bcc5b6e88606186fecde8d44e42748f6442c917be41fb187b049d1e16a4fd4792ca7a944721ece0a5523f6eee0b65ea8056c0ed6f317d9f3f416f597c8f5633215bb8fb 0xd19a2a3733d34a8e4bd5e7a5502a9a3deb4da69697900fad0d357557cfd0f118986f57a72038076c10871fb8722c014c485e2e10262bdb8231daedc78c17cea3dd29b4291f3ff9df3ed4665275539d173edb65960f40e06ef90 n119_9 s119_9 (by decide +kernel)
    clear s119_9
    have s119_7 : Nat.Prime n119_7 := Hex.ECPP.compact_sound n119_7 0x0 0x164a867c5ebb5726f6670978fcdadfa194d0d0e12ab023c5c073612033020aadf895edc8d704ba3c3939fb5c7359416ca1de4484e63f8aca7b6ccb77e4372469afc87e69ea2e08e2f537d1a58555ff0ef9a9127fc956de5a4f3d 0x1931f01bcbb0ea18588debdcf2a2c7574289aa30d7e5cfd67abeb9b9a447ad9dc1e50e0f63e296d9470e14005808f38295e43c0351cf3f1cdcd8e48eea1ace2940a1e9f0d67c52eab3be678b20ce12218ea2bebc601a7d3cb0e90 n119_8 s119_8 (by decide +kernel)
    clear s119_8
    have s119_6 : Nat.Prime n119_6 := Hex.ECPP.compact_sound n119_6 0x9360ca884d19f75f4105a61c4602590f3ad7b5b0307a511ea07efa2c255b174b373f11b8b82c39e57d606fcdbc897fe922e566b29ed3b4f39f24d32e9049dfb2acafb38ab027590eda4878154fc21f43e8dd0c3e6f91738a22f8df92b67fc 0x186833795dabd8b31085cbeee812e70fb53742eec64e2ff4bb978b0ce277e6a24a3d7092560e7de30230d73c9972292957db86339aac045e5fdfb12a1ae778b6f0e2fc4f8f3f686611775004c181297fc1f2e9202bdf0affa5b604668f03a 0x62a243e25900c41410346fb555046c7ca9f8117ddae261303a10d0e20f2ae4896533d8f9f10eaa0c9ea6c5b87d6f30ef2e972b4df64cf6b232c8f8e43a6f7d641309f5cf08b0918b4236aee7d5a2d9e1ee10b9ca630a4edca9a2379c91a70 n119_7 s119_7 (by decide +kernel)
    clear s119_7
    have s119_5 : Nat.Prime n119_5 := Hex.ECPP.compact_sound n119_5 0x1e0e0c4d2172cb7a5f255897ca4a410b0c19ad45393d9b00bf1f5641ebdbea2eaafc71e02370d9ccc120c193b115459854de8294ff3912967fc66407720db7a422a2e173655481bb8244dd981610fd32a2a48a110e208fbdad75ed6ddcea3fe421427 0xa32f389eb6e13f43b6a607152eb3fd7979f9e4465c105406fed626900de15a9d55bec15e23ff28c8f1e1d21a20f2a6a661b67e9dfd29245c6d5bf60bc6b5dc8311194e78a5da592f3e3329f413649447d6701f12ad67db8abb0e6ab8b497a4e321b2 0x1a36fa6c1713d8eaf846f775b9e2bd357a9cb711872c54c29d82695feac65d9106f8b54f3bbf5d93aadb402880045558de71991099e26a20e64c51a2bb491d0adad6fb138972f5eb1fe53d7c0836fad7df6c26d9f6241a74fb4aaf0451938423d5e20 n119_6 s119_6 (by decide +kernel)
    clear s119_6
    have s119_4 : Nat.Prime n119_4 := Hex.ECPP.compact_sound n119_4 0xcd0069f2e6cd02ab7d1860c1a39d24794f1acd72e0d6ae4fae5f5066f3ac474a3a8c2f12e1eaa81356cfbc11d7ac913eb4c6a0d8098b5258956083bf5861416efff2cb90775b48304ad338d70d66ae964b0570640053e6195231b2045753bb3f7b03d9637eb 0x8e67fd0d7b819dd923b67c5bb6e9c30eef2fb7023cfce5ab032140f3c060001619d16cba743764a71d9afacd1e1c21a76171bf041915bfd72b5a8956b55ce54e8851fb9a23257c59b0922cd97c420070af037e3b7180f12882e0a436875e216e6975b01a37e 0xbbf999f06ef3e8c88eed32007c2f79d3f1fb6cb369b1b5ba64ddc0e5b284fbe17e0fb08dd645ae3eaa97e29100476046d6229c75770f1cb06988df53977eda4ebd7843808d1db8bf4f743f140e9de608341f27123553bdfcfa74de3224781b7702d2f304851 n119_5 s119_5 (by decide +kernel)
    clear s119_5
    have s119_3 : Nat.Prime n119_3 := Hex.ECPP.compact_sound n119_3 0xe1ee085ac9cd0bfd91f78fc2a42ebe11267949b72fd567b7a55f07b4fc2680bcf7fc2d2f9e2fe3a4bf0efa845c9ca294c06fd6c7044b258173712c67d86923f890e8650234022f2bee364f12951347a6ff7210b1c0672e35480836acacc6fd4d1d80940de5fcc07 0x122fc14ee3358c79c3bd51a36367dfb8aa17e329bad3ec0ef15f5e67cd359541f5d0f06e2a1c081ca3fcc39e4c9bdc9f616b8defc7f0c7c9d84a2b8d9757b4ce2db864c20862df3efda1a5b014e32e6a8b0cce2e75b190bc4f13047832590681c5a16b3374a403a 0x68e328a2571207e50a6ce88274ea1ff93fbb882b97c00108f5434f71150f8a9720470069c9af99b94a7e3644157563e3dde7ea1d11872bf201a76cee3f436c03ebcdba5d60d89317cb48bd590d67aff11afb169690f5caaa73ab1c5d66a841f55947235af049210 n119_4 s119_4 (by decide +kernel)
    clear s119_4
    have s119_2 : Nat.Prime n119_2 := Hex.ECPP.compact_sound n119_2 0x2d80c4a19dab4001db60088ae6fcfd36c8967982c7f9a06cbff30a5b93cdd564f397713d60578559a4085f5ca9429ea95ce37354035e8d1a095fb4cc9042d6a2de0ad3f445ea72ff50fbe340d368438fed74359bc7b16d0dd9b5a9a5f3148e2bdf945c6b37aed05bc2129 0x89ba7c81f69a79d50cf685a0dc97a25bf02033817e41471d4f89ed2e9507da27590f169d71a82cf349cc6628a371a5c50296b4a87ba01fb37f05c923cf341e212433b4ea30078608464285fe53ad1270744ab94b6c4f1516df44ae0637dabae0a7fb1e13d01c187b8a00 0x4a7258582294fa2ad62f9944d54e5c1ff3d17361316f53098bd9cc645bb9b18588c99549e776a83daa4bb88a661b01b8acf3e95af9adb8225392590b39341548f30b520fd44968ec0aa5439a44c6b4c3f1dd4140ad8b85a4b9e101b0fde53f57bea93eed259eaddc918a n119_3 s119_3 (by decide +kernel)
    clear s119_3
    have s119_1 : Nat.Prime n119_1 := Hex.ECPP.compact_sound n119_1 0xfeac8cf546266dc7cef64cdac2903933a1a09c2d082b02cd2a97ebe504ba43a980557e25dc85dc49b6ad6cacb754aff085d3fa33bda5bbe985176cd47d02f35faad7f52447a9ac837e8f833e12f56043df68ecbb76de9924ba565be4246161a79fca843fad127a878c191b6 0x136e22c77bfc160a042ab99a7f2e84272a0f35524571acf4b9c2f76c74f83a45c05d88da0984973782c6d7788cf52900a4b5db39e6999e802fcad3c590e72cf2d326b745541db1c2681d820901654c8de6b97694d15892ba0ebedd5cdece508f8f6e194cdc91c9d8f48ceb6b 0xdfe3e9df105d44d735112fc3e213c294d7a552b3b2d41ea8eb4b0075640c5272b83c13d27565e943362d3e174a65027d4ba7b4f7ab51ed7e1915c42191af8e89a93c55b43f0e3e059e5ca7ec38d81cc62003daeb2e0fae9049fa82ee5bc5c17b546bda18a1f0817422dd17e n119_2 s119_2 (by decide +kernel)
    clear s119_2
    have s119_0 : Nat.Prime n119_0 := Hex.ECPP.compact_sound n119_0 0x2187620ea0d95f8d5c9e95ca031223b77cf35eed222a605dfec580480d6674d6a439b842b4d709a3994f21783db216d93449b706c1c5e15ac192513d5426980ee737ca4f60bc5bea19a6ad1e329cba490e0c026f2d725740d1dcf39eda18d45e87b69b673305603dd028420368084 0x3bd7b46de779e289fdcabced454a37966d1fe676c326da346f4fda7bcf9a86be33d6079c9b7cc6b51aa3a705e56c6e7f021c8b8cd8d308a915c546b1767e360be087a18f7ff920b86c75f9ed5bf183ad8e62f16b2c8741a6522c1df3569a96c1f4eebc5743fc63f4374ffae5302c4 0x35eac3f75b02d285829e8aea8e88d17d34ac7d5109eb714f94be89c015b71bd976fe83686807203272c344ade6b0c12f926604262e8d607808e14a9dc6517ae1f78d46356eac99c0590dd59ddec3c898906137dc386fda23b9bdb0a91d67f6854d357a4a4783a8b89f4dd02ddaa1f n119_1 s119_1 (by decide +kernel)
    clear s119_1
    exact PfA38771.pock_of 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481084929363 9185442 2 906 [(n119_0,1)] ⟨s119_0,trivial⟩ (by decide +kernel)
  have c120 : Nat.Prime 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024596560507 := by
    have s120_34 : Nat.Prime n120_34 := Hex.ECPP.compact_sound n120_34 0x0 0x2334e8bf96d92492356fe99b3436ea93 0x4b397ae0c20e62f759d40296ed37a31 0x8b5303dfeb657ab22579d6ee5 pc689900408094087268760370900709 (by decide +kernel)
    have s120_33 : Nat.Prime n120_33 := Hex.ECPP.compact_sound n120_33 0x0 0x49e824b447e25696d7d30d85e6a13ce06c904 0x13dc88d200fbf9c6236408d08e9de169a4f62 n120_34 s120_34 (by decide +kernel)
    clear s120_34
    have s120_32 : Nat.Prime n120_32 := Hex.ECPP.compact_sound n120_32 0x0 0x464bb578b6065f24eed0328ecee04d0e0a170f2a3 0x264c451a951efcdaed912caabc94c4923ca848fb n120_33 s120_33 (by decide +kernel)
    clear s120_33
    have s120_31 : Nat.Prime n120_31 := Hex.ECPP.compact_sound n120_31 0x0 0x65789a309448835f869524a6f33789641ca80f911cb 0x4d0e0c4deb7bb632c17dc9aa23ed361e851dc82a110 n120_32 s120_32 (by decide +kernel)
    clear s120_32
    have s120_30 : Nat.Prime n120_30 := Hex.ECPP.compact_sound n120_30 0x1 0x32e8f21c0868e0a093ab6f2deb4c3262c1b0984f42a8ac17 0x8c829115fb3cf4f82b4e965316dcf3d2d927b76a125d8aff n120_31 s120_31 (by decide +kernel)
    clear s120_31
    have s120_29 : Nat.Prime n120_29 := Hex.ECPP.compact_sound n120_29 0x0 0x175fbc53893ac18ed851e2b9823452e92c441abb2db52538600103e2b2 0x4cb2661517c7dd70784fd21442ecd4faee1a2ce3b3e945bad73560e4c0 n120_30 s120_30 (by decide +kernel)
    clear s120_30
    have s120_28 : Nat.Prime n120_28 := Hex.ECPP.compact_sound n120_28 0x28583b6d34435f8ec5c48590461adb88d53c3036dc986bcc414477a4cb82a8 0x4b3781acd8f61dee74319ae9e6ec0f9341cb045ad75589bba98c78c1bd04e5 0x2425f9a8a51ad7df52f07f3afbd47770e20922aae2d33e02d5745c9de6d870 n120_29 s120_29 (by decide +kernel)
    clear s120_29
    have s120_27 : Nat.Prime n120_27 := Hex.ECPP.compact_sound n120_27 0x19ef4d4c409b973c1e39e096cbda4a9e3dd0ec1f956acf62dd5617c7c267f221fd893f 0x67c67fb096cde575ac76ce38759ec5274d006dc349f8275eac37140a56dd6f0ab9fa0 0x48fe3db5d022649df44560187b1ade7d05278c19f674f24832329f8a0d7842594eb02 n120_28 s120_28 (by decide +kernel)
    clear s120_28
    have s120_26 : Nat.Prime n120_26 := Hex.ECPP.compact_sound n120_26 0x9a30a9b709be94eaaf0f3d246c2f81ecd1bf3dbb7a11b79c7e79724b14d0df03d23da5d05 0xe76f1a8efdb1b1560f69e968df5de9b6abe5295a06e93d319551aec648fd444c605b0d2a4 0x10cf42d1a1024c1b11cb15c2a8676e33a122944ee4ccae415b68232149138fc179168d6ddf n120_27 s120_27 (by decide +kernel)
    clear s120_27
    have s120_25 : Nat.Prime n120_25 := Hex.ECPP.compact_sound n120_25 0xc6bf73efdc5c6df28059676c8ea229c05116533768c921e64cb730a946fc85d17528922f0cde 0x6326d6bbb19bb37785ee14159549ec9ebc35805825f7663fb2c7506e5b4c433a0cd8f0eb3ecc 0x10046e502fa691c1eb55e442f7783ecd8fa839cfe1322f1d23eacf62dc04c41ad662b93e1d2c n120_26 s120_26 (by decide +kernel)
    clear s120_26
    have s120_24 : Nat.Prime n120_24 := Hex.ECPP.compact_sound n120_24 0xd47579777734d55238f8461648af4c09b34689ab63f673ba25ef199e73bd8ce08e706ed3df963f2771 0xa25a9945c8f1bbb307a482f53cf3c147a30aa2a32ea71f657e8fc4143bc9d902c55e0a6fb6f6d29cc3 0x23a7da295589d7a3fffa94e131c6c095da4fbc7bbb104920f7116242b727e0bc5757dbb08ba96724e3b n120_25 s120_25 (by decide +kernel)
    clear s120_25
    have s120_23 : Nat.Prime n120_23 := Hex.ECPP.compact_sound n120_23 0xad999d87bc75bbfa7d5aa93c4cea950e165485c89694f51485ee812a2cbbd6f1ddfe6f68cc1e3727dbf36 0x33b5a17406ec1ac5f1e8ecb76c1425438cc1b6f65f4ff677c52e4b82eee9a2e51f3496cb5f704faa37cd8 0x93d5f6aae4d1ffaef76797db1de5ebae51e1e79e6b5ff29518d438a4da42596f8807b6f0e9c3745ac0d2c n120_24 s120_24 (by decide +kernel)
    clear s120_24
    have s120_22 : Nat.Prime n120_22 := Hex.ECPP.compact_sound n120_22 0x6c547c0681bbce53b0f5dddb8530e87936aff537f4997087aaf1c84da2ccf1206ad499f2c7e6a246861e3d1de84fb 0xb8a87d378a1e2ec0cb4a0c3fc47fbc859060bbd621ec496fbc6d9dcfec35c77a9a717b2a92074e23267b46d01fcb3 0xc17661b0497ac00519872695ec834c46946d8585d21dcb027f7df182ae09273c01c50625209878964d22d9cc8d976 n120_23 s120_23 (by decide +kernel)
    clear s120_23
    have s120_21 : Nat.Prime n120_21 := Hex.ECPP.compact_sound n120_21 0x9cc2703b572fb23970780af344e888a8d88f994736411339bc3dee7abda14e8f3ac10b00420df13d936c4f0807d96a2 0x10d719e69560202f3a13fe9088a74edc1f3f553cbdbd534e0407703427e1d35d0169377047dbb11efee2f61ce6444d3a 0x45341c5f5b003fea0576c4cb3a9c0565d5319345072d6cd132dd612cca010d2c6a2c39fbe125ef118d9a326481594fa n120_22 s120_22 (by decide +kernel)
    clear s120_22
    have s120_20 : Nat.Prime n120_20 := Hex.ECPP.compact_sound n120_20 0x12b1a31d0a55b5885da77cfdef0fa291d6961b8393050f0999caa92d37f118abda5b523c23f6059813def7488bef91c5a68e9f5a5469 0x184c2b8d8ca124598847e3022cf3d648cfabd76ee9f518da0df7145efce2b5e1ac9544eaa68cb907404e551fa5d927fe392d5e676730 0x1adb03d94c650ef16584f0612ec37afbcd5ecfb9ba7fa6053930b9a611d59d5f31d008171dcb4397b33bcc1cd386b70974aebea2f32 n120_21 s120_21 (by decide +kernel)
    clear s120_21
    have s120_19 : Nat.Prime n120_19 := Hex.ECPP.compact_sound n120_19 0x4f938295221127ea36df72ed22c81a72ce540e435d1727e83c854501e861680add7cb885f780a5bb83e1c2d433036b4b14fa3fc355ac3 0x58a28364963d5ebb3310095ddf4795593cf008ade5491a14916f13cbb4f032e919d5a11210e253a41cc7132602c1b87a06b37fc43ad3 0x19694d4409ef06866425bc89e95f1e7a0d28fe1c8d86b7d082ec1e56f2033b9a6a5cc61cc83f62a551c92b7d40b181ea5b0b23bb9fb00e n120_20 s120_20 (by decide +kernel)
    clear s120_20
    have s120_18 : Nat.Prime n120_18 := Hex.ECPP.compact_sound n120_18 0x60fee1d418f15bbfbaddfe527b6f73e1d757576aef2514ab8fa7753ab9c1f0fa9d70e039cda11d5be99c300f6ca669a33426b330f9e01f182b76c4ebca4 0x832267f9098bf097d40bd0af7a405835993f33e2b6cd10bd251f8d7105e67347905dd33782dedfa1c13167e66d9791017250dab6d0ad72d48b6bc19eaee 0xa07816a16cfd8f65f54a494ef4450c049579a9594826a2da266a1d2c0d2e9b56930513c809b9841b2597b260ab3fc8a41692f7d19ca57c53b19f4ef183 n120_19 s120_19 (by decide +kernel)
    clear s120_19
    have s120_17 : Nat.Prime n120_17 := Hex.ECPP.compact_sound n120_17 0x21fef98847f96ba0cdb5af90b37d8c6221330c4bc426057c9d1a901880a4c1aa272c1218b925aaadfd5d66d2de740aa8b1e33d0042a63eb850fe48b9b6391066e0d5 0x3e6bc610d4b37c62385dd2ca75ba4485055ea344d8dd7add3d79d63d3934ca6879d9919aeb69bf654eb0b4bf5235ff507b94bb9f477fe4b288020970e3208c4717e 0x17c455549ce42358d09df81e61cb806bb0dba106cc66a0918cb06e225e25253c04bb82940e8499b89e00ce235a7cfec271faefa29e633de2bad175adb76525f59f8f n120_18 s120_18 (by decide +kernel)
    clear s120_18
    have s120_16 : Nat.Prime n120_16 := Hex.ECPP.compact_sound n120_16 0xdf6b38d3c2e83a4fc046d66a9c3424066273a76f3ef4c57bc8aaf9c05b28c7ceaa474db684c65582adfbed09fca62a526ada5f8f09e2d9462f556c47c3dc4df868fc781 0x1ef12c266890248959ca1ba6e5fa1146ddf7e03adccb488f8a7df624cbc1724388d2092e38e922cd56604b209ad96b77cc568906479290b54a24c21b65a294444f3789f5 0x2a280eef1b47a7c356b4357ed2da4b5e8dcdfe0e22453a71a8fc28f58b9199597708844531afe217188113d481d1b5331ef9375899068b3413828ac6d18bee64b9d5f167 n120_17 s120_17 (by decide +kernel)
    clear s120_17
    have s120_15 : Nat.Prime n120_15 := Hex.ECPP.compact_sound n120_15 0xaebe7e843f556e9758acc28bc505512b065d53bd3ce5f43050cccb2ecefe437cefc11e6ff8e0798fa49c0825dba9338957a40bc3f240520cd68290b57ccabe2357e37c0849848d 0x32c4ec5840b5c69c0719941011eadb75e159079ef9eb40a3717141014347fdcb4664b66bfd873672e3f41a298d4521594c866c805b50e8b06909bd967d1de14645c4f45e3562e2 0xae767ea67027a85c5926a2739fcbe9d234fd2ebcf8a3f8285fcac852b7d85c4d5d9d93ee9eb1cfa7dff858d3a2cd557b20bdf6af34d1a85b0450c38bfc1980df3d0c03591a8e86 n120_16 s120_16 (by decide +kernel)
    clear s120_16
    have s120_14 : Nat.Prime n120_14 := Hex.ECPP.compact_sound n120_14 0x287e8a6c16cbd9617e7226c9230fd6c5634eee8203609c12aa269158bde5268a1c77a169751c777c284352c49f1e2ff13d34d22815aacb1a22ddc4fb1acbd5d787696115818d33bc99 0x2edf7fed44a814ad5d4e224da9c88c281a52394fa73a4e277eab42827a76592ac1e0926aa226f2ed1775ecd2c59f508fd2117ea05e822364eecebdb584e456cce5ead1fae997e5199a 0xa3968c8d76c10f42c2577102da27692db53ecb765b7e1ae9d66272ea51bbdf6e6e3ac5dcc40ea1315b4e75fb34e39a1f294b70a1ed942a63d1d335ecb6cb9efd1b9f299118df987ce n120_15 s120_15 (by decide +kernel)
    clear s120_15
    have s120_13 : Nat.Prime n120_13 := Hex.ECPP.compact_sound n120_13 0x184c2bfdbf50c01f6455067bd4b4fdedf20de17a515144f35a8d967054c095daaee2693ba7962bfb7faf21e65ae98082eba61a06669bbf19727dcb0d9bbc03a6894a6c16ae9bf01fbc0599 0x37f6f3f26ce1a50a8f4ef496e65b636f90dc5eef6b3bfe995e2b25fc4f4d905f7d23fa2ee0c277646104cd513d192939f28ef76fa43ec865638151f035327a604b35e7679960cbb4711d9 0x134e449f4f160ad5cf798f80d61a4933ee907d005d7e7de0b416d359b3b00ffc1b78513dd26b9b883298419502af74e477ceab8f89bde188440047bcde8fb99f60f9e4cc4a867690c46917 n120_14 s120_14 (by decide +kernel)
    clear s120_14
    have s120_12 : Nat.Prime n120_12 := Hex.ECPP.compact_sound n120_12 0xca200000 0x4b784928cdf200421ada240e1abd9d146646dcbd987291880fdfccd59447b2cfef0396e0bb4d9b9e91111c7d3cf32572747daceb7b0a085c0a477879add4d5e28d9afabab39af07a5e5be09da 0x5b3b2eb4d19bc9a5a00d69d32f037a0ca90ac88faf364fcf23cfd8af772e1871bc49f2dd876524f6590432db7b9944a673a4220d0ff85dbd1ac7e324b695fdb83c1e341854569bb1bb215c473 n120_13 s120_13 (by decide +kernel)
    clear s120_13
    have s120_11 : Nat.Prime n120_11 := Hex.ECPP.compact_sound n120_11 0x1 0xf0f00625d33835b60810ada33cf774ffaa72c54f3254b7c91d0b030d9a7a477a20fbfee5637044b232c2933b0e6daa4b0df80afd9a371052fee6dff5679941a233a1aa0c78b410cc4d4fab8612d0 0xaccfdd64d02537a60f9c4aeb3b0ad435bdaac6ef34eaf1aca93f5777e8341f3a10da2b7a32e8570465bb509f9e657dde942bb31b49d705290aaff42eaed22b01b92a4305036e5baca5b2d5f1fccc n120_12 s120_12 (by decide +kernel)
    clear s120_12
    have s120_10 : Nat.Prime n120_10 := Hex.ECPP.compact_sound n120_10 0x2096c25bdf000000 0x241c3f5319652571be50d2a74f9f05a9dfb8ac3bbb415ee55635e1314d9ea511c670c67b42d6d6810a27b698af40003e401f7277d1eb330df4a809170be4390bbac3d15862f881c13db369c2c8218b9b8ff9455 0x2e1c8f5e379a5bb1c335608c15640176f382a4b720c9bb1b116be2afb4020120d7dd4d752baed10192658de62acca51086702876215df87bdebb9c9a35c36acbcf8dc94d4cf4f74d790ef7bd5e68b8ba5a74a82 n120_11 s120_11 (by decide +kernel)
    clear s120_11
    have s120_9 : Nat.Prime n120_9 := Hex.ECPP.compact_sound n120_9 0x19490bc46c57c1aca52c439e989d7eb68cdd4161a19bd5417362587814cdf208ab406c8b9712e88f99a27f396c3e58123e783afb58fc035d513aa535419c898bbab2e8d967181938eeaaa3032eb136b191ff73e12ac 0x7b22784d6e72a9a552b75d117e90b8e03d11942bd0051f365671414b1492730e71bd5b37feb2b0f072e70d433bf7e28beb4de3e57fd6e1ace68e8976e1ce1e2847a9a0395efe421b7af467a72b1a41e65b3d0b9cb8 0x4fc91dc51375690af112a472449db83940324fa5f7a7180b5d2ef3fc5e40a20f4dbd295e15b2277e8266a7b672e7c3dfdb472b16a9951d8cfde43a31836ee5b832326146cf3ba81cee06d02cee077429a6d48ee8f3 n120_10 s120_10 (by decide +kernel)
    clear s120_10
    have s120_8 : Nat.Prime n120_8 := Hex.ECPP.compact_sound n120_8 0x39665ca8d18a5a0cd12a4ef683c2e49ff944b1f9d6277d790de0eb3c2798c4b2bb8aa3703070b477fa23d02e5fc0c55f759303524d7b5c72d8fb79ad04239044bb21537b7a4c89f9857bc0463bd1cfe5f6a83795793ec3d6d 0x5e1d3e08ed799e88bdaec50938c8d902859b56fe9bd7479471a64c99e3918a48263cfec9dbe483661000019897609ab76db611ea2b56597be0ec435507adb0fac2e076dde2302a5bed11ce201211fbb8cb44c0a502d182ff0 0x4ea032a5eb082c88cf3679064e915bb0630a5b9520823f5bd26af984fcb59681d10b5e3448aed311844982cdfa3e595a05a29929b9bb1bac9bc35c077b588041030415d65e0be8e7697d94ea5c692e8165370a4a62df68d74 n120_9 s120_9 (by decide +kernel)
    clear s120_9
    have s120_7 : Nat.Prime n120_7 := Hex.ECPP.compact_sound n120_7 0x13b7aece820aafb4a143d59ebc2f6bfc8ab6a79c047d2253000f549054fa4c098d684c86dd784584154e4e1753da68d6c8fc2422ccde632c05089d2cb1a247d55c9bc10e69ad959c131e0ea7abbcecec36b05aa2bbe4502ac45ae3d787689 0x198a355f235b086e8504155e4b562b6e5ec01dbe8912076afda432044fbae43ff56d73fa025a257668f0750c0f8ee40f77b39a8d58034ed3785b6ac7269d928503593bd50b481381e3ced5ad4a5b89c0d127420134522fc759efd4c73f974 0x83b291da9cf55bb5d4579bb984b7a95e06c2fde51e6103e6e4668ba32bd27fdf0aa159c4f5bcef257de6926183c8026bd49b39e74c7448baba79d9e62aa76778e70b09bc93da62e5fe3c0b2694dbd8e8ae1800ff5dc718c3f2712a42e962 n120_8 s120_8 (by decide +kernel)
    clear s120_8
    have s120_6 : Nat.Prime n120_6 := Hex.ECPP.compact_sound n120_6 0x11eed84b444b7932626d899db6f15745be9e641b4e3837bb9373b4a117d351e92d977dad5dc2e1568c2a53e441fef460f5a8a7e731ea00231f90b6df24a5c0afd5887e736f63cec59142db89111569eb226c2d7d55227743d56bf105929252c35155c 0xec31512d6fd938d85c5511fda56ec61217e2a4aba5adb7b20fac4718ca698afc2d8d28214c6960c3dea7e4418fb4ec4f78424ac050ea5c2d6b9c70fe0671aca507a6aa18ec515df309717220d7d4617e09dea4346409df310c83c6bffcb43b956db7 0x1343968bcf99604ea047cf4f209537bd04e0bebc401a0ec509088da423d2d50864d289eda866b2eda1e00a97124bc3bdfb6161eee6cd784a433cac1a69ecc8ceeb9f432643c6aeccd2ac7573cd25e23ff927b6078ef58e8f3d3447fe7a3a6ab0163e8 n120_7 s120_7 (by decide +kernel)
    clear s120_7
    have s120_5 : Nat.Prime n120_5 := Hex.ECPP.compact_sound n120_5 0x1ecc0bf3fa51168dee362c0eb47459aefc1037f8397886515d8da0e5727fc76dd082ebb28d18ff6735ae3f5bfe048d92a278ec24fcfbad7c1d4421aaf8dfd7b4d105f3d7e2f92a70be02a43da4fd1daec6ccaaa4199e1f3f4e06911fbfa0c103ebfb041dc7c8 0x1af4a74a8031ae644409024ae75f2898fe41e33dee5996e8298d00bc58710a869309b73583b04c8a5136be248ac398bdd64d1bfb4ff7c0e8e4b1a15d5ab45cb2a24cce79afa13024a53a8a1d5fccf18ec60d78721210119576ac679e183c48b270e5de907221 0x18744f5818a10be73ba5da3164bf0243710fdbe8a81569c4f444218ae54a57640838b9266c3f29fc36df484778391bc3f02fdcdb1603ee2c296f892746cca4cc7ca501b0ca093acaf9a7d74e5c86083863f52f6d56057ad8a7f2eed306ef88de8c9922c0f7e4 n120_6 s120_6 (by decide +kernel)
    clear s120_6
    have s120_4 : Nat.Prime n120_4 := Hex.ECPP.compact_sound n120_4 0x4aad59a1a7def9d7042759ac87b307b07245586c64bea1cf9c05929096dcde0b17edbe45851b09aea16c62e41f308e31602db24404b19e58044fcadda54cd46785604443d62f3b225796873957189b0f15f8aee1cd71e12c5b3376de31224208decace4942aeb6e 0x481ed2f8db795db946cf9ea151baf413d75a53a9a76d08e98207518f4df23093a1413853a2150c458a7e55e2b20ca82268d31851b0e8e9f9fd5bd4669ab0d98d8dd2fbf719dd7d2f97a148b13c1d70e4e9c76eb748813a8360560065218fa34c3b041ca248271af 0x3311bfd5da3d7248714319ef093173b4ea8e7757ac182791bee3dc8d0451cc1cd36b60a92bca8ed508b90ee6a0e0e6c4c800a43372a641eaf875f1a4269983eae23181239ddc0f92a3e77dfe81034788e1f09717468de94906d3363781212494ce4e4e546e010b5 n120_5 s120_5 (by decide +kernel)
    clear s120_5
    have s120_3 : Nat.Prime n120_3 := Hex.ECPP.compact_sound n120_3 0x1 0x90e24b9e9fc4c845bfcabae460d13b588c760cfb7d5ecf2cfe8962d06a0cc9b965b9fb3279e181f6d1acf2369949ab6b7887bb7c82a41537605d83c12034218329fd999381059122efbe97be1523bb2f9fd738a288748004a9f58bde93e10c5df038b830e1ae87b275 0x9c3c3bf9e4e2850f00b3a511dc1617c01f256bf620038ae802c18946b2a54bfa0650911c1e318418d1303b3ebc833cf5cc3049c2ceb5a83bc325ba43043abe4f0895aa10ae0ff9ed0c9d6e2dc13f122fb1c0e1d1462b14907b32677b3bca307251c44d89a974bd02f7 n120_4 s120_4 (by decide +kernel)
    clear s120_4
    have s120_2 : Nat.Prime n120_2 := Hex.ECPP.compact_sound n120_2 0x4625b69aadf294375748cd2996efb92ffddcb5ee93745cdc06e0dd0818edc5be37f898bbd4348534b9c5ffd32f9f6608f16ea687420aedf87483226826a46c7f62735d1617028bec9851601d547d9e61eb083ba5aefc4997a8cd4b9a2c3c52cacf1022d7f7bc1065a34 0x6e4269c976dd52b620fad35455638b32d981a274dc8ae389b64b22c3b512b9e5a3dbaea44a736424b905c4d7c95b857e03468c3ca8da4f9589b7a35fb749ba7ff8a07efb2748809cc6ea64d4537eacb562c0afc695aaabe0d028bd40dc8377cf241215625189ff06658d 0x93559e4bc1d50e0425320fe5fdcfb49209aa8c9b8513d80d8c8898d8c2c54fcc28215b8bea8be32c8a8a7ebf329aa172ba468cbb6f08cfbccd5318e6d40b801f605ba280f358071f9bbd413ca21a75e51483138b521cf1be3bd87b2d6488b5f2ea3e619b1c2afb1d8f18 n120_3 s120_3 (by decide +kernel)
    clear s120_3
    have s120_1 : Nat.Prime n120_1 := Hex.ECPP.compact_sound n120_1 0x2759c4e153468298df52b81aab1a5f686ca047119ef8ba67292a8ce907eef9494721ac0553af23b32641154f73d8c09c3b54392445a9c042b8d28faaef36e5de3710eb3746c7799ac7ad013cb4e406434db1c25164aad765344eb2447ce757de613bdd1c6ecca9b0e41ab4395b 0x2950292a8e1b5ecb1afb3ad56766bb324d3ebc4868ae38eb92693fd4558f47573ac7dcf7b662d1dca38212f6fe40ddad19a0a1cf63e3c4846050c496b1745fccaa822afa6a7f1bced60402ec082f8038f49aae620ee3105ec5d7530cd469dac2ccfdfdb94fecff01faa500b9f7 0x1fd297bc55fff90a33e1c89a41fccb3f10f91fbc25ef0dbe4ddef4eb61d83a7610950847f5b35a1392b42e8b499d950b51294d1a24b64db63d8839988f5fc2329d302fe0f46c108f34685ad55330d1db600083374e90de5f0376375d3c3f97c46e02a06cf4fbe284917022d582 n120_2 s120_2 (by decide +kernel)
    clear s120_2
    have s120_0 : Nat.Prime n120_0 := Hex.ECPP.compact_sound n120_0 0x0 0x7df1275133ed30aca8395b3e0731c604269be800078884bbb06a4a50c26a960d77ceb87f90f9c3a27223359ac6482fd7ac91a83270473df078132f1f82a75681306b3f97b5ff30da4c623b3a6286f75342bfd01728ff36d3ff6def61e3d26ed3f19d96cb6293ef577ab02d00cabc 0x7d0f1391cb564e539283c3a066f4f02a2c1a4d9876a5b2b63002fdab34b908e1fd261364c40836a0af7d722968f208a3aadea712a71d44c85a4c419503c4ed5ae33e852bb51bc1c5043efdbba226592e3b3366019662a01bb65ecf1b459d3f65ca44acec83bc9213ae6ff0b1ad25 n120_1 s120_1 (by decide +kernel)
    clear s120_1
    exact PfA38771.pock_of 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024596560507 37836179206 2 915 [(n120_0,1)] ⟨s120_0,trivial⟩ (by decide +kernel)
  exact ⟨c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, trivial⟩

theorem top106 : Nat.Prime 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549006468577 := allCases.1
theorem top107 : Nat.Prime 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724254897991513 := allCases.2.1
theorem top108 : Nat.Prime 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150273732653 := allCases.2.2.1
theorem top109 : Nat.Prime 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004912425931 := allCases.2.2.2.1
theorem top110 : Nat.Prime 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942330253169 := allCases.2.2.2.2.1
theorem top111 : Nat.Prime 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986924436523 := allCases.2.2.2.2.2.1
theorem top112 : Nat.Prime 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976067693473 := allCases.2.2.2.2.2.2.1
theorem top113 : Nat.Prime 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228038348031 := allCases.2.2.2.2.2.2.2.1
theorem top114 : Nat.Prime 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146750764149 := allCases.2.2.2.2.2.2.2.2.1
theorem top115 : Nat.Prime 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587238055633 := allCases.2.2.2.2.2.2.2.2.2.1
theorem top116 : Nat.Prime 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411427560481 := allCases.2.2.2.2.2.2.2.2.2.2.1
theorem top117 : Nat.Prime 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543111741997 := allCases.2.2.2.2.2.2.2.2.2.2.2.1
theorem top118 : Nat.Prime 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391264651367 := allCases.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem top119 : Nat.Prime 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481084929363 := allCases.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem top120 : Nat.Prime 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024596560507 := allCases.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end A38771H3Cert
/- The trial-division and prime-count table lemmas below are adapted from
@LostBee’s proof of the sibling H1 (open-math-agents PR 44922, Apache-2.0).
The rows, composite offsets and certificate inputs below are specific to H3. -/

namespace A38771H3Rows

open Finset

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]

def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120]

-- Small primes by trial division (used only below 661)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 661 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 662 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 661) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 121).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 661)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 121) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 120) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 121) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 121 by rfl]; exact hn), one_mul, Qf]


def offset : List ℕ := [20283187, 7167583, 15142163, 16722421, 12443659, 14063953, 9308063, 14550061, 19820719, 12751303, 7484951, 3176207, 22585237, 15746473, 5035997]

def factor : List ℕ := [1231, 1409, 1303, 1061, 709, 1129, 947, 659, 739, 857, 1021, 1249, 1319, 1367, 1423]

def candidate : List ℕ := [151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549006468577, 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724254897991513, 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150273732653, 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004912425931, 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942330253169, 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986924436523, 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976067693473, 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228038348031, 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146750764149, 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587238055633, 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411427560481, 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543111741997, 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391264651367, 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481084929363, 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024596560507]


/-- Each row gives a composite offset below the cube of the next prime. -/
def rowsOK : Bool := (List.range 15).all fun j =>
  let n := 106 + j
  let c := offset.getD j 0
  let d := factor.getD j 0
  Nat.blt 1 c && Nat.ble 2 d && Nat.blt d c && Nat.beq (c % d) 0 &&
    Nat.beq (Ql P n 1 + c) (candidate.getD j 0) && Nat.blt c (P.getD n 0 ^ 3)

set_option maxHeartbeats 0 in
theorem rows_ok : rowsOK = true := by decide +kernel

theorem from_certificates (cert : ∀ j : Fin 15, (candidate.getD j.val 0).Prime)
    (n : ℕ) (lo : 106 ≤ n) (hi : n ≤ 120) :
    ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧
      ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + c).Prime ∧
      c < (Nat.nth Nat.Prime n)^3 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = 106 + j := ⟨n-106, by omega⟩
  have hj : j < 15 := by omega
  have rows := rows_ok
  simp only [rowsOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
    Nat.ble_eq, Nat.beq_eq] at rows
  obtain ⟨⟨⟨⟨⟨hc, hd⟩, hlt⟩, hmod⟩, hsum⟩, hbound⟩ := rows j hj
  refine ⟨offset.getD j 0, hc, Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_of_mod_eq_zero hmod) hd hlt, ?_, ?_⟩
  · rw [prod_nth _ hi, Qf_eq _ (by omega), hsum]
    exact cert ⟨j, hj⟩
  · rwa [nth_P _ (by omega)]

end A38771H3Rows
theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H3 := by
  intro n lo hi
  refine A38771H3Rows.from_certificates ?_ n lo hi
  rintro ⟨j,hj⟩
  match j with
  | 0 => exact A38771H3Cert.top106
  | 1 => exact A38771H3Cert.top107
  | 2 => exact A38771H3Cert.top108
  | 3 => exact A38771H3Cert.top109
  | 4 => exact A38771H3Cert.top110
  | 5 => exact A38771H3Cert.top111
  | 6 => exact A38771H3Cert.top112
  | 7 => exact A38771H3Cert.top113
  | 8 => exact A38771H3Cert.top114
  | 9 => exact A38771H3Cert.top115
  | 10 => exact A38771H3Cert.top116
  | 11 => exact A38771H3Cert.top117
  | 12 => exact A38771H3Cert.top118
  | 13 => exact A38771H3Cert.top119
  | 14 => exact A38771H3Cert.top120
  | k + 15 => omega
