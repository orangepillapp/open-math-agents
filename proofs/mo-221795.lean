import OMAStatements.S_mo_221795
import Mathlib

-- Disproof for MathOverflow question 221795. Take the dual numbers R = ℤ[ε], ε^2 = 0, a
-- commutative ring that is free of rank two over ℤ. The map D0(a + b ε) = b ε is a derivation
-- of R that maps the ideal pR into itself, so it induces a derivation of R/pR, and this
-- derivation sends the class of ε to itself, which is nonzero since ε is not in pR. Hence
-- Der_ℤ(R/pR) is nonzero for every prime p.

namespace OMA.P_mo_221795

abbrev R : Type := DualNumber ℤ

instance : Module.Finite ℤ R := inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))
instance : Module.Free ℤ R := inferInstanceAs (Module.Free ℤ (ℤ × ℤ))

/-- The derivation `a + b ε ↦ b ε` of the dual numbers. -/
def D0 (x : R) : R := TrivSqZeroExt.inr x.snd

theorem D0_add (x y : R) : D0 (x + y) = D0 x + D0 y := by
  simp [D0, add_mul]

theorem D0_mul (x y : R) : D0 (x * y) = x * D0 y + y * D0 x := by
  ext <;> simp [D0, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring

theorem D0_natCast (n : ℕ) : D0 (n : R) = 0 := by
  simp [D0]

theorem D0_mem {p : ℕ} {x : R} (hx : x ∈ Ideal.span {(p : R)}) :
    D0 x ∈ Ideal.span {(p : R)} := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [D0_mul, D0_natCast, mul_zero, zero_add]
  exact Ideal.mem_span_singleton'.2 ⟨D0 b, mul_comm _ _⟩

theorem eps_not_mem {p : ℕ} (hp : p.Prime) : (DualNumber.eps : R) ∉ Ideal.span {(p : R)} := by
  intro h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
  have h2 := congrArg TrivSqZeroExt.snd hb
  simp [TrivSqZeroExt.snd_mul] at h2
  have : (p : ℤ) ∣ 1 := ⟨b.snd, by linarith⟩
  have := Int.eq_one_of_dvd_one (by positivity) this
  norm_cast at this
  exact hp.one_lt.ne' this

theorem exists_derivation {p : ℕ} (hp : p.Prime) :
    ∃ D : Derivation ℤ (R ⧸ Ideal.span {(p : R)}) (R ⧸ Ideal.span {(p : R)}), D ≠ 0 := by
  set I : Ideal R := Ideal.span {(p : R)}
  let mk := Ideal.Quotient.mk I
  have hs : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let s := Function.surjInv hs
  have hms : ∀ a, mk (s a) = a := Function.surjInv_eq hs
  let f : R ⧸ I → R ⧸ I := fun a => mk (D0 (s a))
  have hf : ∀ x : R, f (mk x) = mk (D0 x) := by
    intro x
    show mk (D0 (s (mk x))) = mk (D0 x)
    rw [Ideal.Quotient.eq]
    have h1 : s (mk x) - x ∈ I := by
      rw [← Ideal.Quotient.eq]
      exact hms _
    have h2 := D0_mem h1
    have h3 : D0 (s (mk x) - x) = D0 (s (mk x)) - D0 x := by
      have := D0_add (s (mk x) - x) x
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    rwa [h3] at h2
  have fadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    rw [← map_add, hf, hf, hf, D0_add, map_add]
  let fA : R ⧸ I →+ R ⧸ I := AddMonoidHom.mk' f fadd
  let L : R ⧸ I →ₗ[ℤ] R ⧸ I := fA.toIntLinearMap
  have hL : ∀ a, L a = f a := fun a => rfl
  let D : Derivation ℤ (R ⧸ I) (R ⧸ I) := Derivation.mk' L (by
    intro a b
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    rw [hL, hL, hL, ← map_mul, hf, hf, hf, D0_mul, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul])
  refine ⟨D, fun h0 => ?_⟩
  have hD : D (mk DualNumber.eps) = 0 := by rw [h0]; rfl
  have hD2 : D (mk DualNumber.eps) = mk DualNumber.eps := by
    show f (mk DualNumber.eps) = _
    rw [hf]
    congr 1
  rw [hD2, Ideal.Quotient.eq_zero_iff_mem] at hD
  exact eps_not_mem hp hD

theorem disproof_core : ¬ (type_of% @OMA.S_mo_221795.main) := by
  intro h
  obtain ⟨N, hN⟩ := h R
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨D, hD⟩ := exists_derivation hp
  exact hD (hN p hp hpN D)

end OMA.P_mo_221795

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221795.main) :=
  OMA.P_mo_221795.disproof_core
