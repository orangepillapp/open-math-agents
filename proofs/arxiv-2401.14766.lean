import OMAStatements.S_arxiv_2401_14766
import Mathlib

-- Problem: line arrangements with only triple points in characteristic two (arXiv 2401.14766,
-- Theorem A of Kuhne, Szemberg, Tutaj-Gasinska).
-- Upstream: statements/arxiv-2401.14766.lean (declaration OMA.S_arxiv_2401_14766.main)
-- Credit: @marcusbuffett
-- Construction: over F = GF(2^(k+1)) take, for each nonzero x in F, the line with normal vector
-- (x, x^2, x^4). The lines through a point [p] correspond to the nonzero roots of the additive
-- polynomial p0 X + p1 X^2 + p2 X^4. Its roots form an additive subgroup of F of size at most 4,
-- and by Lagrange its size divides 2^(k+1), so it has 1, 2 or 4 elements: every point lies on
-- 0, 1 or 3 of the lines. Distinctness: x = c y and x^2 = c y^2 force x = y.

namespace OMA.P240114766

open Matrix Polynomial

section
variable {F : Type} [Field F] [CharP F 2]

/-- The additive map `x ↦ p₀ x + p₁ x² + p₂ x⁴`. -/
def quart (p : Fin 3 → F) : F →+ F where
  toFun x := x * p 0 + x ^ 2 * p 1 + x ^ 4 * p 2
  map_zero' := by simp
  map_add' x y := by
    have h2 : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => add_pow_char a b 2
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      have e : ∀ a : F, a ^ 4 = (a ^ 2) ^ 2 := fun a => by ring
      rw [e, e x, e y, h2, h2]
    rw [h2, h4]; ring

/-- The normal vector `(x, x², x⁴)`. -/
def vec (x : F) : Fin 3 → F := ![x, x ^ 2, x ^ 4]

lemma vec_dot (x : F) (p : Fin 3 → F) : vec x ⬝ᵥ p = quart p x := by
  simp [vec, quart, dotProduct, Fin.sum_univ_three]

lemma quart_poly (p : Fin 3 → F) (x : F) :
    (X * C (p 0) + X ^ 2 * C (p 1) + X ^ 4 * C (p 2)).eval x = quart p x := by
  simp [quart]; ring

lemma poly_ne (p : Fin 3 → F) (hp : p ≠ 0) :
    (X * C (p 0) + X ^ 2 * C (p 1) + X ^ 4 * C (p 2) : F[X]) ≠ 0 := by
  intro h
  apply hp
  have h1 := congrArg (fun q : F[X] => q.coeff 1) h
  have h2 := congrArg (fun q : F[X] => q.coeff 2) h
  have h4 := congrArg (fun q : F[X] => q.coeff 4) h
  simp [coeff_X_pow] at h1 h2 h4
  ext i; fin_cases i <;> simp [h1, h2, h4]

lemma card_ker_le (p : Fin 3 → F) (hp : p ≠ 0) :
    Nat.card (quart p).ker ≤ 4 := by
  classical
  set P : F[X] := X * C (p 0) + X ^ 2 * C (p 1) + X ^ 4 * C (p 2) with hP
  have hP0 : P ≠ 0 := poly_ne p hp
  have hdeg : P.natDegree ≤ 4 := by
    rw [hP]; compute_degree!
  have hsub : ((quart p).ker : Set F) ⊆ (P.roots.toFinset : Set F) := by
    intro x hx
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hP0, IsRoot, hP, quart_poly, hx]
  calc Nat.card (quart p).ker = ((quart p).ker : Set F).ncard := (Nat.card_coe_set_eq _)
    _ ≤ (P.roots.toFinset : Set F).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 4 := hdeg

end

theorem solve (k : ℕ) (hk : 2 ≤ k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2)
      (L : Fin (2 ^ (k + 1) - 1) → Fin 3 → F),
      (∀ i, L i ≠ 0) ∧
      (∀ i j (c : F), L i = c • L j → i = j) ∧
      ∀ p : Fin 3 → F, p ≠ 0 →
        Nat.card {i // L i ⬝ᵥ p = 0} ≤ 1 ∨ Nat.card {i // L i ⬝ᵥ p = 0} = 3 := by
  classical
  let F := GaloisField 2 (k + 1)
  have hF : Nat.card F = 2 ^ (k + 1) := GaloisField.card 2 (k + 1) (by omega)
  have hU : Nat.card {x : F // x ≠ 0} = 2 ^ (k + 1) - 1 := by
    rw [← hF]
    have := Set.ncard_sdiff_singleton_of_mem (s := (Set.univ : Set F)) (a := 0) (Set.mem_univ _)
    rw [Set.ncard_univ] at this
    rw [← this, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun x => ⟨x.1, ⟨trivial, x.2⟩⟩, fun x => ⟨x.1, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : Fin (2 ^ (k + 1) - 1) ≃ {x : F // x ≠ 0} := (Finite.equivFinOfCardEq hU).symm
  refine ⟨F, inferInstance, inferInstance, inferInstance, fun i => vec (e i).1, ?_, ?_, ?_⟩
  · intro i h
    have := congrFun h 0
    simp [vec] at this
    exact (e i).2 this
  · intro i j c h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [vec] at h0 h1
    apply e.injective
    apply Subtype.ext
    have hx := (e i).2
    have : (e i : F) * ((e i : F) - (e j : F)) = 0 := by
      rw [mul_sub, ← pow_two, h1, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hx
    · exact sub_eq_zero.mp h'
  · intro p hp
    show Nat.card {i // vec (e i).1 ⬝ᵥ p = 0} ≤ 1 ∨ Nat.card {i // vec (e i).1 ⬝ᵥ p = 0} = 3
    have hdvd : Nat.card (quart p).ker ∣ 2 ^ (k + 1) := hF ▸ AddSubgroup.card_addSubgroup_dvd_card _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hle := card_ker_le p hp
    have hcount : Nat.card {i // vec (e i).1 ⬝ᵥ p = 0} + 1 = Nat.card (quart p).ker := by
      have h1 : Nat.card {i // vec (e i).1 ⬝ᵥ p = 0} =
          Nat.card {x : F // x ∈ (quart p).ker ∧ x ≠ 0} := by
        refine Nat.card_congr ?_
        refine (e.subtypeEquiv (p := fun i => vec (e i).1 ⬝ᵥ p = 0)
          (q := fun x : {x : F // x ≠ 0} => quart p x.1 = 0) (fun i => by rw [vec_dot])).trans ?_
        exact ⟨fun x => ⟨x.1.1, by simpa using x.2, x.1.2⟩,
          fun x => ⟨⟨x.1, x.2.2⟩, by simpa using x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      have h2 := Set.ncard_sdiff_singleton_add_one (s := ((quart p).ker : Set F)) (a := 0)
        (by simp) (Set.toFinite _)
      have h3 : Nat.card ↥(quart p).ker = ((quart p).ker : Set F).ncard :=
        Nat.card_coe_set_eq _
      rw [h3, ← h2, ← Nat.card_coe_set_eq]
      rfl
    have : j ≤ 2 := by
      by_contra hj2
      have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hj] at hcount
    interval_cases j <;>
      simp only [pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 from rfl] at hcount <;> omega

end OMA.P240114766

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14766.main := by
  intro k hk
  exact OMA.P240114766.solve k hk
