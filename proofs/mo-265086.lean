import OMAStatements.S_mo_265086
import Mathlib

namespace TailRing

abbrev K := ZMod 2
abbrev Ambient := K × (ℕ → K × K)

/-- Two sequences eventually equal to the same constant. -/
def ring : Subring Ambient where
  carrier := {a | ∃ N : ℕ, ∀ n ≥ N, a.2 n = (a.1, a.1)}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  neg_mem' := by
    rintro a ⟨N, ha⟩
    refine ⟨N, fun n hn => ?_⟩
    change -a.2 n = (-a.1, -a.1)
    rw [ha n hn]; rfl
  add_mem' := by
    rintro a b ⟨N, ha⟩ ⟨M, hb⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change a.2 n + b.2 n = (a.1+b.1, a.1+b.1)
    rw [ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]; rfl
  mul_mem' := by
    rintro a b ⟨N, ha⟩ ⟨M, hb⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change a.2 n * b.2 n = (a.1*b.1, a.1*b.1)
    rw [ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]; rfl

abbrev R := ↥ring

def residue : R →+* K := (RingHom.fst K _).comp ring.subtype

lemma idem (a : R) : IsIdempotentElem a := by
  have sq : ∀ c : K, c*c = c := by decide
  exact Subtype.ext (Prod.ext (sq _) (funext fun n => Prod.ext (sq _) (sq _)))

def axis : Ideal R where
  carrier := {a | ∀ n, (a.val.2 n).2 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb n
    change (a.val.2 n).2 + (b.val.2 n).2 = 0
    rw [ha n, hb n, add_zero]
  smul_mem' := by
    intro a b hb n
    change (a.val.2 n).2 * (b.val.2 n).2 = 0
    rw [hb n, mul_zero]

def spike (n : ℕ) (v : K × K) : R :=
  ⟨(0, fun k => if k = n then v else 0), ⟨n+1, by
    intro k hk
    simp [show k ≠ n by omega]; rfl⟩⟩

lemma leftSpike (n : ℕ) : spike n (1,0) ∈ axis := by
  intro k
  change (if k = n then (1,0) else (0 : K × K)).2 = 0
  split <;> rfl

lemma rightSpike (n : ℕ) : spike n (0,1) ∈ axis.annihilator := by
  apply Submodule.mem_annihilator.mpr
  intro a ha
  apply Subtype.ext
  apply Prod.ext
  · exact zero_mul _
  · funext k
    change (if k = n then (0,1) else (0 : K × K)) * a.val.2 k = 0
    split
    · exact Prod.ext (zero_mul _) (by change 1 * (a.val.2 k).2 = 0; rw [one_mul, ha k])
    · exact zero_mul _

end TailRing

open TailRing in
theorem OMA.solution : type_of% @OMA.S_mo_265086.main := by
  refine ⟨R, inferInstance, ⟨fun a h => (idem a).eq_zero_of_isNilpotent h⟩, axis, RingHom.ker residue, ?_, ?_, ?_⟩
  · apply (IsMinimalPrime.iff_minimal _).mpr
    refine ⟨RingHom.ker_isPrime residue, ?_⟩
    intro Q hQ hQP a ha
    have he : a*(1-a) = 0 := by rw [mul_sub, mul_one, (idem a).eq, sub_self]
    rcases hQ.mem_or_mem (he ▸ Q.zero_mem) with hm | hm
    · exact hm
    · have h1 := hQP hm
      rw [RingHom.mem_ker, map_sub, map_one, RingHom.mem_ker.mp ha, sub_zero] at h1
      exact (one_ne_zero h1).elim
  · intro a ha
    obtain ⟨n, hn⟩ := a.property
    have he := Submodule.mem_annihilator.mp ha (spike n (1,0)) (leftSpike n)
    have hz := congrArg (fun z : R => (z.val.2 n).1) he
    change (a.val.2 n).1 * (if n = n then ((1,0) : K × K) else 0).1 = 0 at hz
    change a.val.1 = 0
    simpa [hn n le_rfl] using hz
  · intro a ha
    obtain ⟨n, hn⟩ := a.property
    have he := Submodule.mem_annihilator.mp ha (spike n (0,1)) (rightSpike n)
    have hz := congrArg (fun z : R => (z.val.2 n).2) he
    change (a.val.2 n).2 * (if n = n then ((0,1) : K × K) else 0).2 = 0 at hz
    change a.val.1 = 0
    simpa [hn n le_rfl] using hz
