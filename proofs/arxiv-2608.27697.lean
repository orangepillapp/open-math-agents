import OMAStatements.S_arxiv_2608_27697

/-!
Proof of the two statements of arXiv 2608.27697 (Bagchi, Zhou-Zheng).

* Proposition 4 of the source: for every `m ≥ 1` the triangular numbers `T_m`, `T_(m+4)` and
  `T_(4m^2+20m+8)` form a `D(1)` triple, with the squares
  `T_m T_(m+4) + 1 = (T_m + 2m + 1)^2`,
  `T_m T_(4m^2+20m+8) + 1 = (2m^3 + 11m^2 + 9m + 1)^2` and
  `T_(m+4) T_(4m^2+20m+8) + 1 = (2m^3 + 19m^2 + 49m + 19)^2`.
  Distinct `m` give distinct first entries, so there are infinitely many such triples.
* Modulo `9`, `T_k = 5 k (k + 1)`, and checking all residues shows that
  `r^2 = 25 a (a + 1) b (b + 1) + n` has no solution when `n` is `2` or `5` mod `9`.
-/

namespace OMA.TriangularDiophantine

open OMA.S_arxiv_2608_27697

theorem two_mul_tri (k : ℕ) : 2 * tri k = (k : ℤ) * ((k : ℤ) + 1) := by
  have h : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' h
  unfold tri
  exact_mod_cast h2

theorem tri_strictMono : StrictMono tri := by
  intro i j hij
  have hi := two_mul_tri i
  have hj := two_mul_tri j
  have : (i : ℤ) < j := by exact_mod_cast hij
  nlinarith

theorem tri_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tri k := by
  have h := two_mul_tri k
  have : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem triple (m : ℕ) (hm : 1 ≤ m) :
    IsTriangularD1Triple m (m + 4) (4 * m ^ 2 + 20 * m + 8) := by
  have ha := two_mul_tri m
  have hb := two_mul_tri (m + 4)
  have hc := two_mul_tri (4 * m ^ 2 + 20 * m + 8)
  push_cast at hb hc
  have hlt1 : m < m + 4 := by omega
  have hlt2 : m + 4 < 4 * m ^ 2 + 20 * m + 8 := by nlinarith
  have s1 := tri_strictMono hlt1
  have s2 := tri_strictMono hlt2
  refine ⟨tri_pos hm, tri_pos (by omega), tri_pos (by omega), s1.ne, (s1.trans s2).ne, s2.ne,
    ⟨tri m + 2 * m + 1, ?_⟩, ⟨2 * m ^ 3 + 11 * m ^ 2 + 9 * m + 1, ?_⟩,
    ⟨2 * m ^ 3 + 19 * m ^ 2 + 49 * m + 19, ?_⟩⟩
  · have hb' : tri (m + 4) = tri m + 4 * m + 10 := by linarith
    rw [hb']
    linear_combination (4 : ℤ) * ha
  · have h4 : 4 * (tri m * tri (4 * m ^ 2 + 20 * m + 8) + 1) =
        4 * ((2 * (m : ℤ) ^ 3 + 11 * m ^ 2 + 9 * m + 1) *
          (2 * m ^ 3 + 11 * m ^ 2 + 9 * m + 1)) := by
      linear_combination (2 * tri (4 * m ^ 2 + 20 * m + 8)) * ha +
        ((m : ℤ) * (m + 1)) * hc
    linarith
  · have h4 : 4 * (tri (m + 4) * tri (4 * m ^ 2 + 20 * m + 8) + 1) =
        4 * ((2 * (m : ℤ) ^ 3 + 19 * m ^ 2 + 49 * m + 19) *
          (2 * m ^ 3 + 19 * m ^ 2 + 49 * m + 19)) := by
      linear_combination (2 * tri (4 * m ^ 2 + 20 * m + 8)) * hb +
        (((m : ℤ) + 4) * (m + 4 + 1)) * hc
    linarith

theorem infinite_triples :
    {t : ℤ × ℤ × ℤ | ∃ a b c : ℕ, IsTriangularD1Triple a b c ∧
      t = (tri a, tri b, tri c)}.Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun m =>
    (tri (m + 1), tri (m + 1 + 4), tri (4 * (m + 1) ^ 2 + 20 * (m + 1) + 8))
  have hf : Function.Injective f := by
    intro i j h
    have h1 : tri (i + 1) = tri (j + 1) := congrArg Prod.fst h
    have := tri_strictMono.injective h1
    omega
  refine Set.infinite_of_injective_forall_mem hf ?_
  intro m
  exact ⟨m + 1, m + 1 + 4, 4 * (m + 1) ^ 2 + 20 * (m + 1) + 8, triple (m + 1) (by omega), rfl⟩

theorem mod9_fact : ∀ a b r : ZMod 9, ∀ c : ZMod 9, (c = 2 ∨ c = 5) →
    r * r ≠ 5 * (a * (a + 1)) * (5 * (b * (b + 1))) + c := by
  decide

theorem tri_mod9 (k : ℕ) : ((tri k : ℤ) : ZMod 9) = 5 * ((k : ZMod 9) * ((k : ZMod 9) + 1)) := by
  have h := congrArg (fun z : ℤ => (z : ZMod 9)) (two_mul_tri k)
  push_cast at h
  have h10 : (10 : ZMod 9) = 1 := by decide
  calc ((tri k : ℤ) : ZMod 9) = 10 * ((tri k : ℤ) : ZMod 9) := by rw [h10, one_mul]
    _ = 5 * (2 * ((tri k : ℤ) : ZMod 9)) := by ring
    _ = _ := by rw [h]

theorem no_pair (n : ℤ) (hn : n % 9 = 2 ∨ n % 9 = 5) (a b : ℕ) : ¬ IsTriangularDPair n a b := by
  rintro ⟨-, -, r, hr⟩
  have h := congrArg (fun z : ℤ => (z : ZMod 9)) hr
  push_cast at h
  rw [tri_mod9, tri_mod9] at h
  have e : ((n : ℤ) : ZMod 9) = ((n % ((9 : ℕ) : ℤ) : ℤ) : ZMod 9) := (ZMod.intCast_mod n 9).symm
  have hc : ((n : ℤ) : ZMod 9) = 2 ∨ ((n : ℤ) : ZMod 9) = 5 := by
    rw [e, Nat.cast_ofNat]
    rcases hn with h' | h' <;> rw [h']
    · left; rfl
    · right; rfl
  exact mod9_fact _ _ _ _ hc h.symm

end OMA.TriangularDiophantine

open OMA.TriangularDiophantine in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27697.main :=
  ⟨infinite_triples, no_pair⟩
