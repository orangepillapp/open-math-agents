import FormalConjectures.ErdosProblems.«318»

open Finset

theorem OMA.solution : type_of% @Erdos318.erdos_318.variants.contain_single_even := by
  classical
  intro A hA h hP
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 h
  obtain ⟨hA1, hE⟩ : e ∈ {n | n ∈ A \ {0} ∧ Even n} := he ▸ rfl
  obtain ⟨o, ho, ho'⟩ := hA.exists_notMem_finset ({0, e} : Finset ℕ)
  simp at ho'
  let f (n : ℕ) : ℝ := if n = e then -1 else 1
  obtain ⟨S, hs1, hb, hs⟩ := hP f
    (fun h => by have := congrFun h ⟨e, hA1⟩; norm_num [f] at this)
    (fun h => by have := congrFun h ⟨o, ho, ho'.1⟩; norm_num [f, ho'.2] at this)
    (by rintro _ ⟨n, rfl⟩; by_cases hn : n = e <;> simp [f, hn])
  have z (n) (hn : n ∈ S) : (n : ℝ) ≠ 0 := by exact_mod_cast (hb hn).2
  by_cases h2 : e ∈ S
  · let T := S.erase e
    have cl : ((∏ n ∈ T, n : ℕ) : ℝ) * (∑ n ∈ T, f n / n) = ↑(∑ n ∈ T, ∏ j ∈ T.erase n, j) := by
      rw [mul_sum, Nat.cast_sum]
      refine sum_congr rfl fun n hn => ?_
      simp only [f, if_neg (mem_erase.1 hn).1, mul_one_div]
      rw [div_eq_iff (z n (mem_of_mem_erase hn)), ← Nat.cast_mul, prod_erase_mul _ _ hn]
    rw [← add_sum_erase _ _ h2, show f e = -1 from if_pos rfl, neg_div] at hs
    rw [show ∑ n ∈ T, f n / n = 1 / e by linarith, mul_one_div, div_eq_iff (z e h2)] at cl
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ((∏ n ∈ T, n : ℕ) : ℝ) = M * e := ⟨_, cl⟩
    norm_cast at hM
    obtain ⟨n, hn, h2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1
      (hM ▸ even_iff_two_dvd.1 (hE.mul_left M))
    exact (mem_erase.1 hn).1 (Set.mem_singleton_iff.1 (he ▸ ⟨hb (mem_of_mem_erase hn), even_iff_two_dvd.2 h2⟩))
  · exact (sum_pos (fun n hn => by
      simp [f, ne_of_mem_of_not_mem hn h2, Nat.pos_of_ne_zero (hb hn).2]) hs1).ne' hs
