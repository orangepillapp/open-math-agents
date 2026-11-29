import FormalConjectures.ErdosProblems.«1100»

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.eq_omega := by
  intro k
  have hex : ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n.primeFactors.card = k ∧
      ∀ d d' : ℕ, d ∣ n → d' ∣ n → d < d' → Nat.Coprime d d' → ¬ d'.Prime → ∃ e, e ∣ n ∧ d < e ∧ e < d' := by
    induction k with
    | zero => exact ⟨1, one_pos, squarefree_one, by simp, fun d d' hd hd' h _ _ => by
        have := Nat.dvd_one.mp hd; have := Nat.dvd_one.mp hd'; omega⟩
    | succ k ih =>
      obtain ⟨n, hn, hsq, hc, hQ⟩ := ih
      obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
      have hndvd : ¬ p ∣ n := fun h => by have := Nat.le_of_dvd hn h; omega
      have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm
      refine ⟨n * p, Nat.mul_pos hn hp.pos, Nat.squarefree_mul_iff.mpr ⟨hcop, hsq, hp.prime.squarefree⟩, ?_, ?_⟩
      · rw [Nat.primeFactors_mul hn.ne' hp.ne_zero, hp.primeFactors,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr fun h => hndvd (Nat.dvd_of_mem_primeFactors h)),
          hc, Finset.card_singleton]
      · intro d d' hd hd' hlt hdd' hnp
        by_cases hpd' : p ∣ d'
        · have hpd : ¬ p ∣ d := fun h => hp.one_lt.ne' (Nat.dvd_one.mp (hdd'.gcd_eq_one ▸ Nat.dvd_gcd h hpd'))
          have := Nat.le_of_dvd hn (((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm.dvd_of_dvd_mul_right hd)
          have := Nat.le_of_dvd (by omega) hpd'
          have : p ≠ d' := fun h => hnp (h ▸ hp)
          exact ⟨p, dvd_mul_left p n, by omega, by omega⟩
        · have hd'n : d' ∣ n := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd').symm.dvd_of_dvd_mul_right hd'
          have hd'le := Nat.le_of_dvd hn hd'n
          have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; rw [zero_dvd_iff] at hd; have := Nat.mul_pos hn hp.pos; omega
          have hdn : d ∣ n := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => by have := Nat.le_of_dvd hdpos h; omega).symm.dvd_of_dvd_mul_right hd
          obtain ⟨e, he, h1, h2⟩ := hQ d d' hdn hd'n hlt hdd' hnp
          exact ⟨e, he.mul_right p, h1, h2⟩
  obtain ⟨n, hn, hsq, hc, hQ⟩ := hex
  have hω : ArithmeticFunction.cardDistinctFactors n = k := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; exact hc
  have h1 := hω ▸ Erdos1100.erdos_1100.variants.omega_le n hn
  have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by congr 1; ext; simp [hn.ne']
  have h2 : Erdos1100.tauPerp n ≤ n.primeFactors.card := Finset.card_le_card_of_injOn
    (fun i => Nat.nth (· ∣ n) ((i : ℕ) + 1)) (fun i hi => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi1 : (i : ℕ) + 1 < hf.toFinset.card := by rw [hcard]; have := i.isLt; omega
      have hb : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := Nat.nth_mem_of_lt_card hf hi1
      have ha : Nat.nth (· ∣ n) (i : ℕ) ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
      have hlt := Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self _) hi1
      have hp : (Nat.nth (· ∣ n) ((i : ℕ) + 1)).Prime := by
        by_contra hnp; obtain ⟨e, he, h1, h2⟩ := hQ _ _ ha hb hlt hi hnp
        have := Nat.le_nth_of_lt_nth_succ (p := (· ∣ n)) h2 he; omega
      exact Nat.mem_primeFactors.mpr ⟨hp, hb, hn.ne'⟩)
    (fun i _ j _ hij => Fin.ext <| by
      have hi0 := i.isLt; have hj0 := j.isLt
      have := Nat.nth_injOn hf (show (i : ℕ) + 1 ∈ Set.Iio hf.toFinset.card by rw [Set.mem_Iio, hcard]; omega)
        (show (j : ℕ) + 1 ∈ Set.Iio hf.toFinset.card by rw [Set.mem_Iio, hcard]; omega) hij; omega)
  exact ⟨n, hsq, hω, by omega⟩
