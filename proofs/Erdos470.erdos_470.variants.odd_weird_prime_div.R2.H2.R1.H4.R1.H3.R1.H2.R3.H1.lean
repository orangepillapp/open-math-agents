import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! When 29 is the least prime factor above 5 and the next prime q is at least 37, the pure
support {3, 5, 29, q} has abundancy index at most `(3/2)·(5/4)·(29/28)·(37/36) < 2`. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

theorem pure_impossible {n q : ℕ} (hodd : Odd n) (hab : n.Abundant) (h45 : 45 ∣ n)
    (h29 : 29 ∣ n) (hq : q.Prime) (hbig : 29 < q) (hd : q ∣ n)
    (hleast : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 29 → q ≤ r)
    (hsmall : ∀ r ∈ n.primeFactors, r ≤ q)
    (hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ((29 : ℚ) / 28 * ((q : ℚ) / (q - 1)))) ≤ 2) :
    False := by
  have hn0 : 0 < n := hodd.pos
  have qne3 : q ≠ 3 := by omega
  have qne5 : q ≠ 5 := by omega
  have qne29 : q ≠ 29 := by omega
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have m29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29, hn0.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hn0.ne'⟩
  let S : Finset ℕ := insert 3 (insert 5 (insert 29 {q}))
  have h3out : 3 ∉ insert 5 (insert 29 ({q} : Finset ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
    · exact absurd h (by norm_num : (3 : ℕ) ≠ 29)
    · exact qne3 h.symm
  have h5out : 5 ∉ insert 29 ({q} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact absurd h (by norm_num : (5 : ℕ) ≠ 29)
    · exact qne5 h.symm
  have h29out : 29 ∉ ({q} : Finset ℕ) := by
    intro h
    exact qne29 (Finset.mem_singleton.mp h).symm
  have hcardS : S.card = 4 := by
    unfold S
    rw [Finset.card_insert_of_notMem h3out, Finset.card_insert_of_notMem h5out,
      Finset.card_insert_of_notMem h29out, Finset.card_singleton]
  have hsub : n.primeFactors ⊆ S := by
    intro r hr
    by_cases hr3 : r = 3
    · simp [hr3, S]
    by_cases hr5 : r = 5
    · simp [hr5, S]
    by_cases hr29 : r = 29
    · simp [hr29, S]
    have : r = q := by
      have hge := hleast r hr hr3 hr5 hr29
      have hle := hsmall r hr
      omega
    simp [this, S]
  have hcard : n.primeFactors.card ≤ 4 := (Finset.card_le_card hsub).trans_eq hcardS
  have sub : ∀ x ∈ [3, 5, 29, q], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact m3
    · exact m5
    · exact m29
    · rcases hx with rfl
      exact mq
  have nd : [3, 5, 29, q].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton q⟩⟩⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
      · exact absurd h (by norm_num : (3 : ℕ) ≠ 29)
      · exact qne3 h.symm
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact absurd h (by norm_num : (5 : ℕ) ≠ 29)
      · exact qne5 h.symm
    · intro h
      exact qne29 (List.mem_singleton.mp h).symm
  have c3 := local_ratio_le 3 (n.factorization 3) Nat.prime_three (3 / 2) (by norm_num)
  have c5 := local_ratio_le 5 (n.factorization 5) (by norm_num) (5 / 4) (by norm_num)
  have c29 := local_ratio_le 29 (n.factorization 29) (by norm_num) (29 / 28) (by norm_num)
  have hB : (q : ℚ) ≤ ((q : ℚ) / (q - 1)) * (q - 1) := by
    have hpos : (q : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < q by omega)))
    rw [div_mul_cancel₀ _ hpos]
  have cq := local_ratio_le q (n.factorization q) hq ((q : ℚ) / (q - 1)) hB
  have bounds : List.Forall₂ (fun t c => (t ^ n.factorization t).abundancyIndex ≤ c)
      [3, 5, 29, q] [(3 : ℚ) / 2, 5 / 4, 29 / 28, (q : ℚ) / (q - 1)] :=
    .cons c3 (.cons c5 (.cons c29 (.cons cq .nil)))
  have limit : ([(3 : ℚ) / 2, 5 / 4, 29 / 28, (q : ℚ) / (q - 1)] : List ℚ).prod ≤ 2 := by
    simpa [List.prod_cons] using hcap
  exact exclude_full n hn0 hab [3, 5, 29, q] nd hcard sub _ bounds limit

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R3.H1 := by
  intro n hodd hab _hcard h45 h29 _hleast29 q hqprime hd hlo hleast hsmall
  have hmono : (q : ℚ) / (q - 1) ≤ (37 : ℚ) / 36 := by
    have hpos : (0 : ℚ) < (q : ℚ) - 1 := by
      have h1 : (1 : ℕ) < q := by omega
      have : (1 : ℚ) < q := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hq37 : (37 : ℚ) ≤ q := by exact_mod_cast hlo
    linarith
  have hstep : (29 : ℚ) / 28 * ((q : ℚ) / (q - 1)) ≤ (29 : ℚ) / 28 * ((37 : ℚ) / 36) :=
    mul_le_mul_of_nonneg_left hmono (by norm_num)
  have hstep2 : (5 : ℚ) / 4 * ((29 : ℚ) / 28 * ((q : ℚ) / (q - 1))) ≤
      (5 : ℚ) / 4 * ((29 : ℚ) / 28 * ((37 : ℚ) / 36)) :=
    mul_le_mul_of_nonneg_left hstep (by norm_num)
  have hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ((29 : ℚ) / 28 * ((q : ℚ) / (q - 1)))) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hstep2 (by norm_num)).trans ?_
    norm_num
  exact (pure_impossible hodd hab h45 h29 hqprime (by omega) hd hleast hsmall hcap).elim
