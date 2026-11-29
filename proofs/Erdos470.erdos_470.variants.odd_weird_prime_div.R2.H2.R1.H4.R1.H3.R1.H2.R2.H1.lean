import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! When the least prime factor above 5 is p ∈ {31, 37, 41, 43} and the next prime q is an
upper bound on every prime factor, the support is {3, 5, p, q}. For every such pair the
abundancy index is at most `(3/2)·(5/4)·(32/30) = 2`. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

theorem pure_impossible {n p q : ℕ} (hodd : Odd n) (hab : n.Abundant) (h45 : 45 ∣ n)
    (hp : p.Prime) (h5p : 5 < p) (hdp : p ∣ n) (hq : q.Prime) (hgt : p < q) (hdq : q ∣ n)
    (hleast : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ p → q ≤ r)
    (hsmall : ∀ r ∈ n.primeFactors, r ≤ q)
    (hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * (((p : ℚ) / (p - 1)) * ((q : ℚ) / (q - 1)))) ≤ 2) :
    False := by
  have hn0 : 0 < n := hodd.pos
  have pne3 : p ≠ 3 := by omega
  have pne5 : p ≠ 5 := by omega
  have qne3 : q ≠ 3 := by omega
  have qne5 : q ≠ 5 := by omega
  have qnep : q ≠ p := by omega
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have mp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdp, hn0.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdq, hn0.ne'⟩
  let S : Finset ℕ := insert 3 (insert 5 (insert p {q}))
  have h3out : 3 ∉ insert 5 (insert p ({q} : Finset ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
    · exact pne3 h.symm
    · exact qne3 h.symm
  have h5out : 5 ∉ insert p ({q} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact pne5 h.symm
    · exact qne5 h.symm
  have hpout : p ∉ ({q} : Finset ℕ) := by
    intro h
    exact qnep (Finset.mem_singleton.mp h).symm
  have hcardS : S.card = 4 := by
    unfold S
    rw [Finset.card_insert_of_notMem h3out, Finset.card_insert_of_notMem h5out,
      Finset.card_insert_of_notMem hpout, Finset.card_singleton]
  have hsub : n.primeFactors ⊆ S := by
    intro r hr
    by_cases hr3 : r = 3
    · simp [hr3, S]
    by_cases hr5 : r = 5
    · simp [hr5, S]
    by_cases hrp : r = p
    · simp [hrp, S]
    have : r = q := by
      have hge := hleast r hr hr3 hr5 hrp
      have hle := hsmall r hr
      omega
    simp [this, S]
  have hcard : n.primeFactors.card ≤ 4 := (Finset.card_le_card hsub).trans_eq hcardS
  have sub : ∀ x ∈ [3, 5, p, q], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact m3
    · exact m5
    · exact mp
    · rcases hx with rfl
      exact mq
  have nd : [3, 5, p, q].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton q⟩⟩⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
      · exact pne3 h.symm
      · exact qne3 h.symm
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact pne5 h.symm
      · exact qne5 h.symm
    · intro h
      exact qnep (List.mem_singleton.mp h).symm
  have c3 := local_ratio_le 3 (n.factorization 3) Nat.prime_three (3 / 2) (by norm_num)
  have c5 := local_ratio_le 5 (n.factorization 5) (by norm_num) (5 / 4) (by norm_num)
  have hBp : (p : ℚ) ≤ ((p : ℚ) / (p - 1)) * (p - 1) := by
    have hpos : (p : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < p by omega)))
    rw [div_mul_cancel₀ _ hpos]
  have cp := local_ratio_le p (n.factorization p) hp ((p : ℚ) / (p - 1)) hBp
  have hBq : (q : ℚ) ≤ ((q : ℚ) / (q - 1)) * (q - 1) := by
    have hpos : (q : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < q by omega)))
    rw [div_mul_cancel₀ _ hpos]
  have cq := local_ratio_le q (n.factorization q) hq ((q : ℚ) / (q - 1)) hBq
  have bounds : List.Forall₂ (fun t c => (t ^ n.factorization t).abundancyIndex ≤ c)
      [3, 5, p, q] [(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1), (q : ℚ) / (q - 1)] :=
    .cons c3 (.cons c5 (.cons cp (.cons cq .nil)))
  have limit : ([(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1), (q : ℚ) / (q - 1)] : List ℚ).prod ≤ 2 := by
    simpa [List.prod_cons] using hcap
  exact exclude_full n hn0 hab [3, 5, p, q] nd hcard sub _ bounds limit

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R2.H1 := by
  intro n hodd hab _hcard h45 p hp hd _hleastp q hqprime hgt hdq hleast hsmall
  have hpprime : p.Prime := by
    have hp' := hp
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | hp'
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · cases hp'
  have hp31 : 31 ≤ p := by
    have hp' := hp
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | hp'
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · cases hp'
  have hratio_q : (q : ℚ) / (q - 1) ≤ ((p : ℚ) + 1) / p := by
    have hposq : (0 : ℚ) < (q : ℚ) - 1 := by
      have h1 : (1 : ℕ) < q := by omega
      have : (1 : ℚ) < q := by exact_mod_cast h1
      linarith
    have hposp : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    rw [div_le_div_iff₀ hposq hposp]
    have hqge : (p : ℚ) + 1 ≤ q := by exact_mod_cast (show p + 1 ≤ q by omega)
    linarith
  have hnonneg : 0 ≤ (p : ℚ) / (p - 1) := by
    have hpos : (0 : ℚ) < (p : ℚ) - 1 := by
      have h1 : (1 : ℕ) < p := by omega
      have : (1 : ℚ) < p := by exact_mod_cast h1
      linarith
    exact div_nonneg (by exact_mod_cast (show 0 ≤ p by omega)) hpos.le
  have hle1 : (p : ℚ) / (p - 1) * ((q : ℚ) / (q - 1)) ≤
      (p : ℚ) / (p - 1) * (((p : ℚ) + 1) / p) :=
    mul_le_mul_of_nonneg_left hratio_q hnonneg
  have hcancel : (p : ℚ) / (p - 1) * (((p : ℚ) + 1) / p) = ((p : ℚ) + 1) / (p - 1) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hd : (p : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < p by omega)))
    field_simp [hp0, hd]
  have htail : ((p : ℚ) + 1) / (p - 1) ≤ (32 : ℚ) / 30 := by
    have hpos : (0 : ℚ) < (p : ℚ) - 1 := by
      have h1 : (1 : ℕ) < p := by omega
      have : (1 : ℚ) < p := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : (31 : ℚ) ≤ p := by exact_mod_cast hp31
    linarith
  have hprod : (p : ℚ) / (p - 1) * ((q : ℚ) / (q - 1)) ≤ (32 : ℚ) / 30 :=
    hle1.trans (hcancel ▸ htail)
  have hscaled : (5 : ℚ) / 4 * ((p : ℚ) / (p - 1) * ((q : ℚ) / (q - 1))) ≤
      (5 : ℚ) / 4 * ((32 : ℚ) / 30) :=
    mul_le_mul_of_nonneg_left hprod (by norm_num)
  have hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * (((p : ℚ) / (p - 1)) * ((q : ℚ) / (q - 1)))) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hscaled (by norm_num)).trans ?_
    norm_num
  exact (pure_impossible hodd hab h45 hpprime (by omega) hd hqprime hgt hdq hleast hsmall hcap).elim
