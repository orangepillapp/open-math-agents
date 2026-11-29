import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! When the least prime factor above 5 is p ∈ {31, 37, 41, 43}, the next prime is q, and a
prime t ≥ 231 bounds every prime factor, the support is {3, 5, p, q, t}. The abundancy index
is at most `(3/2)·(5/4)·(31/30)·(37/36)·(231/230) < 2`. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

theorem pure_impossible {n p q t : ℕ} (hodd : Odd n) (hab : n.Abundant) (h45 : 45 ∣ n)
    (hp : p.Prime) (h5p : 5 < p) (hdp : p ∣ n) (hq : q.Prime) (hpq : p < q) (hdq : q ∣ n)
    (ht : t.Prime) (hqt : q < t) (hdt : t ∣ n)
    (hleast : ∀ s ∈ n.primeFactors, s ≠ 3 → s ≠ 5 → s ≠ p → s ≠ q → t ≤ s)
    (hsmall : ∀ s ∈ n.primeFactors, s ≤ t)
    (hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * (((p : ℚ) / (p - 1)) *
      (((q : ℚ) / (q - 1)) * ((t : ℚ) / (t - 1))))) ≤ 2) :
    False := by
  have hn0 : 0 < n := hodd.pos
  have pne3 : p ≠ 3 := by omega
  have pne5 : p ≠ 5 := by omega
  have qne3 : q ≠ 3 := by omega
  have qne5 : q ≠ 5 := by omega
  have qnep : q ≠ p := by omega
  have tne3 : t ≠ 3 := by omega
  have tne5 : t ≠ 5 := by omega
  have tnep : t ≠ p := by omega
  have tneq : t ≠ q := by omega
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have mp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdp, hn0.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdq, hn0.ne'⟩
  have mt : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, hdt, hn0.ne'⟩
  let S : Finset ℕ := insert 3 (insert 5 (insert p (insert q {t})))
  have h3out : 3 ∉ insert 5 (insert p (insert q ({t} : Finset ℕ))) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
    · exact pne3 h.symm
    · exact qne3 h.symm
    · exact tne3 h.symm
  have h5out : 5 ∉ insert p (insert q ({t} : Finset ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact pne5 h.symm
    · exact qne5 h.symm
    · exact tne5 h.symm
  have hpout : p ∉ insert q ({t} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact qnep h.symm
    · exact tnep h.symm
  have hqout : q ∉ ({t} : Finset ℕ) := by
    intro h
    exact tneq (Finset.mem_singleton.mp h).symm
  have hcardS : S.card = 5 := by
    unfold S
    rw [Finset.card_insert_of_notMem h3out, Finset.card_insert_of_notMem h5out,
      Finset.card_insert_of_notMem hpout, Finset.card_insert_of_notMem hqout,
      Finset.card_singleton]
  have hsub : n.primeFactors ⊆ S := by
    intro s hs
    by_cases hs3 : s = 3
    · simp [hs3, S]
    by_cases hs5 : s = 5
    · simp [hs5, S]
    by_cases hsp : s = p
    · simp [hsp, S]
    by_cases hsq : s = q
    · simp [hsq, S]
    have : s = t := by
      have hge := hleast s hs hs3 hs5 hsp hsq
      have hle := hsmall s hs
      omega
    simp [this, S]
  have hcard : n.primeFactors.card ≤ 5 := (Finset.card_le_card hsub).trans_eq hcardS
  have sub : ∀ x ∈ [3, 5, p, q, t], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact m3
    · exact m5
    · exact mp
    · exact mq
    · rcases hx with rfl
      exact mt
  have nd : [3, 5, p, q, t].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton t⟩⟩⟩⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
      · exact pne3 h.symm
      · exact qne3 h.symm
      · exact tne3 h.symm
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact pne5 h.symm
      · exact qne5 h.symm
      · exact tne5 h.symm
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact qnep h.symm
      · exact tnep h.symm
    · intro h
      exact tneq (List.mem_singleton.mp h).symm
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
  have hBt : (t : ℚ) ≤ ((t : ℚ) / (t - 1)) * (t - 1) := by
    have hpos : (t : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < t by omega)))
    rw [div_mul_cancel₀ _ hpos]
  have ct := local_ratio_le t (n.factorization t) ht ((t : ℚ) / (t - 1)) hBt
  have bounds : List.Forall₂ (fun u c => (u ^ n.factorization u).abundancyIndex ≤ c)
      [3, 5, p, q, t]
      [(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1), (q : ℚ) / (q - 1), (t : ℚ) / (t - 1)] :=
    .cons c3 (.cons c5 (.cons cp (.cons cq (.cons ct .nil))))
  have limit : ([(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1), (q : ℚ) / (q - 1),
      (t : ℚ) / (t - 1)] : List ℚ).prod ≤ 2 := by
    simpa [List.prod_cons] using hcap
  exact exclude_full n hn0 hab [3, 5, p, q, t] nd hcard sub _ bounds limit

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R4.H1 := by
  intro n hodd hab _hcard h45 p hp hd _hleastp q hq hgt hdq _hleastq t ht hlo hqt hdt hleast hsmall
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
  have hq37 : 37 ≤ q := by
    have hp' := hp
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | hp'
    · by_contra hlt
      have hle : q ≤ 36 := by omega
      have hgt' : 31 < q := by omega
      interval_cases q
      · exact absurd hq (by norm_num : ¬ Nat.Prime 32)
      · exact absurd hq (by norm_num : ¬ Nat.Prime 33)
      · exact absurd hq (by norm_num : ¬ Nat.Prime 34)
      · exact absurd hq (by norm_num : ¬ Nat.Prime 35)
      · exact absurd hq (by norm_num : ¬ Nat.Prime 36)
    · omega
    · omega
    · omega
    · cases hp'
  have hp_ratio : (p : ℚ) / (p - 1) ≤ (31 : ℚ) / 30 := by
    have hpos : (0 : ℚ) < (p : ℚ) - 1 := by
      have h1 : (1 : ℕ) < p := by omega
      have : (1 : ℚ) < p := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : (31 : ℚ) ≤ p := by exact_mod_cast hp31
    linarith
  have hq_ratio : (q : ℚ) / (q - 1) ≤ (37 : ℚ) / 36 := by
    have hpos : (0 : ℚ) < (q : ℚ) - 1 := by
      have h1 : (1 : ℕ) < q := by omega
      have : (1 : ℚ) < q := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : (37 : ℚ) ≤ q := by exact_mod_cast hq37
    linarith
  have ht_ratio : (t : ℚ) / (t - 1) ≤ (231 : ℚ) / 230 := by
    have hpos : (0 : ℚ) < (t : ℚ) - 1 := by
      have h1 : (1 : ℕ) < t := by omega
      have : (1 : ℚ) < t := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have : (231 : ℚ) ≤ t := by exact_mod_cast hlo
    linarith
  have hq_nonneg : 0 ≤ (q : ℚ) / (q - 1) := by
    have hpos : (0 : ℚ) < (q : ℚ) - 1 := by
      have h1 : (1 : ℕ) < q := by omega
      have : (1 : ℚ) < q := by exact_mod_cast h1
      linarith
    exact div_nonneg (by exact_mod_cast (show 0 ≤ q by omega)) hpos.le
  have ht_nonneg : 0 ≤ (t : ℚ) / (t - 1) := by
    have hpos : (0 : ℚ) < (t : ℚ) - 1 := by
      have h1 : (1 : ℕ) < t := by omega
      have : (1 : ℚ) < t := by exact_mod_cast h1
      linarith
    exact div_nonneg (by exact_mod_cast (show 0 ≤ t by omega)) hpos.le
  have hinner : (q : ℚ) / (q - 1) * ((t : ℚ) / (t - 1)) ≤
      (37 : ℚ) / 36 * ((231 : ℚ) / 230) :=
    mul_le_mul hq_ratio ht_ratio ht_nonneg (by norm_num)
  have hmid : (p : ℚ) / (p - 1) * ((q : ℚ) / (q - 1) * ((t : ℚ) / (t - 1))) ≤
      (31 : ℚ) / 30 * ((37 : ℚ) / 36 * ((231 : ℚ) / 230)) :=
    mul_le_mul hp_ratio hinner (mul_nonneg hq_nonneg ht_nonneg) (by norm_num)
  have hscaled : (5 : ℚ) / 4 * ((p : ℚ) / (p - 1) * ((q : ℚ) / (q - 1) * ((t : ℚ) / (t - 1)))) ≤
      (5 : ℚ) / 4 * ((31 : ℚ) / 30 * ((37 : ℚ) / 36 * ((231 : ℚ) / 230))) :=
    mul_le_mul_of_nonneg_left hmid (by norm_num)
  have hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * (((p : ℚ) / (p - 1)) *
      (((q : ℚ) / (q - 1)) * ((t : ℚ) / (t - 1))))) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hscaled (by norm_num)).trans ?_
    norm_num
  exact (pure_impossible hodd hab h45 hpprime (by omega) hd hq hgt hdq ht hqt hdt hleast hsmall
    hcap).elim
