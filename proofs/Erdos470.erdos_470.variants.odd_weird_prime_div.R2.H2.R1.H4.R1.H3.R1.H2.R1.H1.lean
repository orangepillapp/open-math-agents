import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib.Tactic.NormNum

/-! For each p in {29, 31, 37, 41, 43}, no odd abundant number has prime support contained in
{3, 5, p}: `(3/2)·(5/4)·(p/(p-1))` is strictly less than 2. -/

open OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1

theorem pure_impossible {n p : ℕ} (hodd : Odd n) (hab : n.Abundant) (h45 : 45 ∣ n)
    (hp : p.Prime) (hbig : 5 < p) (hd : p ∣ n)
    (hleast : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → p ≤ r)
    (hsmall : ∀ r ∈ n.primeFactors, r ≤ p)
    (hcap : (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ((p : ℚ) / (p - 1))) ≤ 2) : False := by
  have hn0 : 0 < n := hodd.pos
  have pne3 : p ≠ 3 := by omega
  have pne5 : p ≠ 5 := by omega
  have m3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by norm_num : 3 ∣ 45).trans h45, hn0.ne'⟩
  have m5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : 5 ∣ 45).trans h45, hn0.ne'⟩
  have mp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn0.ne'⟩
  let S : Finset ℕ := insert 3 (insert 5 {p})
  have h3out : 3 ∉ insert 5 ({p} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
    · exact pne3 h.symm
  have h5out : 5 ∉ ({p} : Finset ℕ) := by
    intro h
    exact pne5 (Finset.mem_singleton.mp h).symm
  have hcardS : S.card = 3 := by
    unfold S
    rw [Finset.card_insert_of_notMem h3out, Finset.card_insert_of_notMem h5out,
      Finset.card_singleton]
  have hsub : n.primeFactors ⊆ S := by
    intro r hr
    by_cases hr3 : r = 3
    · simp [hr3, S]
    by_cases hr5 : r = 5
    · simp [hr5, S]
    have : r = p := by
      have hge := hleast r hr hr3 hr5
      have hle := hsmall r hr
      omega
    simp [this, S]
  have hcard : n.primeFactors.card ≤ 3 := (Finset.card_le_card hsub).trans_eq hcardS
  have sub : ∀ x ∈ [3, 5, p], x ∈ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact mp
  have nd : [3, 5, p].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton p⟩⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact absurd h (by norm_num : (3 : ℕ) ≠ 5)
      · exact pne3 h.symm
    · intro h
      simpa using pne5 (List.mem_singleton.mp h).symm
  have c3 := local_ratio_le 3 (n.factorization 3) Nat.prime_three (3 / 2) (by norm_num)
  have c5 := local_ratio_le 5 (n.factorization 5) (by norm_num) (5 / 4) (by norm_num)
  have hB : (p : ℚ) ≤ ((p : ℚ) / (p - 1)) * (p - 1) := by
    have hpos : (p : ℚ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (show 1 < p by omega)))
    rw [div_mul_cancel₀ _ hpos]
  have cp := local_ratio_le p (n.factorization p) hp ((p : ℚ) / (p - 1)) hB
  have bounds : List.Forall₂ (fun q c => (q ^ n.factorization q).abundancyIndex ≤ c)
      [3, 5, p] [(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1)] :=
    .cons c3 (.cons c5 (.cons cp .nil))
  have limit : ([(3 : ℚ) / 2, 5 / 4, (p : ℚ) / (p - 1)] : List ℚ).prod ≤ 2 := by
    simpa [List.prod_cons] using hcap
  exact exclude_full n hn0 hab [3, 5, p] nd hcard sub _ bounds limit

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n hodd hab _hcard h45 p hp hd hleast hsmall
  have hfalse : False := by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · exact pure_impossible hodd hab h45 (by norm_num) (by norm_num) hd hleast hsmall (by norm_num)
    · exact pure_impossible hodd hab h45 (by norm_num) (by norm_num) hd hleast hsmall (by norm_num)
    · exact pure_impossible hodd hab h45 (by norm_num) (by norm_num) hd hleast hsmall (by norm_num)
    · exact pure_impossible hodd hab h45 (by norm_num) (by norm_num) hd hleast hsmall (by norm_num)
    · rcases hp with rfl | hp
      · exact pure_impossible hodd hab h45 (by norm_num) (by norm_num) hd hleast hsmall (by norm_num)
      · cases hp
  exact hfalse.elim
