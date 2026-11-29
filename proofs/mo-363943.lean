import OMAStatements.S_mo_363943

namespace OMA.P_mo_363943

open OMA.S_mo_363943

lemma card_erase_two {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = n - 2 := by
  rw [Finset.card_erase_of_mem (by simp [Ne.symm h]), Finset.card_erase_of_mem (by simp)]
  simp
  omega

lemma count_small {n : ℕ} (hn : n < 2) (A : Matrix (Fin n) (Fin n) ℝ) :
    nonmetricCount A = 0 := by
  classical
  unfold nonmetricCount
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro j _ hj
  apply hj.1
  apply Fin.ext
  omega

lemma upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : PositiveOffDiagonal A) :
    nonmetricCount A ≤ n * (n - 2) := by
  classical
  by_cases hn : n < 2
  · simp [count_small hn A]
  unfold nonmetricCount
  calc
    _ ≤ ∑ _i : Fin n, (n - 2) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) (A i) (by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin]
        omega)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [← card_erase_two i j (Ne.symm hji)]
      apply Finset.card_le_card
      intro v hv
      have hvn := (Finset.mem_filter.mp hv).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Ne.symm hvn.1, by simp⟩⟩
      intro heq
      subst v
      obtain ⟨_, k, hki, hkj, hlt⟩ := hvn
      have hle := hmin k (Finset.mem_erase.mpr ⟨hki, by simp⟩)
      have hpos := hA k j hkj
      linarith
    _ = _ := by simp

def dist {n : ℕ} (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else n - i.val + j.val

def next {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

lemma next_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  unfold next at hv
  split at hv <;> simp at hv <;> omega

lemma dist_pos {n : ℕ} {i j : Fin n} (h : i ≠ j) : 0 < dist i j := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold dist
  split <;> omega

lemma dist_next {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : dist i (next i) = 1 := by
  unfold next
  split <;> unfold dist <;> simp only <;> split <;> omega

lemma dist_step {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    dist i j = 1 + dist (next i) j := by
  have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  unfold next
  split <;> unfold dist <;> simp only <;> split <;> split <;> omega

lemma attained (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, PositiveOffDiagonal A ∧
      nonmetricCount A = n * (n - 2) := by
  classical
  by_cases hn : 2 ≤ n
  swap
  · have hs : n < 2 := by omega
    have hz : n - 2 = 0 := by omega
    refine ⟨fun _ _ => 0, ?_, by simpa only [hz, Nat.mul_zero] using count_small hs (fun _ _ => 0)⟩
    intro i j hij
    exfalso
    apply hij
    apply Fin.ext
    omega
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (dist i j : ℝ) ^ 2
  have hA : PositiveOffDiagonal A := by
    intro i j h
    have hp : (0 : ℝ) < dist i j := by exact_mod_cast dist_pos h
    exact pow_pos hp _
  refine ⟨A, hA, ?_⟩
  have hrow (i : Fin n) :
      Finset.univ.filter (Nonmetric A i) = (Finset.univ.erase i).erase (next i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
    constructor
    · rintro ⟨hij, k, hki, hkj, hlt⟩
      refine ⟨?_, Ne.symm hij⟩
      intro hj
      subst j
      have hp : (1 : ℝ) ≤ dist i k := by exact_mod_cast dist_pos (Ne.symm hki)
      have hq : (0 : ℝ) < dist k (next i) := by exact_mod_cast dist_pos hkj
      change (dist i k : ℝ) ^ 2 + (dist k (next i) : ℝ) ^ 2 < (dist i (next i) : ℝ) ^ 2 at hlt
      rw [dist_next hn] at hlt
      push_cast at hlt
      nlinarith
    · rintro ⟨hj, hji⟩
      refine ⟨Ne.symm hji, next i, next_ne hn i, Ne.symm hj, ?_⟩
      have hp : (0 : ℝ) < dist (next i) j := by exact_mod_cast dist_pos (Ne.symm hj)
      change (dist i (next i) : ℝ) ^ 2 + (dist (next i) j : ℝ) ^ 2 < (dist i j : ℝ) ^ 2
      have hs : (dist i j : ℝ) = 1 + (dist (next i) j : ℝ) := by
        exact_mod_cast dist_step i j (Ne.symm hji)
      rw [dist_next hn, hs]
      push_cast
      nlinarith
  unfold nonmetricCount
  simp_rw [hrow, card_erase_two _ _ (Ne.symm (next_ne hn _))]
  simp

end OMA.P_mo_363943

theorem OMA.solution : type_of% @OMA.S_mo_363943.main := by
  exact ⟨fun _ => OMA.P_mo_363943.upper, OMA.P_mo_363943.attained⟩
