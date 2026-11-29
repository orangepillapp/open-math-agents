import OMAStatements.S_mo_314015
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open OMA.S_mo_314015

private def evenMasks : Fin 4 → Fin 3 → Bool :=
  ![![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]]

private theorem twoDifferences :
    ∀ u v : Fin 4, u ≠ v →
      ∃ i j : Fin 3, i ≠ j ∧ evenMasks u i ≠ evenMasks v i ∧ evenMasks u j ≠ evenMasks v j := by
  decide +kernel

private noncomputable def failing {n : ℕ} (w : Fin n → ℝ) (side : Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => sideSum w side x < 1

/- Four even flips of the three parts give disjoint copies of the failing
   subsets. A collision across different flips would give the two failing
   subsets total weight at least two from the two parts flipped differently. -/
private theorem failing_card {n : ℕ} (w : Fin n → ℝ) (side : Bool) (part : Fin n → Fin 3)
    (hw : ∀ i, 0 ≤ w i)
    (hpart : ∀ j, ∑ i, (if part i = j then w i else 0) = 1) :
    4 * (failing w side).card ≤ Fintype.card (Fin n → Bool) := by
  let flip (z : Fin 4 × ↥(failing w side)) (l : Fin n) :=
    Bool.xor (z.2.val l) (evenMasks z.1 (part l))
  have hinj : Function.Injective flip := by
    rintro ⟨u, x⟩ ⟨v, y⟩ he
    by_cases huv : u = v
    · subst v
      congr 1
      apply Subtype.ext
      funext l
      have h := congrFun he l
      change Bool.xor (x.val l) (evenMasks u (part l)) =
        Bool.xor (y.val l) (evenMasks u (part l)) at h
      cases hx : x.val l <;> cases hy : y.val l <;> cases hm : evenMasks u (part l) <;>
        simp_all [Bool.xor]
    · obtain ⟨i, j, hij, hi, hj⟩ := twoDifferences u v huv
      have cover (l : Fin n) (hd : part l = i ∨ part l = j) :
          (if x.val l = side then w l else 0) + (if y.val l = side then w l else 0) = w l := by
        have hm : evenMasks u (part l) ≠ evenMasks v (part l) := by
          rcases hd with h | h
          · simpa [h] using hi
          · simpa [h] using hj
        have h := congrFun he l
        change Bool.xor (x.val l) (evenMasks u (part l)) =
          Bool.xor (y.val l) (evenMasks v (part l)) at h
        have hn : x.val l ≠ y.val l := by
          intro eq
          rw [eq] at h
          cases hx : y.val l <;> cases hu : evenMasks u (part l) <;>
            cases hv : evenMasks v (part l) <;> simp_all [Bool.xor]
        cases side <;> cases hx : x.val l <;> cases hy : y.val l <;> simp_all
      have hsum : 2 ≤ sideSum w side x.val + sideSum w side y.val := by
        rw [sideSum, sideSum, ← Finset.sum_add_distrib]
        have htwo := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun l => if part l = i then w l else 0)
          (g := fun l => if part l = j then w l else 0)
        rw [hpart, hpart] at htwo
        rw [show (2 : ℝ) = 1 + 1 by norm_num, ← htwo]
        apply Finset.sum_le_sum
        intro l hl
        by_cases hli : part l = i
        · simp [hli, hij, cover l (Or.inl hli)]
        · by_cases hlj : part l = j
          · simp [hlj, hij.symm, cover l (Or.inr hlj)]
          · simp only [hli, hlj, if_false, add_zero]
            have h := hw l
            split_ifs <;> linarith
      have hx : sideSum w side x.val < 1 := (Finset.mem_filter.mp x.property).2
      have hy : sideSum w side y.val < 1 := (Finset.mem_filter.mp y.property).2
      linarith
  simpa using Fintype.card_le_of_injective flip hinj

theorem OMA.solution : type_of% @OMA.S_mo_314015.main := by
  intro n w hw _ hparts
  let b (j : Fin 4) := failing (w j) (desiredSide j)
  have hcard (j : Fin 4) : 4 * (b j).card ≤ Fintype.card (Fin n → Bool) := by
    obtain ⟨part, hpart⟩ := hparts j
    exact failing_card _ _ part (fun i => (hw j i).le) hpart
  have h0 := hcard 0
  have h1 := hcard 1
  have h2 := hcard 2
  have h3 := hcard 3
  have intersect : 0 < (b 0 ∩ b 1).card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, ?_⟩
    simp [b, failing, sideSum, desiredSide]
  have h01 := Finset.card_union_add_card_inter (b 0) (b 1)
  have h23 := Finset.card_union_le (b 2) (b 3)
  have hall := Finset.card_union_le (b 0 ∪ b 1) (b 2 ∪ b 3)
  have hlt : ((b 0 ∪ b 1) ∪ (b 2 ∪ b 3)).card < (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, fun j => le_of_not_gt fun hj => hx ?_⟩
  have hmem : x ∈ b j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  fin_cases j <;> simp only [Finset.mem_union] <;> tauto
