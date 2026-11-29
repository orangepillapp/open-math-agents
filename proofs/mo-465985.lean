import OMAStatements.S_mo_465985
import Mathlib

open OMA.S_mo_465985

namespace OMA.P_mo_465985

lemma product_difference {I : Type} (a b M L : I → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (ha : ∀ i, |a i| ≤ M i) (hb : ∀ i, |b i| ≤ M i) (hL : ∀ i, 0 ≤ L i)
    (hclose : ∀ i, |a i - b i| ≤ L i * d) (s : Finset I) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ (∏ i ∈ s, (M i + L i)) * d := by
  classical
  have hM (i : I) : 0 ≤ M i := (abs_nonneg _).trans (ha i)
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert i s hi ih =>
    let P := ∏ j ∈ s, a j
    let Q := ∏ j ∈ s, b j
    let C := ∏ j ∈ s, (M j + L j)
    have hPC : |P| ≤ C := by
      dsimp [P, C]
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg (a j))
        (fun j _ => (ha j).trans (le_add_of_nonneg_right (hL j)))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    change |a i * P - b i * Q| ≤ ((M i + L i) * C) * d
    calc
      _ = |(a i - b i) * P + b i * (P - Q)| := by ring_nf
      _ ≤ |a i - b i| * |P| + |b i| * |P - Q| := by
        simpa only [abs_mul] using abs_add_le ((a i - b i) * P) (b i * (P - Q))
      _ ≤ (L i * d) * C + M i * (C * d) :=
        add_le_add (mul_le_mul (hclose i) hPC (abs_nonneg _) (mul_nonneg (hL i) hd))
          (mul_le_mul (hb i) ih (abs_nonneg _) (hM i))
      _ = _ := by ring

end OMA.P_mo_465985

open OMA.P_mo_465985

theorem OMA.solution : type_of% @OMA.S_mo_465985.main := by
  intro X _ n S x₀ K L hS hL hK x y hx hy
  let W := insert x₀ S
  let m (i : Fin n) := |K i (x₀, x₀)| + L i * Metric.diam W
  let p (z : Fin n → X) (i : Fin n) := (z i, Fin.cons (α := fun _ => X) x₀ z i.castSucc)
  have hw : Bornology.IsBounded W := hS.insert x₀
  have hx₀ : x₀ ∈ W := Set.mem_insert _ _
  have hmem (z : Fin n → X) (hz : ∀ i, z i ∈ S) (i : Fin n) : p z i ∈ W ×ˢ W := by
    change z i ∈ W ∧ Fin.cons (α := fun _ => X) x₀ z i.castSucc ∈ W
    refine ⟨Set.mem_insert_of_mem _ (hz i), ?_⟩
    generalize i.castSucc = j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hx₀
    · exact Set.mem_insert_of_mem _ (hz j)
  have hbound (z : Fin n → X) (hz : ∀ i, z i ∈ S) (i : Fin n) :
      |K i (p z i)| ≤ m i := by
    obtain ⟨h1, h2⟩ := hmem z hz i
    have hd : dist (p z i) (x₀, x₀) ≤ Metric.diam W := by
      rw [Prod.dist_eq]
      exact max_le (Metric.dist_le_diam_of_mem hw h1 hx₀) (Metric.dist_le_diam_of_mem hw h2 hx₀)
    have h := hK i (p z i) (hmem z hz i) (x₀, x₀) ⟨hx₀, hx₀⟩
    calc
      _ = |(K i (p z i) - K i (x₀, x₀)) + K i (x₀, x₀)| := by rw [sub_add_cancel]
      _ ≤ |K i (p z i) - K i (x₀, x₀)| + |K i (x₀, x₀)| := abs_add_le _ _
      _ ≤ _ := by
        dsimp [m]
        linarith [h.trans (mul_le_mul_of_nonneg_left hd (hL i))]
  have hclose (i : Fin n) : |K i (p x i) - K i (p y i)| ≤ L i * dist x y := by
    apply (hK i (p x i) (hmem x hx i) (p y i) (hmem y hy i)).trans
    apply mul_le_mul_of_nonneg_left _ (hL i)
    rw [Prod.dist_eq]
    apply max_le (dist_le_pi_dist x y i)
    change dist (Fin.cons (α := fun _ => X) x₀ x i.castSucc) (Fin.cons (α := fun _ => X) x₀ y i.castSucc) ≤ dist x y
    generalize i.castSucc = j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [dist_nonneg]
    · exact dist_le_pi_dist x y j
  exact product_difference (fun i => K i (p x i)) (fun i => K i (p y i)) m L (dist x y)
    dist_nonneg (hbound x hx) (hbound y hy) hL hclose Finset.univ
