import OMAStatements.S_arxiv_2011_12591
import Mathlib

namespace EhrhartExample
open OMA.S_arxiv_2011_12591

private def u : Fin 4 → Normal 2 := ![![1,3],![1,-3],![-1,3],![-1,-3]]
private def a : Fin 4 → ℚ := fun _ => 1
private def mids : Fin 4 → Point 2 :=
  ![![1/2,1/6],![1/2,-1/6],![-1/2,1/6],![-1/2,-1/6]]

private theorem pres : facetPresentation u a 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨⟨![u j 0, 0], ?_⟩, by norm_num [a]⟩
    fin_cases j <;> decide
  · intro j
    exact ⟨mids j, (show ∀ j, pairing (u j) (mids j) = a j ∧
      ∀ k, k ≠ j → pairing (u k) (mids j) < a k by decide +kernel) j⟩
  · intro x hx i
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    rw [show u 2 = ![-1,3] by rfl] at h2
    rw [show u 3 = ![-1,-3] by rfl] at h3
    norm_num [pairing, Fin.sum_univ_two, u, a] at h0 h1 h2 h3
    fin_cases i <;> constructor <;> norm_num <;> linarith

end EhrhartExample

open EhrhartExample OMA.S_arxiv_2011_12591

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2011_12591.main) := by
  intro h
  obtain ⟨p,hd,hp⟩ := (h 2 4 1 u a pres).2 (fun _ => ⟨1, by decide, rfl⟩)
  have formula (n : ℕ) :
      p.coeff 0 + p.coeff 1 * (n : ℚ) + p.coeff 2 * (n : ℚ)^2 = count u a 1 n := by
    have he := hp n
    rw [p.eval_eq_sum_range' (n := 3) (by omega)] at he
    simpa [Finset.sum_range_succ] using he
  have c0 : count u a 1 0 = 1 := by decide +kernel
  have c1 : count u a 1 1 = 3 := by decide +kernel
  have c2 : count u a 1 2 = 5 := by decide +kernel
  have c3 : count u a 1 3 = 9 := by decide +kernel
  have e0 := formula 0
  have e1 := formula 1
  have e2 := formula 2
  have e3 := formula 3
  rw [c0] at e0
  rw [c1] at e1
  rw [c2] at e2
  rw [c3] at e3
  norm_num at e0 e1 e2 e3
  linarith

