import OMAStatements.S_arxiv_2402_17962
import Mathlib

open OMA.S_arxiv_2402_17962
namespace JohnsonCertificate

-- Each of the 56 three-element subsets occupies one path node.
private def order : List ℕ := [
    73, 13, 19, 37, 25, 67, 131, 70, 41, 69, 133, 11, 22, 35,
    21, 7, 137, 38, 134, 14, 28, 76, 74, 42, 26, 140, 138, 49,
    161, 97, 44, 50, 162, 98, 56, 168, 104, 100, 145, 81, 146, 224,
    82, 52, 176, 164, 193, 152, 88, 200, 148, 208, 84, 196, 194, 112]

-- First and last incident path nodes for each four-element set. Other
-- masks are unused. The incidence calculation below verifies the table.
private def spans : Array (ℕ × ℕ) := #[
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (1,19),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,15),
    (0,0), (0,0), (0,0), (2,24), (0,0), (1,20), (12,24), (0,0),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,17),
    (0,0), (0,0), (0,0), (8,23), (0,0), (1,30), (17,30), (0,0),
    (0,0), (0,0), (0,0), (2,31), (0,0), (3,43), (12,43), (0,0),
    (0,0), (4,34), (23,34), (0,0), (20,43), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (5,15),
    (0,0), (0,0), (0,0), (0,22), (0,0), (0,21), (7,22), (0,0),
    (0,0), (0,0), (0,0), (2,42), (0,0), (9,52), (7,52), (0,0),
    (0,0), (0,48), (22,48), (0,0), (20,52), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (5,33), (0,0), (3,37), (7,37), (0,0),
    (0,0), (0,36), (22,36), (0,0), (21,37), (0,0), (0,0), (0,0),
    (0,0), (27,55), (31,55), (0,0), (37,55), (0,0), (0,0), (0,0),
    (34,55), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,18),
    (0,0), (0,0), (0,0), (6,26), (0,0), (1,25), (18,26), (0,0),
    (0,0), (0,0), (0,0), (2,40), (0,0), (10,50), (12,50), (0,0),
    (0,0), (4,47), (24,47), (0,0), (20,50), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (6,32), (0,0), (3,45), (17,45), (0,0),
    (0,0), (8,35), (23,35), (0,0), (25,45), (0,0), (0,0), (0,0),
    (0,0), (27,44), (31,44), (0,0), (43,50), (0,0), (0,0), (0,0),
    (34,47), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (5,54), (0,0), (9,53), (7,54), (0,0),
    (0,0), (0,49), (22,54), (0,0), (21,53), (0,0), (0,0), (0,0),
    (0,0), (38,51), (40,54), (0,0), (50,53), (0,0), (0,0), (0,0),
    (47,51), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (0,0), (28,46), (32,54), (0,0), (37,53), (0,0), (0,0), (0,0),
    (35,49), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (41,55), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
    (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]

private def interval (v : ℕ) := spans.getD v (0,0)
private def bags (j v : ℕ) : Bool := decide ((interval v).1 ≤ j ∧ j ≤ (interval v).2)

set_option maxRecDepth 100000 in
private theorem endpoints : (sets 8 4).all (fun v =>
    decide ((interval v).1 ≤ (interval v).2 ∧ (interval v).2 < 56)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem incidence : (sets 8 3).all (fun f =>
    decide (order.idxOf f < 56) && (sets 8 4).all (fun v =>
      !(contains v f) || bags (order.idxOf f) v)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem sizes : (List.range 56).all (fun j => decide (load 8 4 (bags j) ≤ 42)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem original : load 8 4 (paperBag 8 4 74) = 44 := by decide +kernel

private theorem valid : decomposition 8 4 56 (fun j => j-1) bags := by
  refine ⟨by decide, by intro j hj _; change j-1 < j; omega, ?_, ?_⟩
  · intro v hv
    have bounds := of_decide_eq_true (List.all_eq_true.mp endpoints v hv)
    refine ⟨(interval v).1, by omega, by simp [bags, bounds.1], ?_⟩
    intro j _ hj hne
    have h := of_decide_eq_true hj
    exact ⟨by omega, by apply decide_eq_true; change (interval v).1 ≤ j-1 ∧ j-1 ≤ (interval v).2; omega⟩
  · intro u hu v hv _ f hf hfu hfv
    have data := Bool.and_eq_true_iff.mp (List.all_eq_true.mp incidence f hf)
    refine ⟨order.idxOf f, of_decide_eq_true data.1, ?_, ?_⟩
    · simpa [hfu] using List.all_eq_true.mp data.2 u hu
    · simpa [hfv] using List.all_eq_true.mp data.2 v hv

end JohnsonCertificate

open JohnsonCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_17962.main) := by
  intro h
  obtain ⟨j,hj,hbig⟩ := h 8 4 (by decide) (by decide) 74 (by decide +kernel) (by decide)
    56 (fun j => j-1) bags valid
  have small := of_decide_eq_true (List.all_eq_true.mp sizes j (List.mem_range.mpr hj))
  rw [original] at hbig
  omega
