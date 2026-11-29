import OMAStatements.S_mo_130195
import Mathlib

-- Problem mo-130195: the conjectured evaluation of the alternating sum with Barnes G functions is false.
-- Upstream: statements/mo-130195.lean (declaration OMA.S_mo_130195.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Counterexample: k = 1 (odd), n = 1. The sum has the single term m = 0, equal to
-- G(3) / (G(2) G(2) 1!) = 1, while the claimed value is n - 2k^2 - 2k = -3.
-- (For k = 1 the sum is G(n+2) / G(n+1) = n!, never n - 4.)

open OMA.S_mo_130195

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130195.main) := by
  intro h
  have h1 := h 1 1 le_rfl (by norm_num)
  have hodd : Odd 1 := odd_one
  simp only [hodd, if_true] at h1
  norm_num [barnesG, Finset.prod_range_succ] at h1
