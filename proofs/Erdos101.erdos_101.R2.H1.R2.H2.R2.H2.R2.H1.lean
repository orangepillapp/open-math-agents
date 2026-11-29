import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H1

Swap the double sum over `(W_i, A')` via indicator functions and evaluate `(W_i.filter (· ∈ L)).card = 1`.

Credit: @DPS0340
-/

namespace Proof45874R2H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro W0 W1 A' hA
  have hswap : ∀ W : Finset ℝ², (∀ L ∈ A', (W.filter (fun p => p ∈ L)).card = 1) →
      (∑ p ∈ W, (A'.filter (fun L => p ∈ L)).card) = A'.card := by
    intro W hW
    calc ∑ p ∈ W, (A'.filter (fun L => p ∈ L)).card
        = ∑ p ∈ W, ∑ L ∈ A', if p ∈ L then 1 else 0 :=
          Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ L ∈ A', ∑ p ∈ W, if p ∈ L then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ A', (W.filter (fun p => p ∈ L)).card :=
          Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
      _ = ∑ _L ∈ A', 1 := Finset.sum_congr rfl hW
      _ = A'.card := by simp
  exact ⟨hswap W0 (fun L hL => (hA L hL).1), hswap W1 (fun L hL => (hA L hL).2)⟩

end Proof45874R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H1 :=
  Proof45874R2H1.h1
