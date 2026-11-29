import OMAStatements.S_arxiv_2207_13455
import Mathlib

-- Problem: every Stäckel-compact Hausdorff space is countably compact (arXiv 2207.13455).
-- Upstream: statements/arxiv-2207.13455.lean (declaration OMA.S_arxiv_2207_13455.main)
-- Credit: @marcusbuffett
-- Proof: if U 0, U 1, … had no finite subcover, pick x k outside U 0 ∪ … ∪ U k. Then
-- x k ∈ U j forces k < j, so each open U j meets the range of x in finitely many points and
-- every subset of that range is closed (finite sets are closed in a T₁ space). By Ramsey's
-- theorem for sequences some subsequence x ∘ g is ≼-increasing or strictly non-increasing.
-- An increasing one has a greatest element, which would then repeat at arbitrarily large
-- indices inside a single U j; a non-increasing one has no least element.

namespace OMA.P_arxiv_2207_13455

open OMA.S_arxiv_2207_13455 Set

universe u

theorem main' (X : Type u) [TopologicalSpace X] [T2Space X] (h : IsStackelCompact X) :
    IsCountablyCompact X := by
  classical
  obtain ⟨le, hlin, hF⟩ := h
  intro U hU hcov
  by_contra hno
  push Not at hno
  have hpick : ∀ k : ℕ, ∃ p : X, ∀ j, j ≤ k → p ∉ U j := by
    intro k
    obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hno (k + 1))
    refine ⟨p, fun j hj hpj => hp ?_⟩
    exact Set.mem_iUnion₂.2 ⟨j, by omega, hpj⟩
  choose x hx using hpick
  have hxU : ∀ k j, x k ∈ U j → k < j := by
    intro k j h
    by_contra hkj
    exact hx k j (by omega) h
  have hcover : ∀ y : X, ∃ j, y ∈ U j := by
    intro y
    have : y ∈ ⋃ n, U n := by rw [hcov]; trivial
    exact Set.mem_iUnion.1 this
  have hclosed : ∀ T : Set X, T ⊆ range x → IsClosed T := by
    intro T hT
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨j, hj⟩ := hcover y
    let F : Set X := ((Finset.range j).image x : Set X) \ {y}
    have hFfin : F.Finite := ((Finset.range j).image x).finite_toSet.diff
    refine ⟨U j \ F, ?_, (hU j).sdiff hFfin.isClosed, ⟨hj, fun hyF => hyF.2 rfl⟩⟩
    rintro z ⟨hzU, hzF⟩ hzT
    obtain ⟨k, rfl⟩ := hT hzT
    have hk := hxU k j hzU
    have : x k ∈ F ∨ x k = y := by
      by_cases hky : x k = y
      · exact Or.inr hky
      · left
        refine ⟨?_, hky⟩
        simp only [Finset.coe_image, Finset.coe_range]
        exact ⟨k, Set.mem_Iio.2 hk, rfl⟩
    rcases this with h1 | h1
    · exact hzF h1
    · exact hy (h1 ▸ hzT)
  have := hlin
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq le x
  have hTsub : range (x ∘ g) ⊆ range x := by
    rintro _ ⟨n, rfl⟩; exact ⟨g n, rfl⟩
  have hTc := hclosed _ hTsub
  have hTne : (range (x ∘ g)).Nonempty := ⟨_, 0, rfl⟩
  rcases hg with hinc | hdec
  · obtain ⟨b, ⟨k, rfl⟩, hb⟩ := (hF _ hTc hTne).2
    obtain ⟨j, hj⟩ := hcover (x (g k))
    have hn : k < k + j + 1 := by omega
    have h1 := hinc k (k + j + 1) hn
    have h2 := hb (x (g (k + j + 1))) ⟨k + j + 1, rfl⟩
    have heq : x (g (k + j + 1)) = x (g k) := antisymm h2 h1
    have hlt := hxU (g (k + j + 1)) j (heq ▸ hj)
    have hge : k + j + 1 ≤ g (k + j + 1) := g.strictMono.id_le _
    omega
  · obtain ⟨a, ⟨k, rfl⟩, ha⟩ := (hF _ hTc hTne).1
    exact hdec k (k + 1) (Nat.lt_succ_self k) (ha (x (g (k + 1))) ⟨k + 1, rfl⟩)

end OMA.P_arxiv_2207_13455

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_13455.main := by
  intro X _ _ h
  exact OMA.P_arxiv_2207_13455.main' X h
