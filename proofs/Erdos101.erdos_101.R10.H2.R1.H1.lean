import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

-- Credit: @Oceanswave
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1.H1 := by
  intro U C hU hC
  have hsum : ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card =
      4 * C.card := by
    calc ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card
        = ∑ u ∈ U, ∑ n ∈ C, if n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ = ∑ n ∈ C, ∑ u ∈ U, if n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ n ∈ C, (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
          refine Finset.sum_congr rfl fun n _ => by rw [Finset.card_filter]
      _ = ∑ _n ∈ C, 4 := Finset.sum_congr rfl fun n hn => (hC n hn).2
      _ = 4 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · let pairs : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      fun n => (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).offDiag
    have hdisj : (C : Set (Fin 3 → ℝ)).PairwiseDisjoint pairs := by
      intro n1 hn1 n2 hn2 hne
      refine Finset.disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp huv1
      obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp huv2
      have huU := (Finset.mem_filter.mp hu1).1
      have hvU := (Finset.mem_filter.mp hv1).1
      exact hne (OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts
        (hU _ huU) (hU _ hvU) huv (hC n1 hn1).1 (hC n2 hn2).1
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2
        (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2)
    have hcard : ∀ n ∈ C, (pairs n).card = 12 := fun n hn => by
      dsimp only [pairs]; rw [Finset.offDiag_card, (hC n hn).2]
    have hsub : C.biUnion pairs ⊆ U.offDiag := by
      intro uv huv
      obtain ⟨n, _, huvn⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huvn
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hne⟩
    calc 12 * C.card = ∑ n ∈ C, (pairs n).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (C.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.offDiag.card := Finset.card_le_card hsub
      _ = U.card * U.card - U.card := Finset.offDiag_card (s := U)
      _ = U.card * (U.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro u hu
    let Cu := C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    let stars : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) :=
      fun n => (U.filter (fun v => n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0)).erase u
    have hdisj : (Cu : Set (Fin 3 → ℝ)).PairwiseDisjoint stars := by
      intro n1 hn1 n2 hn2 hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨hvu, hv1f⟩ := Finset.mem_erase.mp hv1
      obtain ⟨_, hv2f⟩ := Finset.mem_erase.mp hv2
      have hvU := (Finset.mem_filter.mp hv1f).1
      exact hne (OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts
        (hU u hu) (hU v hvU) hvu.symm
        (hC n1 (Finset.mem_filter.mp hn1).1).1 (hC n2 (Finset.mem_filter.mp hn2).1).1
        (Finset.mem_filter.mp hn1).2 (Finset.mem_filter.mp hv1f).2
        (Finset.mem_filter.mp hn2).2 (Finset.mem_filter.mp hv2f).2)
    have hcard : ∀ n ∈ Cu, (stars n).card = 3 := by
      intro n hn
      dsimp only [stars]
      have humem : u ∈ U.filter (fun v => n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0) :=
        Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hn).2⟩
      rw [Finset.card_erase_of_mem humem, (hC n (Finset.mem_filter.mp hn).1).2]
    have hsub : Cu.biUnion stars ⊆ U.erase u := by
      intro v hv
      obtain ⟨n, _, hvn⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hvu, hvf⟩ := Finset.mem_erase.mp hvn
      exact Finset.mem_erase.mpr ⟨hvu, (Finset.mem_filter.mp hvf).1⟩
    calc 3 * Cu.card = ∑ n ∈ Cu, (stars n).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Cu.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (U.erase u).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hu
  · let f : (Fin 3 → ℝ) → ℕ :=
      fun u => (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun u => (f u : ℝ)) (fun _ => (1 : ℝ))
    have hsumR : (∑ u ∈ U, (f u : ℝ)) = 4 * (C.card : ℝ) := by exact_mod_cast hsum
    have h1 : (∑ u ∈ U, (f u : ℝ) * 1) = 4 * (C.card : ℝ) := by simpa using hsumR
    have h2 : (∑ _u ∈ U, (1 : ℝ) ^ 2) = (U.card : ℝ) := by simp
    rw [h1, h2] at hcs
    have hreal : (16 : ℝ) * (C.card : ℝ) ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, (f u : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast hreal
