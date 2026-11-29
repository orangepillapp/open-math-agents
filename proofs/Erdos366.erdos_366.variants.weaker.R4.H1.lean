import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  intro A Y hA hY h p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ A ^ 3 * Y ^ 2 := Nat.dvd_of_mem_primeFactors hp
  have hne : A ^ 2 * Y ≠ 0 := by positivity
  have hpd2 : p ∣ A ^ 2 * Y := by
    rcases (Nat.Prime.dvd_mul hp').1 hpd with h1 | h1
    · exact dvd_mul_of_dvd_left (dvd_pow (hp'.dvd_of_dvd_pow h1) (by norm_num)) _
    · exact dvd_mul_of_dvd_right (hp'.dvd_of_dvd_pow h1) _
  have h2 : p ^ 2 ∣ A ^ 2 * Y := h p (Nat.mem_primeFactors.2 ⟨hp', hpd2, hne⟩)
  by_cases hpA : p ∣ A
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpA 3) _
  · have hcop : Nat.Coprime (p ^ 2) (A ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp').2 hpA)
    have hY2 : p ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h2
    have : p ^ 4 ∣ Y ^ 2 := by
      have := pow_dvd_pow_of_dvd hY2 2
      rwa [← pow_mul] at this
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by norm_num)).trans this) _
