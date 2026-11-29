import OMAStatements.S_oeis_a267700

open OMA.S_oeis_a267700 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267700.main) := by
  intro h
  have h2 := h 2
  have ha : a 2 = 2 := by decide +kernel
  have hb : A267610 2 = 2 := by decide +kernel
  rw [ha, hb] at h2
  norm_num at h2
