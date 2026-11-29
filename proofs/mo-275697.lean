import OMAStatements.S_mo_275697

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_275697.main := by
  intro n Y U x l _ _ hl hY
  dsimp only
  let D := diagonal (fun i => Real.sqrt (l i))
  let E := diagonal x
  have hD : D * D = diagonal l := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hl i).le
  have hX : Y.hadamard (fun i j => x i * x j) = E * Y * E := by
    ext i j
    change Y i j * (x i * x j) = (diagonal x * Y * diagonal x) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hG : (E * U * D) * (E * U * D).transpose = E * Y * E := by
    simp only [Matrix.transpose_mul, show D.transpose = D from diagonal_transpose _,
      show E.transpose = E from diagonal_transpose _]
    rw [hY, ← hD]
    simp only [Matrix.mul_assoc]
  rw [hX, ← hG]
  constructor
  · exact Matrix.charpoly_mul_comm _ _
  · intro V W s _ hW _ hC
    change E * U * D = _ at hC
    rw [hC]
    have hs : diagonal s * diagonal s = diagonal (fun i => (s i)^2) := by
      simp [Matrix.diagonal_mul_diagonal, pow_two]
    rw [← hs]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.transpose, hW, Matrix.one_mul]
