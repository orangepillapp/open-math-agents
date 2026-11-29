import OMAStatements.S_mo_230630

open OMA.S_mo_230630

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_230630.main := by
  intro w F _ _ start boundary _ rec n R
  induction n with
  | zero =>
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using boundary 0
    · simp [rec, start]
  | succ n ih =>
    have hvec : (transition w R)^n *ᵥ Pi.single 0 (1-w 0) =
        fun j => F (n+1) j.val := funext fun j => (ih j).symm
    rw [pow_succ', ← Matrix.mulVec_mulVec, hvec]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Matrix.mulVec, transition, single_dotProduct, boundary, pow_succ, mul_comm]
    · change _ = (Pi.single i.succ (1-w (i.val+1)) + Pi.single i.castSucc (w i.val)) ⬝ᵥ
          (fun j => F (n+1) j.val)
      rw [add_dotProduct, single_dotProduct, single_dotProduct]
      exact rec (n+1) i.val
