import OMAStatements.S_oeis_a288473
import Mathlib

-- Problem: A288473: 1-limiting word of the mapping 00->0101, 1->011, starting with 00.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The conjecture of A288473 is the length conjecture of A288476 (same mapping, same starting
word, same recurrence). The proof is reused from the merged proof proofs/oeis-a288476.lean on
main, up to renaming: the iterates are concatenations of the blocks 00, 01, 1, whose counts obey
a linear recurrence, which gives the recurrence of A288476 for the lengths. -/

open OMA.S_oeis_a288473

/-- The scan consumes one of these three input blocks. -/
private inductive Block where
  | zeroZero
  | zeroOne
  | one
  deriving DecidableEq

private def letters : Block → List Bool
  | .zeroZero => [false,false]
  | .zeroOne => [false,true]
  | .one => [true]

private def replaceBlock : Block → List Block
  | .zeroZero => [.zeroOne,.zeroOne]
  | .zeroOne => [.zeroZero,.one,.one]
  | .one => [.zeroOne,.one]

private def encode (bs : List Block) : List Bool := bs.flatMap letters
private def advance (bs : List Block) : List Block := bs.flatMap replaceBlock

private theorem step_blocks (bs : List Block) :
    step (encode bs) = encode (advance bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;>
      simp only [encode,advance,List.flatMap_cons,letters,replaceBlock,List.cons_append,
        List.nil_append,step] at ih ⊢ <;>
      rw [ih]

private def blocks : ℕ → List Block
  | 0 => [.zeroZero]
  | n+1 => advance (blocks n)

private theorem word_blocks (n : ℕ) : word n = encode (blocks n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,blocks,ih,step_blocks]

private def tally (target : Block) : List Block → ℤ
  | [] => 0
  | b::bs => (if b=target then 1 else 0) + tally target bs

private def c0 (bs : List Block) : ℤ := tally .zeroZero bs
private def c1 (bs : List Block) : ℤ := tally .zeroOne bs
private def c2 (bs : List Block) : ℤ := tally .one bs

private theorem advance_cons (b : Block) (bs : List Block) :
    advance (b::bs) = replaceBlock b ++ advance bs := rfl

private theorem counts (bs : List Block) :
    c0 (advance bs) = c1 bs ∧
    c1 (advance bs) = 2*c0 bs+c2 bs ∧
    c2 (advance bs) = 2*c1 bs+c2 bs := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    simp only [c0,c1,c2] at ih
    cases b <;> simp [c0,c1,c2,advance_cons,replaceBlock,tally] <;> omega

private theorem enc_length (bs : List Block) :
    ((encode bs).length : ℤ) = 2*c0 bs + 2*c1 bs + c2 bs := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    have hsplit : (encode (b::bs)).length = (letters b).length + (encode bs).length := by
      change (letters b ++ encode bs).length = _
      rw [List.length_append]
    rw [hsplit,Nat.cast_add,ih]
    cases b <;> simp [letters,c0,c1,c2,tally] <;> omega

private theorem length_recurrence (n : ℕ) :
    ((word (n+3)).length : ℤ) =
      ((word (n+2)).length : ℤ) + 4*((word (n+1)).length : ℤ) - 2*((word n).length : ℤ) := by
  have h0 := counts (blocks n)
  have h1 := counts (blocks (n+1))
  have h2 := counts (blocks (n+2))
  change c0 (blocks (n+1)) = _ ∧ c1 (blocks (n+1)) = _ ∧ c2 (blocks (n+1)) = _ at h0
  change c0 (blocks (n+2)) = _ ∧ c1 (blocks (n+2)) = _ ∧ c2 (blocks (n+2)) = _ at h1
  change c0 (blocks (n+3)) = _ ∧ c1 (blocks (n+3)) = _ ∧ c2 (blocks (n+3)) = _ at h2
  simp only [word_blocks,enc_length]
  linarith only [h0.1,h0.2.1,h0.2.2,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a288473.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> decide +kernel
    · obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
      rw [show A288476 (j+3) = A288476 (j+2) + 4 * A288476 (j+1) - 2 * A288476 j from rfl,
        length_recurrence,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]