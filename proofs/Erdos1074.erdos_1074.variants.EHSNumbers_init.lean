import FormalConjectures.ErdosProblems.«1074»

namespace OMA.E1074

open Nat Erdos1074

def P : ℕ → Prop := (· ∈ EHSNumbers)

-- m is not an EHS number when every prime factor of m! + 1 is 1 mod m.
lemma N (m q r a b : ℕ) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num)
    (h : m ! + 1 = q ^ a * r ^ b := by norm_num [Nat.factorial])
    (e : q % m = 1 % m := by norm_num) (f : r % m = 1 % m := by norm_num) : ¬P m := by
  rintro ⟨-, p, hp, hne, hd⟩
  apply hne
  rcases hp.dvd_mul.1 (h ▸ hd) with d | d <;>
    rw [(Nat.prime_dvd_prime_iff_eq hp (by assumption)).1 (hp.dvd_of_dvd_pow d)] <;>
    assumption

-- m is an EHS number, witnessed by the prime p.
lemma M (m p : ℕ) (hm : 1 ≤ m := by norm_num) (hp : p.Prime := by norm_num)
    (hne : p % m ≠ 1 % m := by norm_num) (hd : p ∣ m ! + 1 := by norm_num [Nat.factorial]) : P m :=
  ⟨hm, p, hp, hne, hd⟩

-- How many EHS numbers lie below 8, 9, 13, ..., 17.
lemma C [DecidablePred P] : let c := count P; c 8 = 0 ∧ c 9 = 1 ∧ c 13 = 2 ∧
    c 14 = 3 ∧ c 15 = 4 ∧ c 16 = 5 ∧ c 17 = 6 := by
  simp [count_succ, show ¬P 0 from fun h => absurd h.1 (by decide), N 1 2 2 1 0, N 2 3 3 1 0, N 3 7 7 1 0,
    N 4 5 5 2 0, N 5 11 11 2 0, N 6 7 103 1 1, N 7 71 71 2 0, M 8 61, M 9 71,
    N 10 11 329891 1 1, N 11 39916801 39916801 1 0, N 12 13 2834329 2 1,
    M 13 83, M 14 23, M 15 59, M 16 61]

-- m is the k-th EHS number (counting from 0).
lemma A [DecidablePred P] {k m} (h : P m) (e : count P m = k) : nth P k = m :=
  e ▸ nth_count h

end OMA.E1074

open Nat OMA.E1074 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  classical
  obtain ⟨a, b, c, d, e, f, g⟩ := C
  change nth P '' _ = _
  rw [show Set.Icc 0 6 = {0, 1, 2, 3, 4, 5, 6} by ext; simp; omega]
  simp [Set.image_insert_eq, A (M 8 61) a, A (M 9 71) b, A (M 13 83) c, A (M 14 23) d,
    A (M 15 59) e, A (M 16 61) f, A (M 17 661) g]
