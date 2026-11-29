import OMAStatements.S_mse_3834247
import Mathlib

-- Problem mse-3834247: a composite n > 1 with phi(n) | n - 1 is odd, squarefree, coprime to phi(n), and has
-- no two prime factors p, q with p | q - 1.
-- Upstream: statements/mse-3834247.lean (declaration OMA.S_mse_3834247.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Key fact: no prime p divides both n and phi(n), since then p | n - 1 and p | n, so p | 1.
--  * n is odd: an even composite n is > 2, so phi(n) is even, and 2 would divide n and phi(n).
--  * n is squarefree: if p^2 | n then phi(p^2) = p (p - 1) divides phi(n), so p | phi(n).
--  * gcd(n, phi(n)) = 1: a common prime factor contradicts the key fact.
--  * if q | n is prime then phi(q) = q - 1 divides phi(n), so a prime p | n with p | q - 1 divides phi(n).

theorem OMA.solution : type_of% @OMA.S_mse_3834247.main := by
  intro n hn hnp hdvd
  have key : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n.totient → False := by
    intro p hp hpn hpt
    have h1 : p ∣ n - 1 := hpt.trans hdvd
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by
      rw [show n - 1 + 1 = n by omega]
      exact hpn)
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have h2 : 2 < n := by
      by_contra hle
      have h3 : n = 2 := by omega
      exact hnp (h3 ▸ Nat.prime_two)
    exact key 2 Nat.prime_two hodd.two_dvd (Nat.totient_even h2).two_dvd
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h1 : (p * p).totient ∣ n.totient := Nat.totient_dvd_of_dvd hpp
    have h2 : p ∣ (p * p).totient := by
      rw [← pow_two, Nat.totient_prime_pow hp (by norm_num)]
      exact dvd_mul_of_dvd_left (by norm_num) _
    exact key p hp (dvd_trans (dvd_mul_right p p) hpp) (h2.trans h1)
  · by_contra hc
    obtain ⟨p, hp, hpn, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact key p hp hpn hpt
  · intro p q hp hq hpn hqn hpq
    have h1 : q.totient ∣ n.totient := Nat.totient_dvd_of_dvd hqn
    rw [Nat.totient_prime hq] at h1
    exact key p hp hpn (hpq.trans h1)
