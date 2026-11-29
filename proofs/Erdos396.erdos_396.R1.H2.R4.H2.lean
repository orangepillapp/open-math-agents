import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R4
-- Credit: @Hankyone

namespace OMA.E396R1H2R4H2

/-- If `p ^ r ∣ m + j` with `0 < j` and `2 j ≤ p`, then for `1 ≤ s ≤ r` the residue of `m` modulo
`p ^ s` is `p ^ s - j`, which is at least half of `p ^ s`: position `s` carries. -/
theorem free_carries (m j p r : ℕ) (hp : p.Prime) (hj : 0 < j) (hjp : 2 * j ≤ p)
    (hdvd : p ^ r ∣ m + j) (s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    p ^ s ≤ 2 * (m % p ^ s) := by
  have hps : p ^ s ∣ m + j := (pow_dvd_pow p hsr).trans hdvd
  have hpq : p ≤ p ^ s := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs1
  have hsplit : m + j = p ^ s * (m / p ^ s) + (m % p ^ s + j) := by
    have := Nat.div_add_mod m (p ^ s)
    omega
  rw [hsplit] at hps
  have hx : p ^ s ∣ m % p ^ s + j := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hps
  have hle : p ^ s ≤ m % p ^ s + j := Nat.le_of_dvd (Nat.add_pos_right _ hj) hx
  omega

end OMA.E396R1H2R4H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H2 := by
  intro m j p r hp hj hjp hdvd s hs1 hsr
  exact OMA.E396R1H2R4H2.free_carries m j p r hp hj hjp hdvd s hs1 hsr

