import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1
import Mathlib

/-! A localized four-terminal bound for unitary-perfect numbers.
The weighted forest argument is from DPS0340, merged PR 43665.
The balance identity is from adammcarter, merged reduction on H4. -/


/-! A rational path-weight certificate for the four-leaf case. -/
namespace FourLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_step one_add_le_B)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def cost (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
def states : Finset ℕ := {5,7,11,13,17,19,23,37,43,67,73,101,103,137,257,401,547,617,823,1009,1021,1093,1459,2017,2467,2917,3083,4111,4933,4937,8167,8221,8821,9623,12101,13633,16333}
def table (p : ℕ) : ℚ :=
  if p=5 then 126132861/100000000 else
  if p=7 then 121331727/100000000 else
  if p=11 then 1736331/1562500 else
  if p=13 then 108331899/100000000 else
  if p=17 then 107349483/100000000 else
  if p=19 then 54657573/50000000 else
  if p=23 then 52601353/50000000 else
  if p=37 then 5206853/5000000 else
  if p=43 then 102706609/100000000 else
  if p=67 then 50868219/50000000 else
  if p=73 then 101470677/100000000 else
  if p=101 then 101140651/100000000 else
  if p=103 then 6324321/6250000 else
  if p=137 then 25252461/25000000 else
  if p=257 then 25106663/25000000 else
  if p=401 then 25065661/25000000 else
  if p=547 then 100283231/100000000 else
  if p=617 then 100225609/100000000 else
  if p=823 then 100145693/100000000 else
  if p=1009 then 100158893/100000000 else
  if p=1021 then 20023647/20000000 else
  if p=1093 then 50050283/50000000 else
  if p=1459 then 25026269/25000000 else
  if p=2017 then 6253739/6250000 else
  if p=2467 then 50031847/50000000 else
  if p=2917 then 100036557/100000000 else
  if p=3083 then 25009729/25000000 else
  if p=4111 then 50019243/50000000 else
  if p=4933 then 20004633/20000000 else
  if p=4937 then 6251519/6250000 else
  if p=8167 then 100020367/100000000 else
  if p=8221 then 100014163/100000000 else
  if p=8821 then 12501667/12500000 else
  if p=9623 then 3125433/3125000 else
  if p=12101 then 12501283/12500000 else
  if p=13633 then 20001867/20000000 else
  if p=16333 then 100008123/100000000 else
  B p
def value (p : ℕ) : ℚ := if p∈states then table p else B p

def Cert (p K : ℕ) : Prop :=
  cost p ≤ value p ∧ value p ≤ B p ∧ 2 ≤ K ∧ cost p * B K ≤ value p ∧
    ∀ j : Fin (K/p+2), 2 ≤ j.val →
      cost p*value (p*j.val-1) ≤ value p ∨
        ∃ d : Fin 228, 2 ≤ d.val ∧ d.val < p*j.val-1 ∧ (p*j.val-1)%d.val=0
instance (p K : ℕ) : Decidable (Cert p K) := by unfold Cert; infer_instance
set_option maxRecDepth 4096 in
theorem cert_5 : Cert 5 23 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_7 : Cert 7 26 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_11 : Cert 11 75 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_13 : Cert 13 170 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_17 : Cert 17 117 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_19 : Cert 19 50 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_23 : Cert 23 200 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_37 : Cert 37 137 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_43 : Cert 43 470 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_67 : Cert 67 763 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_73 : Cert 73 1693 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_101 : Cert 101 1260 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_103 : Cert 103 888 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_137 : Cert 137 708 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_257 : Cert 257 5141 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_401 : Cert 401 14435 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_547 : Cert 547 1990 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_617 : Cert 617 3141 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_823 : Cert 823 8230 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1009 : Cert 1009 3345 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1021 : Cert 1021 9821 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1093 : Cert 1093 21859 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_1459 : Cert 1459 5472 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2017 : Cert 2017 19485 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2467 : Cert 2467 8635 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_2917 : Cert 2917 87484 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_3083 : Cert 3083 30825 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4111 : Cert 4111 14122 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4933 : Cert 4933 69041 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_4937 : Cert 4937 49359 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8167 : Cert 8167 24623 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8221 : Cert 8221 99988 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_8821 : Cert 8821 99978 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_9623 : Cert 9623 57722 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_12101 : Cert 12101 99965 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_13633 : Cert 13633 99989 := by decide +kernel
set_option maxRecDepth 4096 in
theorem cert_16333 : Cert 16333 99968 := by decide +kernel

set_option maxRecDepth 4096 in
theorem certified {p : ℕ} (hp : p∈states) : ∃ K, Cert p K := by
  simp only [states,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,cert_5⟩
  · exact ⟨_,cert_7⟩
  · exact ⟨_,cert_11⟩
  · exact ⟨_,cert_13⟩
  · exact ⟨_,cert_17⟩
  · exact ⟨_,cert_19⟩
  · exact ⟨_,cert_23⟩
  · exact ⟨_,cert_37⟩
  · exact ⟨_,cert_43⟩
  · exact ⟨_,cert_67⟩
  · exact ⟨_,cert_73⟩
  · exact ⟨_,cert_101⟩
  · exact ⟨_,cert_103⟩
  · exact ⟨_,cert_137⟩
  · exact ⟨_,cert_257⟩
  · exact ⟨_,cert_401⟩
  · exact ⟨_,cert_547⟩
  · exact ⟨_,cert_617⟩
  · exact ⟨_,cert_823⟩
  · exact ⟨_,cert_1009⟩
  · exact ⟨_,cert_1021⟩
  · exact ⟨_,cert_1093⟩
  · exact ⟨_,cert_1459⟩
  · exact ⟨_,cert_2017⟩
  · exact ⟨_,cert_2467⟩
  · exact ⟨_,cert_2917⟩
  · exact ⟨_,cert_3083⟩
  · exact ⟨_,cert_4111⟩
  · exact ⟨_,cert_4933⟩
  · exact ⟨_,cert_4937⟩
  · exact ⟨_,cert_8167⟩
  · exact ⟨_,cert_8221⟩
  · exact ⟨_,cert_8821⟩
  · exact ⟨_,cert_9623⟩
  · exact ⟨_,cert_12101⟩
  · exact ⟨_,cert_13633⟩
  · exact ⟨_,cert_16333⟩

theorem cost_le {p : ℕ} (hp : 0<p) : cost p ≤ 1+1/(p:ℚ) := by
  have pos : (0:ℚ) < p := by exact_mod_cast hp
  unfold cost
  field_simp
  nlinarith only [pos]

theorem value_bounds {p : ℕ} (hp : 2≤p) : cost p ≤ value p ∧ value p ≤ B p := by
  by_cases h : p∈states
  · obtain ⟨K,hh⟩ := certified h
    exact ⟨hh.1,hh.2.1⟩
  · simp only [value,if_neg h]
    exact ⟨(cost_le (by omega)).trans (one_add_le_B hp),le_rfl⟩

theorem value_step {c p : ℕ} (hc : 5≤c) (hp : p.Prime) (h : 2*c≤p+1) (dv : c∣p+1) :
    cost c * value p ≤ value c := by
  have hpos : 0≤cost c := by unfold cost; positivity
  have up := (value_bounds hp.two_le).2
  by_cases mem : c∈states
  · obtain ⟨K,hK⟩ := certified mem
    by_cases big : K≤p
    · exact (mul_le_mul_of_nonneg_left (up.trans (B_anti hK.2.2.1 big)) hpos).trans hK.2.2.2.1
    · obtain ⟨j,eq⟩ := dv
      have hj : 2≤j := by by_contra! hn; interval_cases j <;> simp_all <;> omega
      have jK : j < K/c+2 := by
        have e : c*j ≤ K := by omega
        have := (Nat.le_div_iff_mul_le (show 0<c by omega)).mpr (show j*c≤K by rwa [Nat.mul_comm])
        omega
      have e : c*j-1=p := by omega
      obtain hw | ⟨d,hd,hlt,hm⟩ := hK.2.2.2.2 ⟨j,jK⟩ hj
      · simpa only [e] using hw
      · simp only [e] at hlt hm
        obtain he | he := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
        all_goals omega
  · rw [show value c = B c from if_neg mem]
    have nonneg : 0≤value p := (show 0≤cost p by unfold cost; positivity).trans (value_bounds hp.two_le).1
    exact (mul_le_mul (cost_le (by omega)) up nonneg (show 0 ≤ 1+1/(c:ℚ) by positivity)).trans (B_step (by omega) h)

end FourLeaves

namespace FourSquare
open Finset

def block (j : ℕ) : ℚ :=
  ∏ p ∈ (Ico (5+50*j) (5+50*(j+1))).filter Nat.Prime, (1+1/(p:ℚ)^2)
theorem part_0 : block 0 ≤ 1090422477/1000000000 := by decide +kernel
theorem part_1 : block 1 ≤ 1001896629/1000000000 := by decide +kernel
theorem part_2 : block 2 ≤ 1000564176/1000000000 := by decide +kernel
theorem part_3 : block 3 ≤ 1000314532/1000000000 := by decide +kernel
theorem part_4 : block 4 ≤ 1000150073/1000000000 := by decide +kernel
theorem part_5 : block 5 ≤ 1000106871/1000000000 := by decide +kernel
theorem part_6 : block 6 ≤ 1000083584/1000000000 := by decide +kernel
theorem part_7 : block 7 ≤ 1000055324/1000000000 := by decide +kernel
theorem part_8 : block 8 ≤ 1000043279/1000000000 := by decide +kernel
theorem part_9 : block 9 ≤ 1000039436/1000000000 := by decide +kernel
theorem part_10 : block 10 ≤ 1000017959/1000000000 := by decide +kernel
theorem part_11 : block 11 ≤ 1000026840/1000000000 := by decide +kernel
theorem part_12 : block 12 ≤ 1000022711/1000000000 := by decide +kernel
theorem part_13 : block 13 ≤ 1000015255/1000000000 := by decide +kernel
theorem part_14 : block 14 ≤ 1000013093/1000000000 := by decide +kernel
theorem part_15 : block 15 ≤ 1000010026/1000000000 := by decide +kernel
theorem part_16 : block 16 ≤ 1000011721/1000000000 := by decide +kernel
theorem part_17 : block 17 ≤ 1000009202/1000000000 := by decide +kernel
theorem part_18 : block 18 ≤ 1000009248/1000000000 := by decide +kernel
theorem part_19 : block 19 ≤ 1000006237/1000000000 := by decide +kernel

def blockBound (j : ℕ) : ℚ :=
  match j with
  | 0 => 1090422477/1000000000
  | 1 => 1001896629/1000000000
  | 2 => 1000564176/1000000000
  | 3 => 1000314532/1000000000
  | 4 => 1000150073/1000000000
  | 5 => 1000106871/1000000000
  | 6 => 1000083584/1000000000
  | 7 => 1000055324/1000000000
  | 8 => 1000043279/1000000000
  | 9 => 1000039436/1000000000
  | 10 => 1000017959/1000000000
  | 11 => 1000026840/1000000000
  | 12 => 1000022711/1000000000
  | 13 => 1000015255/1000000000
  | 14 => 1000013093/1000000000
  | 15 => 1000010026/1000000000
  | 16 => 1000011721/1000000000
  | 17 => 1000009202/1000000000
  | 18 => 1000009248/1000000000
  | 19 => 1000006237/1000000000
  | _ => 1

theorem part_bound {j : ℕ} (h : j<20) : block j ≤ blockBound j := by
  interval_cases j
  · exact part_0
  · exact part_1
  · exact part_2
  · exact part_3
  · exact part_4
  · exact part_5
  · exact part_6
  · exact part_7
  · exact part_8
  · exact part_9
  · exact part_10
  · exact part_11
  · exact part_12
  · exact part_13
  · exact part_14
  · exact part_15
  · exact part_16
  · exact part_17
  · exact part_18
  · exact part_19

def squareUpper : ℚ := ∏ j ∈ range 20, blockBound j
theorem end_7 : (1+1/(2:ℚ)^14)*(1+1/(3:ℚ)^7)*(1996/1995)*squareUpper*(126132861/100000000)*(121331727/100000000)*(1736331/1562500)*(107349483/100000000) < 2 := by decide +kernel
theorem end_6 : (1+1/(2:ℚ)^14)*(1+1/(3:ℚ)^6)*(1996/1995)*squareUpper*(15/13)*(121331727/100000000)*(1736331/1562500)*(107349483/100000000) < 2 := by decide +kernel
end FourSquare

namespace PrimeChainWidth

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

-- The weight identity and the next two inequalities are from the merged
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1 by adammcarter.
theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key

theorem factor_le_one {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) := by
  have h1 : (q : ℚ) ≤ (q : ℚ) ^ e := by
    have : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    exact_mod_cast this
  have h0 : (0 : ℚ) < q := by exact_mod_cast hq
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem factor_le_two {q e : ℕ} (hq : 1 ≤ q) (he : 2 ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ 2 := by
  have h1 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ e := by
    have : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ 2 := pow_pos (by exact_mod_cast hq) 2
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem odd_square_step {x : ℚ} (hx : 5 ≤ x) :
    (1 + 1 / x ^ 2) * (1 + 1 / (2 * (x + 2) - 3)) ≤ 1 + 1 / (2 * x - 3) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < 2 * (x + 2) - 3 := by linarith
  have h2 : 0 < 2 * x - 3 := by linarith
  have frac {u : ℚ} (hu : 0 < u) : 1 + 1/u = (u+1)/u := by rw [add_div, div_self hu.ne']
  rw [frac (sq_pos_of_pos h0), frac h1, frac h2, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (sq_pos_of_pos h0) h1) h2]
  nlinarith

theorem odd_square_tail (T : Finset ℕ) : ∀ A : ℕ, 5 ≤ A →
    (∀ u ∈ T, u % 2 = 1 ∧ A ≤ u) →
    ∏ u ∈ T, (1 + 1 / (u : ℚ)^2) ≤ 1 + 1 / (2 * (A : ℚ) - 3) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro A hA _
    simp only [Finset.prod_empty, le_add_iff_nonneg_right]
    have ha : (5 : ℚ) ≤ A := by exact_mod_cast hA
    exact div_nonneg (by norm_num) (by linarith)
  | insert a s hmin ih =>
    intro A hA hall
    have ha := hall a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => (lt_irrefl a) (hmin _ h)
    have htail := ih (a+2) (by omega) (fun u hu => by
      obtain ⟨hodd, _⟩ := hall u (Finset.mem_insert_of_mem hu)
      have := hmin u hu
      exact ⟨hodd, by omega⟩)
    have haA : (A : ℚ) ≤ a := by exact_mod_cast ha.2
    have hAq : (5 : ℚ) ≤ A := by exact_mod_cast hA
    push_cast at htail
    have hrec : 1 / (2 * (a : ℚ) - 3) ≤ 1 / (2 * (A : ℚ) - 3) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [Finset.prod_insert has]
    exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans
      ((odd_square_step (by linarith : 5 ≤ (a : ℚ))).trans
        (by linarith))


end PrimeChainWidth

-- Weighted forest inequality from merged reduction 43665 by DPS0340.
namespace FourLeaves
theorem path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL


end FourLeaves

namespace CoreBoundary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
theorem shift_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ((insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2)) ⊆
      S ∪ P.filter (fun c => ∀ p ∈ P, ¬c ∣ p+1) := by
  classical
  intro P c hc
  obtain ⟨r,hr,hd⟩ := mem_biUnion.mp hc
  obtain ⟨hc2,hcf⟩ := mem_erase.mp hd
  obtain ⟨pc,dvdshift,_⟩ := Nat.mem_primeFactors.mp hcf
  have rpf : r ∈ n.primeFactors := by
    rcases mem_insert.mp hr with rfl | hr'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    · have rp := (hS r).mp hr'
      exact Nat.mem_primeFactors.mpr ⟨rp.1,(dvd_pow_self r (by decide : 2 ≠ 0)).trans rp.2.2,hn.2.ne'⟩
  rw [add_comm] at dvdshift
  have hcn := dvd_of_dvd_two_mul (cop2 pc hc2) (dvd_two_mul_of_src hn rpf dvdshift)
  by_cases hrpt : c ∈ S
  · exact mem_union_left _ hrpt
  apply mem_union_right
  have hcP : c ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨hc2,Nat.mem_primeFactors.mpr ⟨pc,hcn,hn.2.ne'⟩⟩,hrpt⟩
  refine mem_filter.mpr ⟨hcP,?_⟩
  intro p hp hit
  obtain ⟨hpf,hpS⟩ := mem_filter.mp hp
  obtain ⟨hp2,hpn⟩ := mem_erase.mp hpf
  have pp := Nat.prime_of_mem_primeFactors hpn
  have ep := fact_pos hpn
  have en : ¬2 ≤ n.factorization p := fun h => hpS ((hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have div : c ∣ 1+p^n.factorization p := by rwa [show n.factorization p=1 by omega,pow_one,add_comm]
  have ne : r ≠ p := by
    rintro rfl
    exact (mem_insert.mp hr).elim hp2 hpS
  have sq := two_src hn rpf hpn ne dvdshift div
  exact hrpt ((hS c).mpr ⟨pc,hc2,(pc.pow_dvd_iff_le_factorization hn.2.ne').mpr (le_fact_of_sq hn.2.ne' pc hc2 sq)⟩)


end CoreBoundary


namespace FourLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def adjusted (six : Bool) (p : ℕ) : ℚ :=
  if six && (p == 5) then cost 5 else value p

def firstRank (six : Bool) : ℚ := if six then 15/13 else 126132861/100000000
def secondRank : ℚ := 121331727/100000000
def thirdRank : ℚ := 1736331/1562500
def fourthRank : ℚ := 107349483/100000000

theorem adjusted_basic (six : Bool) {p : ℕ} (hp : 5 ≤ p) :
    cost p ≤ adjusted six p ∧ adjusted six p ≤ value p := by
  by_cases e : p=5
  · subst p; cases six <;> simpa [adjusted] using (show cost 5 ≤ value 5 from (value_bounds (by decide +kernel)).1)
  · simp [adjusted,e,(value_bounds (p:=p) (by omega)).1]

theorem adjusted_edge (six : Bool) {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime)
    (grow : 2*c ≤ p+1) (hd : c ∣ p+1) (hn : six=true → c ≠ 5) :
    cost c * adjusted six p ≤ adjusted six c := by
  have le := (mul_le_mul_of_nonneg_left (adjusted_basic six (p:=p) (by omega)).2
      (show 0 ≤ cost c by unfold cost; positivity)).trans (value_step hc hp grow hd)
  cases six <;> simp_all [adjusted]

theorem ordinary_rank (six : Bool) {p : ℕ} (pr : p.Prime) (low : 5 ≤ p)
    (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) (h19 : p ≠ 19) :
    adjusted six p ≤ fourthRank := by
  refine (adjusted_basic six low).2.trans ?_
  by_cases big : 29 ≤ p
  · have cap := (value_bounds pr.two_le).2.trans (B_anti (by decide +kernel : 2 ≤ 29) big)
    exact cap.trans (by decide +kernel)
  · have possible : p=17 ∨ p=23 := by
      have upper : p ≤ 28 := by omega
      interval_cases p <;> norm_num at *
    rcases possible with rfl | rfl <;> decide +kernel


theorem ranked_product (T : Finset ℕ) (six : Bool) (width : T.card ≤ 4)
    (info : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (a : 5 ∈ T → 19 ∉ T) (b : 7 ∈ T → 13 ∉ T) :
    T.prod (adjusted six) ≤ firstRank six*secondRank*thirdRank*fourthRank := by
  classical
  let u : ℕ := if 5 ∈ T then 5 else 19
  let v : ℕ := if 7 ∈ T then 7 else 13
  have hu (p : ℕ) (hp : p ∈ T) : p=u ↔ p=5 ∨ p=19 := by
    by_cases h : 5 ∈ T
    · simp only [u,if_pos h]
      exact ⟨Or.inl,fun e => e.resolve_right (fun eq => a h (eq ▸ hp))⟩
    · simp only [u,if_neg h]
      exact ⟨Or.inr,fun e => e.resolve_left (fun eq => h (eq ▸ hp))⟩
  have hv (p : ℕ) (hp : p ∈ T) : p=v ↔ p=7 ∨ p=13 := by
    by_cases h : 7 ∈ T
    · simp only [v,if_pos h]
      exact ⟨Or.inl,fun e => e.resolve_right (fun eq => b h (eq ▸ hp))⟩
    · simp only [v,if_neg h]
      exact ⟨Or.inr,fun e => e.resolve_left (fun eq => h (eq ▸ hp))⟩
  let r := fourthRank
  have r1 : 1 ≤ r := by decide +kernel
  have r0 : 0 < r := lt_of_lt_of_le zero_lt_one r1
  have f1 : r ≤ firstRank six := by cases six <;> decide +kernel
  have f2 : r ≤ secondRank := by decide +kernel
  have f3 : r ≤ thirdRank := by decide +kernel
  have one (t : ℚ) (h : r ≤ t) : 1 ≤ t/r := (one_le_div r0).mpr h
  have spike (i : ℕ) (t : ℚ) (h : r ≤ t) :
      (∏ p ∈ T, if p=i then t/r else 1) ≤ t/r := by
    by_cases mem : i ∈ T
    · rw [← mul_prod_erase T _ mem]
      have eq : (∏ p ∈ T.erase i, if p=i then t/r else 1)=1 :=
        prod_eq_one fun p hp => if_neg (ne_of_mem_erase hp)
      simp [eq]
    · simpa [mem] using one t h
  have point (p : ℕ) (hp : p ∈ T) : adjusted six p ≤ r *
        (if p=u then firstRank six/r else 1) *
        (if p=v then secondRank/r else 1) *
        (if p=11 then thirdRank/r else 1) := by
    rw [if_congr (hu p hp) rfl rfl, if_congr (hv p hp) rfl rfl]
    dsimp only [r]
    by_cases h1 : p=5 ∨ p=19
    · rcases h1 with rfl | rfl <;> cases six <;> decide +kernel
    by_cases h2 : p=7 ∨ p=13
    · rcases h2 with rfl | rfl <;> cases six <;> decide +kernel
    by_cases h3 : p=11
    · subst p; cases six <;> decide +kernel
    simp only [if_neg h1,if_neg h2,if_neg h3,mul_one]
    exact ordinary_rank six (info p hp).1 (info p hp).2
      (fun e => h1 (Or.inl e)) (fun e => h2 (Or.inl e)) h3
      (fun e => h2 (Or.inr e)) (fun e => h1 (Or.inr e))
  have z (p : ℕ) (hp : p ∈ T) : 0 ≤ adjusted six p :=
    (show 0 ≤ cost p by unfold cost; positivity).trans (adjusted_basic six (info p hp).2).1
  have prod := prod_le_prod z point
  simp only [prod_mul_distrib,prod_const] at prod
  have nsp (i : ℕ) (t : ℚ) (h : r ≤ t) :
      0 ≤ ∏ p ∈ T, if p=i then t/r else 1 :=
    prod_nonneg fun p _ => by split <;> first | exact zero_le_one.trans (one t h) | norm_num
  have m1 := mul_le_mul (pow_le_pow_right₀ r1 width) (spike u _ f1) (nsp u _ f1) (pow_nonneg r0.le 4)
  have m2 := mul_le_mul m1 (spike v _ f2) (nsp v _ f2)
    (mul_nonneg (pow_nonneg r0.le 4) (zero_le_one.trans (one _ f1)))
  have m3 := mul_le_mul m2 (spike 11 _ f3) (nsp 11 _ f3)
    (mul_nonneg (mul_nonneg (pow_nonneg r0.le 4) (zero_le_one.trans (one _ f1))) (zero_le_one.trans (one _ f2)))
  exact (prod.trans m3).trans_eq (by dsimp [r]; field_simp [show fourthRank ≠ 0 from r0.ne'])

end FourLeaves


namespace FourSquare
open Finset

def sqCost (p : ℕ) : ℚ := 1+1/(p:ℚ)^2

theorem square_envelope {R : Finset ℕ} (info : ∀ p ∈ R, p.Prime ∧ 5 ≤ p) :
    R.prod sqCost ≤ (1996/1995)*squareUpper := by
  classical
  let small (j : ℕ) := R.filter (fun p => p<5+50*j)
  have pos (p : ℕ) : 1 ≤ sqCost p := le_add_of_nonneg_right (by positivity)
  have smaller : ∀ j, j ≤ 20 → (small j).prod sqCost ≤ ∏ i ∈ range j, blockBound i := by
    intro j
    induction j with
    | zero =>
      intro _
      have emp : small 0=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨mem,lo⟩ := mem_filter.mp hp
        have := (info p mem).2
        omega
      simp [emp]
    | succ j ih =>
      intro hj
      let D := (Ico (5+50*j) (5+50*(j+1))).filter Nat.Prime
      have sub : small (j+1) ⊆ small j ∪ D := by
        intro p hp
        obtain ⟨mem,lo⟩ := mem_filter.mp hp
        by_cases a : p<5+50*j
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,a⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lo⟩,(info p mem).1⟩)
      have dis : Disjoint (small j) D := disjoint_left.mpr fun p hp hd =>
        (not_lt_of_ge (mem_Ico.mp (mem_filter.mp hd).1).1) (mem_filter.mp hp).2
      have le := prod_le_prod_of_subset_of_one_le (f:=sqCost) sub
        (fun p _ => zero_le_one.trans (pos p)) (fun p _ _ => pos p)
      rw [prod_union dis] at le
      rw [prod_range_succ]
      refine le.trans (mul_le_mul (ih (by omega)) (part_bound (j:=j) (by omega))
        (prod_nonneg fun p _ => zero_le_one.trans (pos p)) ?_)
      exact (prod_nonneg fun p _ => zero_le_one.trans (pos p)).trans (ih (by omega))
  let S := small 20
  let T := R \ S
  have tail := PrimeChainWidth.odd_square_tail T 999 (by decide) (fun p hp => by
    obtain ⟨mem,exc⟩ := mem_sdiff.mp hp
    have ip := info p mem
    refine ⟨Nat.odd_iff.mp (ip.1.odd_of_ne_two (by omega)),?_⟩
    have : ¬p<5+50*20 := fun h => exc (mem_filter.mpr ⟨mem,h⟩)
    omega)
  change T.prod sqCost ≤ _ at tail
  norm_num at tail
  have eq : R=T ∪ S := (sdiff_union_of_subset (filter_subset _ _)).symm
  rw [eq, prod_union sdiff_disjoint]
  exact mul_le_mul tail (smaller 20 (by decide))
    (prod_nonneg fun p _ => zero_le_one.trans (pos p)) (by norm_num)

end FourSquare


namespace FourLeaves
open Finset

theorem forest {P : Finset ℕ} (six : Bool) (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (five : six=true → 5 ∈ P → ∀ p ∈ P, ¬5 ∣ p+1) :
    P.prod cost ≤ (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).prod (adjusted six) := by
  classical
  let g := fun p : ℕ => if h : ∃ c ∈ P,c ∣ p+1 then h.choose else 0
  have spec (p : ℕ) (hg : g p ∈ P) : g p ∣ p+1 := by
    by_cases he : ∃ c ∈ P,c ∣ p+1
    · simpa [g,he] using he.choose_spec.2
    · simp [g,he] at hg
      have := (hp 0 hg).2
      omega
  have grow {c p : ℕ} (hc : c ∈ P) (hp' : p ∈ P) (hd : c ∣ p+1) :
      2*c ≤ p+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (hp c hc).1 (by have := (hp c hc).2; omega) (hp p hp').1 (by have := (hp p hp').2; omega) hd
  have tEq : P.filter (fun p => g p ∉ P)=P.filter (fun p => ∀ c ∈ P,¬c ∣ p+1) := by
    ext p
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro hg c hc d
      have he : ∃ c ∈ P,c ∣ p+1 := ⟨c,hc,d⟩
      exact hg (by simpa [g,he] using he.choose_spec.1)
    · intro h hg
      exact h _ hg (spec p hg)
  rw [← tEq]
  apply path_bound_w g cost (adjusted six) P.card P rfl
  · intro p h; have : (0:ℚ)<p := by exact_mod_cast (hp p h).1.pos
    unfold cost; positivity
  · intro p h hg
    have := grow hg h (spec p hg)
    have := (hp _ hg).2
    omega
  · intro p h q hq hg eq
    exact unique _ hg p h q hq (spec p hg) (eq ▸ spec q (eq ▸ hg))
  · intro p h; exact (adjusted_basic six (hp p h).2).1
  · intro p h hg
    exact adjusted_edge six (hp _ hg).2 (hp p h).1 (grow hg h (spec p hg)) (spec p hg)
      (fun hs e => five hs (e ▸ hg) p h (e ▸ spec p hg))

theorem binom_tail (x : ℚ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x)^k * (1-(k:ℚ)*x) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h : (1+x)*(1-((k:ℚ)+1)*x) ≤ 1-(k:ℚ)*x := by
      nlinarith [mul_nonneg (show 0 ≤ (k:ℚ)+1 by positivity) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) k)).trans ih

theorem ranked_near {P : Finset ℕ} (six : Bool) (W : ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    L.card ≤ W → (L.filter (fun p => p ≤ 20000*(W+1)+1)).card ≤ 4 →
    L.prod (adjusted six) ≤ firstRank six*secondRank*thirdRank*fourthRank*(10000/9999) := by
  classical
  intro L hw hn
  let S := L.filter (fun p => p ≤ 20000*(W+1)+1)
  let T := L \ S
  have ssub : S ⊆ L := filter_subset _ _
  have tsub : T ⊆ L := sdiff_subset
  have lip (p : ℕ) (h : p ∈ L) := hp p (mem_filter.mp h).1
  have rank := ranked_product S six hn (fun p h => lip p (ssub h))
    (fun h5 h19 => (mem_filter.mp (ssub h19)).2 5 (mem_filter.mp (ssub h5)).1 (by decide))
    (fun h7 h13 => (mem_filter.mp (ssub h13)).2 7 (mem_filter.mp (ssub h7)).1 (by decide))
  let x : ℚ := 1/(10000*((W:ℚ)+1))
  have hx : 0<x := by dsimp [x]; positivity
  have lx : (W:ℚ)*x ≤ 1/10000 := by
    dsimp [x]
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have point (p : ℕ) (ht : p ∈ T) : adjusted six p ≤ 1+x := by
    obtain ⟨hl,hs⟩ := mem_sdiff.mp ht
    have large : 20000*(W+1)+1 < p := by
      by_contra! h
      exact hs (mem_filter.mpr ⟨hl,h⟩)
    have rlarge : 20000*((W:ℚ)+1)+1 ≤ p := by exact_mod_cast large.le
    have le := ((adjusted_basic six (lip p hl).2).2).trans (value_bounds (lip p hl).1.two_le).2
    refine le.trans ?_
    dsimp [B,x]
    have pp : 0<(p:ℚ)-1 := by linarith
    rw [div_le_iff₀ pp,add_mul,one_mul,one_div_mul_eq_div]
    have ht : (2:ℚ) ≤ ((p:ℚ)-1)/(10000*((W:ℚ)+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have le := prod_le_prod (fun p ht => (show 0 ≤ cost p by unfold cost; positivity).trans
      (adjusted_basic six (lip p (tsub ht)).2).1) point
  rw [prod_const] at le
  have kc := (card_le_card tsub).trans hw
  have pw := pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) kc
  have bin := binom_tail x hx.le W
  have small : (1+x)^W ≤ (10000/9999:ℚ) := by
    have hm := mul_le_mul_of_nonneg_left (show (9999/10000:ℚ) ≤ 1-(W:ℚ)*x by linarith) (pow_nonneg (by linarith : 0 ≤ 1+x) W)
    linarith
  have eq : L=S ∪ T := (union_sdiff_of_subset ssub).symm
  have dis : Disjoint S T := disjoint_left.mpr fun p hs ht => (mem_sdiff.mp ht).2 hs
  rw [eq,prod_union dis]
  exact mul_le_mul rank (le.trans (pw.trans small))
    (prod_nonneg fun p ht => (show 0 ≤ cost p by unfold cost; positivity).trans
      (adjusted_basic six (lip p (tsub ht)).2).1)
    (by cases six <;> decide +kernel)

end FourLeaves


namespace FourLeaves
open Finset FourSquare PrimeChainWidth

def cutoff (e : ℕ) : ℕ := if e=6 then 3 else if e=7 then 12 else 10

theorem weighted_balance {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : 3 ∈ S)
    (he3 : 6 ≤ n.factorization 3) (Wmax : ℕ) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    L.card ≤ Wmax → (L.filter (fun p => p ≤ 20000*(Wmax+1)+1)).card ≤ 4 →
      padicValNat 2 n ≤ cutoff (n.factorization 3) := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let R := T.filter (fun p => p ∈ S)
  let W (q : ℕ) := 1 + 1 / (q : ℚ)^n.factorization q
  let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
  change L.card ≤ Wmax → (L.filter _).card ≤ 4 → _
  intro hw hnear
  by_contra! hbig
  have htp : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ∈ n.primeFactors := by
    intro q hq
    have hpf := Finset.mem_of_mem_erase hq
    exact ⟨Nat.prime_of_mem_primeFactors hpf, Finset.ne_of_mem_erase hq, hpf⟩
  have hmin : ∀ q ∈ T, q ≠ 3 → 5 ≤ q := by
    intro q hq h3q
    obtain ⟨hprime, hne, _⟩ := htp q hq
    have := hprime.two_le
    have ho := hprime.eq_two_or_odd
    omega
  have hPmin : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    obtain ⟨ht, hns⟩ := Finset.mem_filter.mp hq
    exact hmin q ht (fun e => hns (e ▸ h3))

  let six : Bool := decide (n.factorization 3 = 6)
  have info (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p :=
    ⟨(htp p (mem_filter.mp hp).1).1,hPmin p hp⟩
  have five : six=true → 5 ∈ P → ∀ p ∈ P, ¬5 ∣ p+1 := by
    intro eq h5
    have e : n.factorization 3=6 := of_decide_eq_true eq
    have mem : 5 ∈ (insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2) :=
      mem_biUnion.mpr ⟨3,mem_insert_of_mem h3,mem_erase.mpr ⟨by decide,by rw [e]; decide +kernel⟩⟩
    rcases mem_union.mp (CoreBoundary.shift_support hn S hS mem) with h | h
    · exact False.elim ((mem_filter.mp h5).2 h)
    · exact (mem_filter.mp h).2
  have hchain := forest six info
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS) five
  have hterm := ranked_near six Wmax info hw hnear
  let A := firstRank six*secondRank*thirdRank*fourthRank*(10000/9999)
  have leaves : P.prod cost ≤ A := hchain.trans hterm
  have hPW : P.prod W ≤ P.prod sqCost * A := by
    have hle : P.prod W ≤ ∏ p ∈ P, sqCost p * cost p := by
      apply prod_le_prod (f:=W) (fun p _ => by dsimp [W]; positivity)
      intro p hp
      have pr := (info p hp).1
      have pos : 0 < (p:ℚ) := by exact_mod_cast pr.pos
      have eq : sqCost p * cost p = 1+1/(p:ℚ) := by
        unfold sqCost cost
        field_simp
      rw [eq]
      exact factor_le_one pr.one_lt.le
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (htp p (mem_filter.mp hp).1).2.2)
    rw [prod_mul_distrib] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left leaves (prod_nonneg fun p _ => by unfold sqCost; positivity))
  have h3pf := (hS 3).mp h3
  have h3R : 3 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3pf.2.2, hn.2.ne'⟩⟩, h3⟩
  let Q := R.erase 3
  have dis : Disjoint Q P := by
    apply Finset.disjoint_left.mpr
    intro p hq hl
    exact (Finset.mem_filter.mp hl).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
  have qinfo (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 5 ≤ p := by
    have h := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
    exact ⟨(htp p h).1,hmin p h (Finset.ne_of_mem_erase hp)⟩
  have uinfo (p : ℕ) (hp : p ∈ Q ∪ P) : p.Prime ∧ 5 ≤ p := by
    rcases Finset.mem_union.mp hp with h | h
    · exact qinfo p h
    · exact info p h
  have tail := square_envelope uinfo
  change (Q ∪ P).prod sqCost ≤ _ at tail
  rw [Finset.prod_union dis] at tail
  have hrest : Q.prod W ≤ Q.prod sqCost := by
    apply Finset.prod_le_prod (f:=W) (g:=sqCost) (fun p _ => by dsimp [W]; positivity)
    intro p hp
    have hh := (hS p).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    exact factor_le_two hh.1.one_lt.le ((hh.1.pow_dvd_iff_le_factorization hn.2.ne').mp hh.2.2)

  have wt (p b : ℕ) (hp : 1 ≤ (p:ℚ)) (hb : b ≤ n.factorization p) :
      W p ≤ 1+1/(p:ℚ)^b := by
    dsimp only [W]
    apply add_le_add_right
    exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hp) _) (pow_le_pow_right₀ hp hb)
  let seven : Bool := decide (n.factorization 3 = 7)
  let e3 : ℕ := if six then 6 else if seven then 7 else 8
  let a2 : ℕ := if six then 4 else if seven then 13 else 11
  have hthree : W 3 ≤ 1+1/(3:ℚ)^e3 := by
    apply wt _ _ (by norm_num)
    by_cases h6 : n.factorization 3=6 <;> by_cases h7 : n.factorization 3=7 <;> simp [e3,six,seven,h6,h7] <;> omega
  have htwo : W 2 ≤ 1+1/(2:ℚ)^a2 := by
    apply wt _ _ (by norm_num)
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
    by_cases h6 : n.factorization 3=6 <;> by_cases h7 : n.factorization 3=7 <;> simp [a2,six,seven,h6,h7,cutoff] at hbig ⊢ <;> omega
  have pos (s : Finset ℕ) : 0 ≤ s.prod sqCost := prod_nonneg fun p _ => by unfold sqCost; positivity
  have hRW : R.prod W ≤ (1+1/(3:ℚ)^e3)*Q.prod sqCost := by
    rw [← mul_prod_erase R W h3R]
    exact mul_le_mul hthree hrest (prod_nonneg (fun p _ => by dsimp [W]; positivity)) (by positivity)
  have bal := weight_eq hn
  change W 2 * ∏ q ∈ T, W q = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∈ S) W] at bal
  change W 2 * ((∏ p ∈ R, W p) * ∏ p ∈ P, W p) = 2 at bal
  have eachw (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have wp (s : Finset ℕ) : 0 ≤ s.prod W := Finset.prod_nonneg (f:=W) (s:=s) (fun p _ => eachw p)

  have bound := mul_le_mul htwo (mul_le_mul hRW hPW (wp P) (mul_nonneg (by positivity) (pos Q)))
    (mul_nonneg (wp R) (wp P)) (by positivity)
  rw [bal] at bound
  have Apos : 0 ≤ A := by dsimp [A]; cases six <;> decide +kernel
  have final : (2:ℚ) ≤ (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*((1996/1995)*squareUpper)*A := by
    refine bound.trans ?_
    calc _ = (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*(Q.prod sqCost*P.prod sqCost)*A := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tail (by positivity)) Apos
  have impossible : (1+1/(2:ℚ)^a2)*(1+1/(3:ℚ)^e3)*((1996/1995)*squareUpper)*A < 2 := by
    dsimp only [A,e3,a2]
    cases six <;> cases seven <;> decide +kernel
  exact (not_lt_of_ge final) impossible

theorem width_four {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : 3 ∈ S)
    (he3 : 6 ≤ n.factorization 3) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card ≤ 4 → padicValNat 2 n ≤ 13 := by
  intro P h
  exact (weighted_balance hn hS h3 he3 4 h ((card_filter_le ..).trans h)).trans (by unfold cutoff; split_ifs <;> decide)

end FourLeaves


/-! A lower bound for the binary exponent from the powers of two in component shifts. -/
namespace FourBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)
open PrimeChainWidth (weight_eq factor_le_two)

def scale : ℚ := 26/25
def exceptional : Finset ℕ := {5,7,11,13,17}
def bonus (p : ℕ) : ℚ :=
  if p=5 then 15/13 else if p=7 then 15625/15379 else if p=11 then 1875/1859
  else if p=13 then 175/169 else if p=17 then 225/221 else 1

def slots (p e : ℕ) : ℕ := if e=1 then
    (if p=7 then 3 else if p=11 then 2 else if p=19 then 2 else if p=23 then 3 else 1)
  else 1

theorem slots_pos (p e : ℕ) : 0 < slots p e := by unfold slots; split_ifs <;> decide
theorem bonus_one (p : ℕ) : 1 ≤ bonus p := by unfold bonus; split_ifs <;> norm_num

theorem slots_divide {p e : ℕ} (odd : Odd p) : 2^slots p e ∣ 1+p^e := by
  have base : 2 ∣ 1+p^e := by rw [add_comm,← even_iff_two_dvd]; exact odd.pow.add_one
  unfold slots
  split_ifs with a b c d f
  all_goals first | subst p; subst e; decide | simpa using base

theorem individual {p e : ℕ} (pr : p.Prime) (lo : 5 ≤ p) (ep : 0 < e) :
    1+1/(p:ℚ)^e ≤ scale^(slots p e)*bonus p := by
  have s1 : 1 ≤ scale := by norm_num [scale]
  have tail : scale ≤ scale^(slots p e)*bonus p := by
    have le := pow_le_pow_right₀ s1 (show 1 ≤ slots p e from slots_pos ..)
    rw [pow_one] at le
    exact le.trans (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans s1) _) (bonus_one p))
  by_cases a : e=1
  · subst e
    by_cases large : 25 ≤ p
    · refine le_trans ?_ tail
      have pp : (25:ℚ) ≤ p := by exact_mod_cast large
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25) pp
      norm_num [scale] at h ⊢
      linarith
    · have h : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
        have high : p ≤ 24 := by omega
        interval_cases p <;> norm_num at *
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · refine (factor_le_two (by omega : 1 ≤ p) (by omega : 2 ≤ e)).trans (le_trans ?_ tail)
    have low : (5:ℚ) ≤ p := by exact_mod_cast lo
    have d := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25) (show (25:ℚ) ≤ (p:ℚ)^2 by nlinarith)
    unfold scale
    linarith

theorem bonuses (R : Finset ℕ) : R.prod bonus ≤ exceptional.prod bonus := by
  have eq : (R∩exceptional).prod bonus=R.prod bonus := by
    apply prod_subset inter_subset_left
    intro p hp ho
    have miss : p ∉ exceptional := fun h => ho (mem_inter.mpr ⟨hp,h⟩)
    simp only [exceptional,mem_insert,mem_singleton,not_or] at miss
    simp [bonus,miss.1,miss.2.1,miss.2.2.1,miss.2.2.2.1,miss.2.2.2.2]
  rw [← eq]
  exact prod_le_prod_of_subset_of_one_le (f:=bonus) inter_subset_right
    (fun p _ => zero_le_one.trans (bonus_one p)) (fun p _ _ => bonus_one p)

theorem small_endpoints {a : ℕ} (lo : 1 ≤ a) (hi : a ≤ 12) :
    (1+1/(2:ℚ)^a)*(1+1/(3:ℚ)^6)*(scale^a*exceptional.prod bonus)<2 := by
  interval_cases a <;> decide +kernel

theorem binary_lower {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (et : 6 ≤ n.factorization 3) :
    13 ≤ padicValNat 2 n := by
  classical
  let a := n.factorization 2
  let T := n.primeFactors.erase 2
  let Q := T.erase 3
  let W (q : ℕ) := 1+1/(q:ℚ)^n.factorization q
  let v (p : ℕ) := slots p (n.factorization p)
  have pf3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩
  have three : 3 ∈ T := mem_erase.mpr ⟨by decide,pf3⟩
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect up
  have ha : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd up.2.ne' two
  have div : 2^(T.sum v) ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up,← Finset.prod_pow_eq_pow_sum]
    have factors : ∀ p ∈ T, 2^v p ∣ 1+p^n.factorization p := fun p hp =>
      slots_divide ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two (ne_of_mem_erase hp))
    exact (prod_dvd_prod_of_dvd _ _ factors).trans (prod_dvd_prod_of_subset _ _ _ (erase_subset ..))
  have b := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) up.2.ne')).mp div
  rw [Nat.factorization_mul (by decide) up.2.ne',Finsupp.add_apply] at b
  have e2 : Nat.factorization 2 2=1 := by decide +kernel
  rw [e2,← add_sum_erase T v three] at b
  have vst := slots_pos 3 (n.factorization 3)
  change v 3 + Q.sum v ≤ 1+a at b
  change 0 < v 3 at vst
  have budget : Q.sum v ≤ a := by omega
  have each (p : ℕ) (hp : p ∈ Q) : W p ≤ scale^v p * bonus p := by
    obtain ⟨h3,hT⟩ := mem_erase.mp hp
    obtain ⟨h2,hpf⟩ := mem_erase.mp hT
    have pr := Nat.prime_of_mem_primeFactors hpf
    have := pr.eq_two_or_odd
    have := pr.two_le
    exact individual pr (by omega) (fact_pos hpf)
  have rp := prod_le_prod (fun p (_ : p ∈ Q) => show 0 ≤ W p by unfold W; positivity) each
  rw [prod_mul_distrib,prod_pow_eq_pow_sum] at rp
  have limit := rp.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [scale] : 1 ≤ scale) budget)
    (bonuses Q) (prod_nonneg fun p _ => zero_le_one.trans (bonus_one p)) (by unfold scale; positivity))
  have bal := weight_eq up
  change W 2*T.prod W = 2 at bal
  rw [← mul_prod_erase T W three] at bal
  have tern : W 3 ≤ 1+1/(3:ℚ)^6 := by
    dsimp [W]
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3^6) (pow_le_pow_right₀ (by norm_num) et)) 1
  have z (p : ℕ) : 0 ≤ W p := by unfold W; positivity
  have cmp := mul_le_mul_of_nonneg_left
    (mul_le_mul tern limit (prod_nonneg fun p _ => z p) (by positivity)) (z 2)
  change W 2 * (W 3 * Q.prod W) ≤ _ at cmp
  rw [bal] at cmp
  rw [← fact2_eq n]
  by_contra! bad
  have top := small_endpoints ha (show a ≤ 12 by omega)
  change (1+1/(2:ℚ)^a)*(_*_ ) ≥ 2 at cmp
  rw [← mul_assoc] at cmp
  linarith

end FourBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1.H1 := by
  classical
  intro W n up et P L width
  by_contra! few
  have near : (L.filter (fun z => z ≤ 20000*(W+1)+1)).card ≤ 4 := by omega
  let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
  have core (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    constructor
    · intro h
      obtain ⟨pf,h2,he⟩ := Finset.mem_filter.mp h
      have pr := Nat.prime_of_mem_primeFactors pf
      have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors pf)
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
    · rintro ⟨pr,h2,hd⟩
      have d := (pr.pow_dvd_iff_le_factorization up.2.ne').mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩,h2,by omega⟩
  have eqP : (n.primeFactors.erase 2).filter (fun z => z∉S) = P := by
    ext z
    simp only [P,S,Finset.mem_filter,Finset.mem_erase]
    tauto
  have h3 : 3 ∈ S := (core 3).mpr ⟨Nat.prime_three,by decide,
    (Nat.prime_three.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  have h := FourLeaves.weighted_balance up core h3 et W
  dsimp only at h
  rw [eqP] at h
  have cap := h width near
  have lower := FourBudget.binary_lower up et
  unfold FourLeaves.cutoff at cap
  split_ifs at cap <;> omega
