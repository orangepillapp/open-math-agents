import OMAStatements.S_oeis_a177780
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Telescoping products for the deformed exponential function

The derivative of E(x,q) is E(qx,q). In a product of logarithmic
derivatives at x,qx,... the intermediate exponential factors cancel.
-/

namespace Conjectures.HannaScaled
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def expQ (q : K) : K⟦X⟧ := mk fun n => q^(n.choose 2)/(n.factorial:K)
def logQ (q : K) : K⟦X⟧ := X*derivative K (expQ q)*(expQ q)⁻¹
def scaledProduct (q : K) (n : ℕ) : K⟦X⟧ := ∏ j∈range n,rescale (q^j) (logQ q)
def summand (q c : K) (n : ℕ) : K⟦X⟧ := C (c^n/(n.factorial:K))*scaledProduct q n
def total (q c : K) : K⟦X⟧ := mk fun k => coeff k (∑ j∈range (k+1),summand q c j)

theorem exp_constant (q : K) : constantCoeff (expQ q)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,expQ,coeff_mk];simp

theorem tri_succ (n : ℕ) : (n+1).choose 2=n.choose 2+n := by
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  exact Nat.add_comm _ _

theorem tri_add (n k : ℕ) : (n+k).choose 2=n.choose 2+n*k+k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1)=n+k+1 by omega,tri_succ,ih,tri_succ,Nat.mul_succ];omega

theorem exp_derivative (q : K) : derivative K (expQ q)=rescale q (expQ q) := by
  ext k
  rw [coeff_derivative,coeff_rescale,expQ,coeff_mk,coeff_mk,tri_succ,Nat.factorial_succ,pow_add]
  push_cast
  field_simp

theorem log_cancel (q : K) : logQ q*expQ q=X*rescale q (expQ q) := by
  rw [logQ,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [exp_constant]),mul_one,exp_derivative]

theorem product_cancel (q : K) (n : ℕ) :
    scaledProduct q n*expQ q=C (q^(n.choose 2))*X^n*rescale (q^n) (expQ q) := by
  induction n with
  | zero => simp [scaledProduct,rescale_one]
  | succ n ih =>
    have h:=congrArg (rescale (q^n)) (log_cancel q)
    simp only [map_mul,rescale_X,rescale_rescale] at h
    rw [scaledProduct,prod_range_succ,← scaledProduct,mul_right_comm,ih]
    rw [mul_assoc,show rescale (q^n) (expQ q)*rescale (q^n) (logQ q)=_ from (mul_comm ..).trans h]
    rw [tri_succ,pow_add,map_mul,pow_succ X,pow_succ' q]
    ring

theorem summand_dvd (q c : K) (n : ℕ) : X^n∣summand q c n := by
  suffices h : X^n∣scaledProduct q n from h.trans (dvd_mul_left ..)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaledProduct,prod_range_succ,← scaledProduct,pow_succ]
    apply mul_dvd_mul ih
    rw [logQ,map_mul,map_mul,rescale_X]
    exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans (dvd_mul_right ..))

theorem total_stable (q c : K) {k N : ℕ} (h : k≤N) :
    coeff k (total q c)=coeff k (∑ j∈range (N+1),summand q c j) := by
  rw [total,coeff_mk,map_sum,map_sum]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  exact X_pow_dvd_iff.mp (summand_dvd q c j) k (by simp only [mem_range] at hj; omega)

theorem total_product_coeff (q c : K) (n : ℕ) : coeff n (total q c*expQ q)=
    ∑ j∈range (n+1),coeff n (summand q c j*expQ q) := by
  rw [← map_sum,← sum_mul,coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have ab:=mem_antidiagonal.mp hab
  rw [total_stable q c (k:=a) (N:=n) (by change a+b=n at ab; omega)]

end
end Conjectures.HannaScaled

/-! # Translating the deformed exponential

For any scalar c, multiplying the weighted product sum by E(x,q)
gives E((1+c)x,q). After telescoping, the coefficient identity is the
binomial expansion of (1+c)^n.
-/

namespace Conjectures.HannaScaled
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem summand_coeff (q c : K) {n j : ℕ} (hj : j≤n) :
    coeff n (summand q c j*expQ q)=
      q^(n.choose 2)/(n.factorial:K)*(c^j*(n.choose j:K)) := by
  rw [summand,mul_assoc,product_cancel,coeff_C_mul,show C (q^j.choose 2)*X^j*rescale (q^j) (expQ q)=
    C (q^j.choose 2)*(X^j*rescale (q^j) (expQ q)) by ring,coeff_C_mul,
    coeff_X_pow_mul',if_pos hj,coeff_rescale,expQ,coeff_mk]
  have tri : n.choose 2=j.choose 2+j*(n-j)+(n-j).choose 2 := by
    convert tri_add j (n-j) using 1;rw [Nat.add_sub_of_le hj]
  have fac : (n.choose j:K)*(j.factorial:K)*((n-j).factorial:K)=(n.factorial:K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [tri,pow_add,pow_add,pow_mul]
  have f1 : (j.factorial:K)≠0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have f2 : ((n-j).factorial:K)≠0 := Nat.cast_ne_zero.mpr (n-j).factorial_ne_zero
  have ch : (n.choose j:K)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  rw [← fac]
  field_simp [f1,f2,ch] <;> ring

theorem translation (q c : K) : total q c*expQ q=rescale (1+c) (expQ q) := by
  ext n
  rw [total_product_coeff,coeff_rescale,show coeff n (expQ q)=q^n.choose 2/(n.factorial:K) from coeff_mk _ _]
  rw [sum_congr rfl (fun j hj => summand_coeff q c (n:=n) (Nat.le_of_lt_succ (mem_range.mp hj)))]
  rw [← mul_sum,add_comm (1:K),add_pow]
  simp only [one_pow,mul_one]
  ring

theorem hanna_general (q : K) :
    logQ q=X*total q (q-1) ∧ (expQ q)⁻¹=total q (-1) := by
  have unit : expQ q≠0 := fun h => by
    have eq:=exp_constant q;rw [h,map_zero] at eq;exact zero_ne_one eq
  constructor
  · apply mul_right_cancel₀ unit
    rw [log_cancel,mul_assoc,translation,show (1:K)+(q-1)=q by ring]
  · apply mul_right_cancel₀ unit
    rw [PowerSeries.inv_mul_cancel _ (by simp [exp_constant]),translation,add_neg_cancel]
    ext n
    cases n with
    | zero => simp [coeff_rescale,expQ]
    | succ n => simp [coeff_rescale]

end
end Conjectures.HannaScaled

/-! # Hanna's product at the powers of three

The general scalar result also applies to a formal parameter by taking
the field of rational functions as the coefficient field.
-/

namespace Conjectures.HannaScaled
open PowerSeries
open scoped PowerSeries

theorem powers_three : logQ (3:ℚ)=X*total 3 2 ∧ (expQ (3:ℚ))⁻¹=total 3 (-1) := by
  simpa only [show (3:ℚ)-1=2 by norm_num] using hanna_general (3:ℚ)

end Conjectures.HannaScaled

open Conjectures.HannaScaled in
theorem OMA.solution : type_of% @OMA.S_oeis_a177780.main :=
  ⟨powers_three,fun _ _ _ q => hanna_general q⟩
