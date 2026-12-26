import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset Polynomial

namespace KUM.Canonical

variable {R : Type*} [CommRing R]

/-- Exponential-generating-function coefficients with the factorial cleared. -/
def coefficient (n : ℕ) (t : R) (j : ℕ) : R := (-t)^j*(n.descFactorial j : R)

noncomputable def polynomial (n : ℕ) (t : R) (m : ℕ) : R[X] :=
  ∑ j ∈ range (m+1), Polynomial.C ((m.choose j : R)*coefficient n t j)*(X+1)^(m-j)

theorem coefficient_succ (n : ℕ) (t : R) (j : ℕ) :
    coefficient n t (j+1)=(-t*(n-j : R))*coefficient n t j := by
  have h : (n.descFactorial (j+1) : R) =
      (n.descFactorial j : R)*n-(j : R)*(n.descFactorial j : R) := by
    have hn := congrArg (fun a : ℕ => (a:R)) (Nat.descFactorial_mul_self n j)
    push_cast at hn
    linear_combination -hn
  unfold coefficient
  rw [pow_succ,h]
  ring

theorem polynomial_zero (n : ℕ) (t : R) : polynomial n t 0=1 := by simp [polynomial,coefficient]

theorem polynomial_one (n : ℕ) (t : R) (ht : t*(n:R)=1) :
    polynomial n t 1=X := by
  have hh : (Polynomial.C t:R[X])*(n:R[X])=1 := by
    rw [← Polynomial.C_eq_natCast,← Polynomial.C_mul,ht,map_one]
  simp [polynomial,coefficient,Finset.sum_range_succ,hh]

theorem derivative_succ (n : ℕ) (t : R) (m : ℕ) :
    (polynomial n t (m+1)).derivative = Polynomial.C (m+1 : R)*polynomial n t m := by
  unfold polynomial
  rw [Polynomial.derivative_sum,Finset.sum_range_succ,mul_sum]
  have he : derivative (Polynomial.C (((m+1).choose (m+1):R)*coefficient n t (m+1)) *
      (X+1)^(m+1-(m+1))) = 0 := by simp
  rw [he,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : ((m+1).choose j:R)*((m+1-j : ℕ):R) = (m+1:R)*(m.choose j:R) := by
    have hn := congrArg (fun a : ℕ => (a:R)) (Nat.choose_mul_succ_eq m j)
    push_cast at hn
    rw [mul_comm (m.choose j:R)] at hn
    exact hn.symm
  rw [derivative_C_mul,show (X+1:R[X])=X+Polynomial.C (1:R) by simp,
    derivative_X_add_C_pow,show (m+1-j)-1=m-j by omega]
  rw [← mul_assoc,← Polynomial.C_mul,← mul_assoc,← Polynomial.C_mul]
  congr 2
  calc
    _ = (((m+1).choose j:R)*(m+1-j : ℕ))*coefficient n t j := by ring
    _ = _ := by rw [hc]; ring

theorem recurrence_succ (n : ℕ) (t : R) (ht : t*(n:R)=1) (m : ℕ) :
    polynomial n t (m+1) = (X+Polynomial.C (t*(m:R)))*polynomial n t m -
      Polynomial.C t*(X+1)*(polynomial n t m).derivative := by
  unfold polynomial
  have eqn := Finset.sum_choose_succ_mul
    (fun j k : ℕ => Polynomial.C (coefficient n t j)*(X+1 : R[X])^k) m
  simp_rw [← Polynomial.C_eq_natCast,← mul_assoc,← Polynomial.C_mul] at eqn
  rw [eqn,Polynomial.derivative_sum,mul_sum,mul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show m+1-j=m-j+1 by omega, pow_succ,coefficient_succ,
    derivative_C_mul,show (X+1:R[X])=X+Polynomial.C (1:R) by simp,derivative_X_add_C_pow]
  have ht' : (t:R)*(n-j:R)=1-t*j := by rw [mul_sub,ht]
  rw [neg_mul,ht',Polynomial.C_mul,Polynomial.C_mul]
  simp only [Polynomial.C_neg,Polynomial.C_sub,map_one,Polynomial.C_mul]
  by_cases h : j=m
  · subst j
    simp
    ring
  · have hpow : (m-j)-1+1=m-j := by omega
    have hcast : ((m-j:ℕ):R)=(m:R)-j := Nat.cast_sub hj'
    rw [hcast,Polynomial.C_sub]
    nth_rw 1 2 3 [← hpow]
    simp only [pow_succ]
    ring

end KUM.Canonical
