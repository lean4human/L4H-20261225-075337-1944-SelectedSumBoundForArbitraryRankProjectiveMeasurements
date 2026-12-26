import CanonicalRoot
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.Basic

open Finset Polynomial

namespace KUM.Canonical

/-- Literal evaluation of the source polynomial at a real spectral parameter. -/
noncomputable def source (m n : ℕ) : ℂ[X] :=
  ∑ i ∈ range (min m n + 1),
    C ((-1 : ℂ)^i*(i.factorial:ℂ)*(m.choose i:ℂ)*(n.choose i:ℂ)/(n:ℂ)^i)*X^(n-i)

theorem shift_eval (m n : ℕ) (x : ℝ) :
    (x:ℂ)^n * Complex.ofReal ((polynomial n (n:ℝ)⁻¹ m).eval (x-1)) =
      (x:ℂ)^m * (source m n).eval (x:ℂ) := by
  unfold polynomial source
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, eval_add,eval_C,eval_one,sub_add_cancel,
    Complex.ofReal_sum, mul_sum]
  have he : (∑ j ∈ range (m+1),
      (x:ℂ)^n * (Complex.ofReal ((m.choose j:ℝ)*coefficient n (n:ℝ)⁻¹ j*x^(m-j)))) =
      ∑ j ∈ range (min m n+1),
      (x:ℂ)^n * (Complex.ofReal ((m.choose j:ℝ)*coefficient n (n:ℝ)⁻¹ j*x^(m-j))) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj hj'
    have hjn : n < j := by
      simp only [mem_range] at hj hj'
      omega
    simp [coefficient,Nat.descFactorial_eq_zero_iff_lt.mpr hjn]
  rw [he]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hpow : (x:ℂ)^n * (x:ℂ)^(m-j) = (x:ℂ)^m * (x:ℂ)^(n-j) := by
    rw [← pow_add,← pow_add,show n+(m-j)=m+(n-j) by omega]
  simp only [coefficient,Nat.descFactorial_eq_factorial_mul_choose,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_natCast,
    Nat.cast_mul, div_eq_mul_inv]
  have hn : (-((n:ℂ)⁻¹))^j=(-1:ℂ)^j*((n:ℂ)^j)⁻¹ := by
    rw [show -((n:ℂ)⁻¹)=(-1:ℂ)*(n:ℂ)⁻¹ by ring, mul_pow, inv_pow]
  simp only [hn]
  calc
    _ = ((-1:ℂ)^j*(m.choose j:ℂ)*((n:ℂ)^j)⁻¹*(j.factorial:ℂ)*(n.choose j:ℂ))*
      ((x:ℂ)^n*(x:ℂ)^(m-j)) := by ring
    _ = _ := by rw [hpow]; ring

theorem root_parameter (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ x : ℝ, IsGreatest {y : ℝ | (source k n).eval (y:ℂ)=0} x ∧ 1 < x ∧
      (polynomial n (n:ℝ)⁻¹ k).eval (x-1)=0 ∧
      ∀ m < k, 0 < (polynomial n (n:ℝ)⁻¹ m).eval (x-1) := by
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := inv_mul_cancel₀ hnpos.ne'
  obtain ⟨z, hz, hzero, hmax, hpos⟩ :=
    largest_root n (n:ℝ)⁻¹ (inv_pos.mpr hnpos) ht k (by omega)
  have h1 := hpos 1 (by omega) z le_rfl
  rw [polynomial_one _ _ ht, eval_X] at h1
  have hx : 1 < z+1 := by linarith
  have hx' : ((z+1:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show z+1 ≠ 0 by linarith)
  refine ⟨z+1,⟨?_,?_⟩,hx,by rw [add_sub_cancel_right]; exact hzero,?_⟩
  · have he := shift_eval k n (z+1)
    rw [add_sub_cancel_right, show (polynomial n (n:ℝ)⁻¹ k).eval z=0 from hzero,
      Complex.ofReal_zero, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx')
  · intro y hy
    by_contra! hlt
    have hy0 : (y:ℂ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by linarith)
    have he := shift_eval k n y
    change (source k n).eval (y:ℂ)=0 at hy
    rw [hy,mul_zero] at he
    have hz' := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hy0))
    exact (show z < y-1 by linarith).not_ge (hmax (y-1) hz')
  · intro m hm
    rw [add_sub_cancel_right]
    exact hpos m hm z le_rfl

end KUM.Canonical
