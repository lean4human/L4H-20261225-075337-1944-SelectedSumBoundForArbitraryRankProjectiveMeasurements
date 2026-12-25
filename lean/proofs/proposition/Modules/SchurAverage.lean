import SchurTrace
import Mathlib.Tactic.Ring

open Matrix Finset
open scoped Matrix

namespace KUM.Gram

variable {ι H T : Type*} [Fintype ι] [Fintype H] [Fintype T]
    [DecidableEq H] [DecidableEq T]

/-- Summing actual Schur traces over a complete anchor measurement.
The two cardinalities are the total anchor rank and the deleted rank. -/
theorem sum_complement_trace_re
    (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (W : (i : ι) → Matrix H (A i) ℂ) (V : Matrix H T ℂ) (z : ℝ)
    (hW : (∑ i,W i * (W i)ᴴ)=1)
    (hR : IsUnit (((z:ℂ)+1) • (1 : Matrix T T ℂ) - Vᴴ * V).det) :
    let R := (((z:ℂ)+1) • (1 : Matrix T T ℂ) - Vᴴ * V)⁻¹
    (∑ i, (trace ((z:ℂ) • 1 - (W i)ᴴ * V * R * Vᴴ * W i)).re) =
      z*(∑ i, (Fintype.card (A i):ℝ)) + (Fintype.card T:ℝ) - (z+1)*R.trace.re := by
  dsimp only
  let R := (((z:ℂ)+1) • (1 : Matrix T T ℂ) - Vᴴ * V)⁻¹
  change (∑ i, (trace ((z:ℂ) • 1 - (W i)ᴴ * V * R * Vᴴ * W i)).re) = _
  have hc (i : ι) : (trace ((z:ℂ) • (1 : Matrix (A i) (A i) ℂ))).re =
      z*(Fintype.card (A i):ℝ) := by
    rw [trace_smul,trace_one,smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hr := congrArg Complex.re (schur_resolvent_trace A W V ((z:ℂ)+1) hW hR)
  change (∑ i, trace ((W i)ᴴ * V * R * Vᴴ * W i)).re =
    (((z:ℂ)+1) * trace R - (Fintype.card T:ℂ)).re at hr
  rw [show (∑ i, trace ((W i)ᴴ * V * R * Vᴴ * W i)).re =
      ∑ i, (trace ((W i)ᴴ * V * R * Vᴴ * W i)).re by exact map_sum Complex.reCLM _ _] at hr
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    zero_add, zero_mul, sub_zero, Complex.natCast_re] at hr
  simp_rw [trace_sub,Complex.sub_re,hc]
  rw [sum_sub_distrib, ← mul_sum]
  rw [hr]
  ring

end KUM.Gram
