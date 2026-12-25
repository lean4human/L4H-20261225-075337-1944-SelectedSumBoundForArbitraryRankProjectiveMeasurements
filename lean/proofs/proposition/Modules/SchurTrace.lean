import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

open Matrix Finset
open scoped Matrix

namespace KUM.Gram

variable {ι H T : Type*} [Fintype ι] [Fintype H] [Fintype T]
    [DecidableEq H]

/-- Given a complete family of anchor ranges, sum the Schur corrections
over the anchor outcome. The column type carries its actual rank. -/
theorem sum_schur_trace
    (A : ι → Type*) [∀ i, Fintype (A i)]
    (W : (i : ι) → Matrix H (A i) ℂ) (V : Matrix H T ℂ) (R : Matrix T T ℂ)
    (hW : (∑ i,W i * (W i)ᴴ)=1) :
    (∑ i, trace ((W i)ᴴ * V * R * Vᴴ * W i)) = trace (Vᴴ * V * R) := by
  have hrotate (i : ι) : trace ((W i)ᴴ * V * R * Vᴴ * W i) =
      trace ((V * R * Vᴴ) * (W i * (W i)ᴴ)) := by
    calc
      _ = trace ((W i)ᴴ * ((V * R * Vᴴ) * W i)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hrotate]
  rw [← trace_sum, ← Matrix.mul_sum, hW, Matrix.mul_one]
  calc
    _ = trace ((V * R) * Vᴴ) := rfl
    _ = trace (Vᴴ * (V * R)) := trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- The trace of the resolvent correction before uniform averaging. -/
theorem schur_resolvent_trace [DecidableEq T]
    (A : ι → Type*) [∀ i, Fintype (A i)]
    (W : (i : ι) → Matrix H (A i) ℂ) (V : Matrix H T ℂ) (x : ℂ)
    (hW : (∑ i,W i * (W i)ᴴ)=1)
    (hR : IsUnit (x • (1 : Matrix T T ℂ) - Vᴴ * V).det) :
    let R := (x • (1 : Matrix T T ℂ) - Vᴴ * V)⁻¹
    (∑ i, trace ((W i)ᴴ * V * R * Vᴴ * W i)) =
      x * trace R - (Fintype.card T : ℂ) := by
  let D := x • (1 : Matrix T T ℂ) - Vᴴ * V
  let R := D⁻¹
  change (∑ i, trace ((W i)ᴴ * V * R * Vᴴ * W i)) =
    x*trace R - (Fintype.card T : ℂ)
  have hu : D*R=1 := mul_nonsing_inv D hR
  have hprod : Vᴴ * V * R=x • R-1 := by
    dsimp only [D] at hu
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hu
    abel_nf at hu ⊢
    rw [← hu]
    abel
  rw [sum_schur_trace A W V R hW, hprod, trace_sub, trace_smul, trace_one, smul_eq_mul]

end KUM.Gram
