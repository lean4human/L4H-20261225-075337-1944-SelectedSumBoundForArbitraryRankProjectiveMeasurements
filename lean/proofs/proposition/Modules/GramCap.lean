import SchurBlocks
import Mathlib.Tactic.Abel

open Matrix
open scoped Matrix ComplexOrder

namespace KUM.Gram

variable {H T : Type*} [Fintype H] [Fintype T] [DecidableEq H] [DecidableEq T]

/-- A positive bound on a selected sum also bounds its rectangular Gram
matrix, even when the two index types have different cardinalities. -/
theorem gram_cap {x : ℝ} (hx : 0 < x) (V : Matrix H T ℂ)
    (hc : (x • (1 : Matrix H H ℂ) - V*Vᴴ).PosSemidef) :
    (x • (1 : Matrix T T ℂ) - Vᴴ*V).PosSemidef := by
  have hA : (x • (1 : Matrix H H ℂ)).PosDef := Matrix.PosDef.one.smul hx
  let := hA.isUnit.invertible
  let := (invertibleOne : Invertible (1 : Matrix T T ℂ))
  have hM : (fromBlocks (x • (1 : Matrix H H ℂ)) V Vᴴ (1 : Matrix T T ℂ)).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ _ V Matrix.PosDef.one).mpr (by simpa only [inv_one, Matrix.mul_one] using hc)
  have ha := (Matrix.PosDef.fromBlocks₁₁ V (1 : Matrix T T ℂ) hA).mp hM
  have hi : (x • (1 : Matrix H H ℂ))⁻¹ = x⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    change (x⁻¹ • (1 : Matrix H H ℂ)) * (x • 1) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hx.ne',one_smul]
  rw [hi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at ha
  have hh := ha.smul hx.le
  rw [smul_sub,smul_smul,mul_inv_cancel₀ hx.ne',one_smul] at hh
  exact hh

/-- A strictly smaller positive scalar cap implies a positive definite
shift at the larger parameter. -/
theorem gram_strict_cap {x y : ℝ} (hy : 0 < y) (hyx : y < x) (V : Matrix H T ℂ)
    (hc : (y • (1 : Matrix H H ℂ) - V*Vᴴ).PosSemidef) :
    (x • (1 : Matrix T T ℂ) - Vᴴ*V).PosDef := by
  have ht := Matrix.PosDef.posSemidef_add (gram_cap hy V hc)
    (Matrix.PosDef.one.smul (sub_pos.mpr hyx) :
      ((x-y) • (1 : Matrix T T ℂ)).PosDef)
  rw [sub_smul] at ht
  convert ht using 1
  abel

end KUM.Gram
