import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix
open scoped Matrix ComplexOrder

namespace KUM.Gram

variable {T A : Type*} [Fintype T] [Fintype A] [DecidableEq T]

/-- At the boundary only the deleted block has to be positive definite. -/
theorem schur_psd {D : Matrix T T ℂ} (B : Matrix T A ℂ) (E : Matrix A A ℂ)
    (hD : D.PosDef) (hM : (fromBlocks D B Bᴴ E).PosSemidef) :
    (E - Bᴴ * D⁻¹ * B).PosSemidef := by
  let := hD.isUnit.invertible
  exact (Matrix.PosDef.fromBlocks₁₁ B E hD).mp hM

theorem schur_posDef [DecidableEq A] {D : Matrix T T ℂ} (B : Matrix T A ℂ) (E : Matrix A A ℂ)
    (hD : D.PosDef) (hM : (fromBlocks D B Bᴴ E).PosDef) :
    (E - Bᴴ * D⁻¹ * B).PosDef := by
  let := hD.isUnit.invertible
  let := hM.isUnit.invertible
  have hS : Invertible (E - Bᴴ * ⅟D * B) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible D B Bᴴ E
  have hU : IsUnit (E - Bᴴ * D⁻¹ * B) := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    let := hS
    exact isUnit_of_invertible _
  exact (schur_psd B E hD hM.posSemidef).posDef_iff_isUnit.mpr hU

/-- The inverse anchor block and the off-diagonal block used for path recursion. -/
theorem schur_inverse_blocks [DecidableEq A] {D : Matrix T T ℂ} (B : Matrix T A ℂ) (E : Matrix A A ℂ)
    (hD : D.PosDef) (hM : (fromBlocks D B Bᴴ E).PosDef) :
    let S := E - Bᴴ * D⁻¹ * B
    let R := (fromBlocks D B Bᴴ E)⁻¹
    R.toBlocks₂₂ = S⁻¹ ∧ R.toBlocks₂₁ = -(S⁻¹ * Bᴴ * D⁻¹) := by
  let := hD.isUnit.invertible
  let := hM.isUnit.invertible
  let := Matrix.invertibleOfFromBlocks₁₁Invertible D B Bᴴ E
  have he := Matrix.invOf_fromBlocks₁₁_eq D B Bᴴ E
  simp only [Matrix.invOf_eq_nonsing_inv] at he
  dsimp only
  rw [he]
  exact ⟨rfl, rfl⟩

end KUM.Gram
