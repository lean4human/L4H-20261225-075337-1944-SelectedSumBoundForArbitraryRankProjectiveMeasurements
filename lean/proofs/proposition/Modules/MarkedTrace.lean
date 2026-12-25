import SchurBlocks
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram

/-- Marking every block once recovers the trace of the full inverse.
The anchor identification fixes the order of the coordinates within each block. -/
theorem sum_marked_inverse_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A T : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (G : Matrix (Σ i, A i) (Σ i, A i) ℂ)
    (e : (i : ι) → T i ⊕ A i ≃ Σ j, A j)
    (he : ∀ i a,e i (Sum.inr a)=⟨i,a⟩)
    (D : (i : ι) → Matrix (T i) (T i) ℂ)
    (B : (i : ι) → Matrix (T i) (A i) ℂ)
    (E : (i : ι) → Matrix (A i) (A i) ℂ)
    (hD : ∀ i,(D i).PosDef)
    (hG : G.PosDef)
    (hblock : ∀ i, G.submatrix (e i) (e i)=fromBlocks (D i) (B i) (B i)ᴴ (E i)) :
    (∑ i, ((E i-(B i)ᴴ*(D i)⁻¹*B i)⁻¹).trace) = (G⁻¹).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i hi
  have hpb : (fromBlocks (D i) (B i) (B i)ᴴ (E i)).PosDef := by
    rw [← hblock i]
    exact hG.submatrix (e i).injective
  have h := (schur_inverse_blocks (B i) (E i) (hD i) hpb).1
  rw [← hblock i, Matrix.inv_submatrix_equiv G (e i) (e i)] at h
  rw [← h]
  apply sum_congr rfl
  intro a ha
  change G⁻¹ (e i (Sum.inr a)) (e i (Sum.inr a)) = _
  rw [he]

end KUM.Gram
