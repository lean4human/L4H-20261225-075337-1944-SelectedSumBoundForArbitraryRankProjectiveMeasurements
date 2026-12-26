import CornerIndex
import Mathlib.Tactic.Ring
import MarkedTrace
import SchurAverage

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

noncomputable def crossBlock {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) :
    Matrix (Cols F (delete s i) (restrict (delete s i) a)) (MarkedRank F i a) ℂ :=
  -(concat F (delete s i) (restrict (delete s i) a))ᴴ * F.col i.val (a i.val)

noncomputable def complement {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (z : ℝ) :
    Matrix (MarkedRank F i a) (MarkedRank F i a) ℂ :=
  (z:ℂ) • 1-(crossBlock F i a)ᴴ*(shifted F (delete s i) (restrict (delete s i) a) z)⁻¹*
    crossBlock F i a

theorem shifted_blocks {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (z : ℝ) :
    (shifted F s (restrict s a) z).submatrix (cornerIndex F i a) (cornerIndex F i a) =
      fromBlocks (shifted F (delete s i) (restrict (delete s i) a) z)
        (crossBlock F i a) (crossBlock F i a)ᴴ ((z:ℂ) • 1) := by
  have hdiag (u v : MarkedRank F i a) :
      (((F.col i.val (a i.val))ᴴ * F.col i.val (a i.val)) u v) =
        (1 : Matrix (MarkedRank F i a) (MarkedRank F i a) ℂ) u v := by
    rw [F.orthonormal]
  ext u v
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      have hmap : (cornerIndex F i a (Sum.inl u) = cornerIndex F i a (Sum.inl v)) ↔ u=v :=
        by rw [(cornerIndex F i a).injective.eq_iff, Sum.inl.injEq]
      simp only [shifted, submatrix_apply, fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, one_apply, hmap, mul_apply, conjTranspose_apply,
        concat]
      rfl
    | inr v =>
      have hne : cornerIndex F i a (Sum.inl u) ≠ cornerIndex F i a (Sum.inr v) :=
        by intro h; have hh := (cornerIndex F i a).injective h; cases hh
      simp only [shifted, submatrix_apply, fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, one_apply, hne, ite_false, mul_zero, zero_sub, crossBlock, Matrix.neg_apply, Matrix.neg_mul,
        mul_apply, conjTranspose_apply, concat]
      rfl
  | inr u =>
    cases v with
    | inl v =>
      have hne : cornerIndex F i a (Sum.inr u) ≠ cornerIndex F i a (Sum.inl v) :=
        by intro h; have hh := (cornerIndex F i a).injective h; cases hh
      rw [fromBlocks_apply₂₁, crossBlock, Matrix.neg_mul, conjTranspose_neg, conjTranspose_mul,
        conjTranspose_conjTranspose]
      simp only [shifted, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply,
        hne, ite_false, mul_zero, zero_sub, Matrix.neg_apply, mul_apply, conjTranspose_apply,
        concat]
      rfl
    | inr v =>
      have hmap : (cornerIndex F i a (Sum.inr u) = cornerIndex F i a (Sum.inr v)) ↔ u=v :=
        by rw [(cornerIndex F i a).injective.eq_iff, Sum.inr.injEq]
      have hr : ((concat F s (restrict s a))ᴴ * concat F s (restrict s a))
          (cornerIndex F i a (Sum.inr u)) (cornerIndex F i a (Sum.inr v)) =
            ((F.col i.val (a i.val))ᴴ * F.col i.val (a i.val)) u v := by
        simp only [mul_apply,conjTranspose_apply,cornerIndex_inr,concat]
      simp only [shifted, submatrix_apply, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, hr,hdiag, one_apply,hmap]
      split <;> ring

theorem sum_fixed_inverse_trace {m : ℕ} (s : Layer κ (m+1)) (a : Outcomes κ n) (z : ℝ)
    (hFull : (shifted F s (restrict s a) z).PosDef)
    (hProper : ∀ i : Inside s, (shifted F (delete s i) (restrict (delete s i) a) z).PosDef) :
    (∑ i : Inside s, ((complement F i a z)⁻¹).trace) =
      ((shifted F s (restrict s a) z)⁻¹).trace := by
  exact sum_marked_inverse_trace
    (fun i : Inside s => MarkedRank F i a)
    (fun i : Inside s => Cols F (delete s i) (restrict (delete s i) a))
    (shifted F s (restrict s a) z) (fun i => cornerIndex F i a)
    (fun i b => cornerIndex_inr F i a b)
    (fun i => shifted F (delete s i) (restrict (delete s i) a) z)
    (fun i => crossBlock F i a)
    (fun _ => (z:ℂ) • 1) hProper hFull (fun i => shifted_blocks F i a z)

end KUM.Gram
