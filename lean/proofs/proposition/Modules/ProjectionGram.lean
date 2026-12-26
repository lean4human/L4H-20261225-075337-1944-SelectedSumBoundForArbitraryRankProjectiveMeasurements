import ProjectionFactor
import MarkedMeans

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram

open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ}

/-- The ranges are indexed by their individual ranks, which may be zero. -/
structure RangeFactors (P : κ → Fin n → Matrix H H ℂ) where
  rank : κ → Fin n → ℕ
  col : (i : κ) → (b : Fin n) → Matrix H (Fin (rank i b)) ℂ
  orthonormal : ∀ i b, (col i b)ᴴ * col i b=1
  projection : ∀ i b, col i b * (col i b)ᴴ=P i b

omit [Fintype κ] [DecidableEq κ] in
theorem range_factors (P : κ → Fin n → Matrix H H ℂ)
    (hP : ∀ i b, (P i b).PosSemidef) (hIdem : ∀ i b, P i b*P i b=P i b) :
    Nonempty (RangeFactors P) := by
  choose r V ho hp using fun i b =>
    projection_factor (P i b) (hP i b).isHermitian (hIdem i b)
  exact ⟨⟨r,V,ho,hp⟩⟩

variable {P : κ → Fin n → Matrix H H ℂ}

abbrev Cols (F : RangeFactors P) {m : ℕ}
    (s : Layer κ m) (a : Inside s → Fin n) :=
  Σ i : Inside s, Fin (F.rank i.val (a i))

def concat (F : RangeFactors P) {m : ℕ}
    (s : Layer κ m) (a : Inside s → Fin n) : Matrix H (Cols F s a) ℂ :=
  fun row col => F.col col.1.val (a col.1) row col.2

abbrev restrict {m : ℕ} (s : Layer κ m) (a : Outcomes κ n) : Inside s → Fin n :=
  fun i => a i.val

noncomputable def shifted (F : RangeFactors P) {m : ℕ}
    (s : Layer κ m) (a : Inside s → Fin n) (z : ℝ) :
    Matrix (Cols F s a) (Cols F s a) ℂ :=
  ((z:ℂ)+1) • 1-(concat F s a)ᴴ*concat F s a

omit [Fintype κ] [DecidableEq κ] in
theorem rank_sum (F : RangeFactors P) (hP : ∀ i, ∑ b,P i b=1) (i : κ) :
    ∑ b,F.rank i b=Fintype.card H := by
  have hr (b : Fin n) : (P i b).trace=(F.rank i b:ℂ) := by
    rw [← F.projection i b,trace_mul_comm,F.orthonormal,trace_one,Fintype.card_fin]
  have h := congrArg trace (hP i)
  rw [trace_sum,trace_one] at h
  simp_rw [hr,← Nat.cast_sum] at h
  exact_mod_cast h

omit [DecidableEq H] in
theorem card_cols (F : RangeFactors P) {m : ℕ}
    (s : Layer κ m) (a : Inside s → Fin n) :
    Fintype.card (Cols F s a)=∑ i : Inside s,F.rank i (a i) := by
  simp only [Cols,Fintype.card_sigma,Fintype.card_fin]

omit [DecidableEq H] in
theorem concat_physical (F : RangeFactors P) {m : ℕ}
    (s : Layer κ m) (a : Inside s → Fin n) :
    concat F s a * (concat F s a)ᴴ=∑ i : Inside s,P i (a i) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,Fintype.sum_sigma, concat,
    Matrix.sum_apply, ← F.projection, Matrix.mul_apply]

end KUM.Gram
