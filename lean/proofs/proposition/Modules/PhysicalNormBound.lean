import PVMCapBoundary
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open Matrix Finset Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace KUM.Gram
open KUM.Marking

/-- The lower-bound half for the actual Euclidean operator norm and
the maximum over all complete outcome strings. -/
theorem physical_maximum_lower
    (k n d : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hd : 0 < d)
    (P : Fin k → Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hPsd : ∀ i a,(P i a).PosSemidef) (hproj : ∀ i a,P i a*P i a=P i a)
    (hP : ∀ i,∑ a,P i a=1)
    (L : ℝ) (hL : IsGreatest {x : ℝ | (KUM.Canonical.source k n).eval (x:ℂ)=0} L) :
    L ≤ univ.fold max 0 (fun a : Outcomes (Fin k) n => ‖∑ i,P i (a i)‖) := by
  let S (a : Outcomes (Fin k) n) := ∑ i,P i (a i)
  let M : ℝ := univ.fold max 0 (fun a => ‖S a‖)
  change L ≤ M
  refine physical_selected_cap_lower k (Fintype.card_fin k) hk hn
    (by rwa [Fintype.card_fin]) hPsd hproj hP L M hL ?_
  intro a
  have hp : (S a).PosSemidef := posSemidef_sum univ fun i _ => hPsd i (a i)
  have hM : ‖S a‖ ≤ M := (le_fold_max ‖S a‖).mpr (Or.inr ⟨a,mem_univ _,le_rfl⟩)
  have hnorm : 0 ≤ M := (norm_nonneg (S a)).trans hM
  have hle := (CStarAlgebra.norm_le_iff_le_algebraMap (S a) hnorm hp.nonneg).mp hM
  rw [Algebra.algebraMap_eq_smul_one] at hle
  exact (sub_nonneg.mpr hle : 0 ≤ M • (1 : Matrix (Fin d) (Fin d) ℂ)-S a).posSemidef

end KUM.Gram
