import FiniteBoundary

open Finset
open KUM.InverseJensen

namespace KUM.Boundary

/-- The block count and each block's rank can depend on the size.
A block of rank zero contributes no eigenvalue or weight. -/
theorem rank_boundary
    (n k : ℕ) (t z meanRank : ℝ) (h : ℕ → ℝ)
    (I : Fin k → Type*) [∀ m, Fintype (I m)]
    (p : (m : Fin k) → I m → ℝ) (r : (m : Fin k) → I m → ℕ)
    (x : (m : Fin k) → (Σ i, Fin (r m i)) → ℝ)
    (hk : 2 ≤ k) (ht : 0 < t) (hz : 0 < z+1) (htn : t*(n:ℝ)=1)
    (hq : ∀ m < k, 0 < (KUM.Canonical.polynomial n t m).eval z)
    (hqk : (KUM.Canonical.polynomial n t k).eval z=0)
    (h₁ : h 1=z⁻¹) (hR : 0 < meanRank)
    (hp : ∀ m i, 0 < p m i)
    (hRmean : ∀ m, ∑ i,p m i*(r m i:ℝ)=meanRank)
    (hx : ∀ m i, 0 ≤ x m i)
    (hxpos : ∀ m : Fin k, (m:ℕ)+1 < k → ∀ i, 0 < x m i)
    (hmean : ∀ m : Fin k, 1 ≤ (m:ℕ) →
      (∑ i,p m i.1*x m i)/meanRank=denominator t z m (h m))
    (hinv : ∀ m : Fin k, 1 ≤ (m:ℕ) → (m:ℕ)+1 < k →
      (∑ i,p m i.1*(x m i)⁻¹)/meanRank=h ((m:ℕ)+1)/((m:ℕ)+1:ℝ)) :
    (∀ m, 1 ≤ m → m < k → h m=reference n t z m) ∧
    (∀ m : Fin k, 1 ≤ (m:ℕ) → ∀ i,
      x m i=(KUM.Canonical.polynomial n t ((m:ℕ)+1)).eval z /
        (KUM.Canonical.polynomial n t m).eval z) := by
  refine finite_boundary n k t z h (fun m => Σ i, Fin (r m i))
    (fun m => rankWeight (p m) (r m) meanRank) x
    hk ht hz htn hq hqk h₁ (fun m i => div_pos (hp m i.1) hR)
    (fun m => rankWeight_total _ _ _ hR (hRmean m)) hx hxpos ?_ ?_
  · intro m hm
    simpa only [rankWeight, div_mul_eq_mul_div, ← Finset.sum_div] using hmean m hm
  · intro m hm hmk
    simpa only [rankWeight, div_mul_eq_mul_div, ← Finset.sum_div] using hinv m hm hmk

end KUM.Boundary
