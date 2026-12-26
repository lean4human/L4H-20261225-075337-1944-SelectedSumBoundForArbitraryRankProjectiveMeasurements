import RankBoundary
import SchurSpectrum

open Finset Polynomial Matrix
open scoped Matrix ComplexOrder

namespace KUM.Gram

/-- Applying the scalar recursion to the Hermitian spectra of actual
complex matrices. The two displayed mean-trace identities are inputs. -/
theorem matrix_boundary
    (n k : ℕ) (t z meanRank : ℝ) (h : ℕ → ℝ)
    (I : Fin k → Type*) [∀ m, Fintype (I m)]
    (p : (m : Fin k) → I m → ℝ) (r : (m : Fin k) → I m → ℕ)
    (C : (m : Fin k) → (i : I m) → Matrix (Fin (r m i)) (Fin (r m i)) ℂ)
    (hk : 2 ≤ k) (ht : 0 < t) (hz : 0 < z+1) (htn : t*(n:ℝ)=1)
    (hq : ∀ m < k, 0 < (KUM.Canonical.polynomial n t m).eval z)
    (hqk : (KUM.Canonical.polynomial n t k).eval z=0)
    (h₁ : h 1=z⁻¹) (hR : 0 < meanRank)
    (hp : ∀ m i, 0 < p m i)
    (hRmean : ∀ m, ∑ i,p m i*(r m i:ℝ)=meanRank)
    (hpsd : ∀ m i, (C m i).PosSemidef)
    (hpd : ∀ m : Fin k, (m:ℕ)+1 < k → ∀ i, (C m i).PosDef)
    (hmean : ∀ m : Fin k, 1 ≤ (m:ℕ) →
      (∑ i,p m i*(C m i).trace.re)/meanRank=KUM.Boundary.denominator t z m (h m))
    (hinv : ∀ m : Fin k, 1 ≤ (m:ℕ) → (m:ℕ)+1 < k →
      (∑ i,p m i*((C m i)⁻¹).trace.re)/meanRank=h ((m:ℕ)+1)/((m:ℕ)+1:ℝ)) :
    (∀ m, 1 ≤ m → m < k → h m=KUM.Boundary.reference n t z m) ∧
    (∀ m : Fin k, 1 ≤ (m:ℕ) → ∀ i,
      C m i=((((KUM.Canonical.polynomial n t ((m:ℕ)+1)).eval z /
        (KUM.Canonical.polynomial n t m).eval z):ℝ):ℂ) • 1) := by
  let spec (m : Fin k) (i : Σ a, Fin (r m a)) := (hpsd m i.1).isHermitian.eigenvalues i.2
  have he :=
    KUM.Boundary.rank_boundary n k t z meanRank h I p r spec
      hk ht hz htn hq hqk h₁ hR hp hRmean
      (fun m i => (hpsd m i.1).eigenvalues_nonneg i.2)
      (fun m hm i => (hpd m hm i.1).eigenvalues_pos i.2)
  have htr (m : Fin k) (hm : 1 ≤ (m:ℕ)) :
      (∑ i,p m i.1*spec m i)/meanRank=KUM.Boundary.denominator t z m (h m) := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    simpa only [spec, trace_re_eq_sum_spectrum ((hpsd m _).isHermitian)] using hmean m hm
  have hitr (m : Fin k) (hm : 1 ≤ (m:ℕ)) (hmk : (m:ℕ)+1 < k) :
      (∑ i,p m i.1*(spec m i)⁻¹)/meanRank=h ((m:ℕ)+1)/((m:ℕ)+1:ℝ) := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    simpa only [spec, trace_inv_re_eq_sum_reciprocal (hpd m hmk _)] using hinv m hm hmk
  obtain ⟨hh, hc⟩ := he htr hitr
  exact ⟨hh, fun m hm i =>
    matrix_eq_scalar_of_spectrum (hpsd m i).isHermitian _ (fun j => hc m hm ⟨i,j⟩)⟩

end KUM.Gram
