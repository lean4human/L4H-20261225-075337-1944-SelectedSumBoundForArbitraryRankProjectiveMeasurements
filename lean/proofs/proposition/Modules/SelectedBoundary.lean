import MatrixBoundary
import SourceRoot

open Finset Polynomial Matrix
open scoped Matrix ComplexOrder

namespace KUM.Gram

/-- At the largest real zero of the source polynomial, the two marked
trace identities force every proper complement to be a specified scalar
matrix and every full complement to vanish. Some full block has positive
rank, so an everywhere positive definite full list is impossible. -/
theorem selected_boundary
    (n k : ℕ) (lam meanRank : ℝ) (h : ℕ → ℝ)
    (I : Fin k → Type*) [∀ m, Fintype (I m)]
    (p : (m : Fin k) → I m → ℝ) (r : (m : Fin k) → I m → ℕ)
    (C : (m : Fin k) → (i : I m) → Matrix (Fin (r m i)) (Fin (r m i)) ℂ)
    (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hlam : IsGreatest {y : ℝ | (KUM.Canonical.source k n).eval (y:ℂ)=0} lam)
    (h₁ : h 1=(lam-1)⁻¹) (hR : 0 < meanRank)
    (hp : ∀ m i, 0 < p m i)
    (hRmean : ∀ m, ∑ i,p m i*(r m i:ℝ)=meanRank)
    (hpsd : ∀ m i, (C m i).PosSemidef)
    (hpd : ∀ m : Fin k, (m:ℕ)+1 < k → ∀ i, (C m i).PosDef)
    (hmean : ∀ m : Fin k, 1 ≤ (m:ℕ) →
      (∑ i,p m i*(C m i).trace.re)/meanRank =
        KUM.Boundary.denominator (n:ℝ)⁻¹ (lam-1) m (h m))
    (hinv : ∀ m : Fin k, 1 ≤ (m:ℕ) → (m:ℕ)+1 < k →
      (∑ i,p m i*((C m i)⁻¹).trace.re)/meanRank=h ((m:ℕ)+1)/((m:ℕ)+1:ℝ)) :
    (∀ m, 1 ≤ m → m < k → h m=KUM.Boundary.reference n (n:ℝ)⁻¹ (lam-1) m) ∧
    (∀ m : Fin k, 1 ≤ (m:ℕ) → ∀ i,
      C m i=Complex.ofReal
        ((KUM.Canonical.polynomial n (n:ℝ)⁻¹ ((m:ℕ)+1)).eval (lam-1) /
          (KUM.Canonical.polynomial n (n:ℝ)⁻¹ m).eval (lam-1)) • 1) ∧
    ∃ m : Fin k, (m:ℕ)+1=k ∧ ∃ i : I m, 0 < r m i ∧ ¬ (C m i).PosDef := by
  obtain ⟨L,hL,hLpos,hqk,hq⟩ := KUM.Canonical.root_parameter k n hk hn
  have he := hL.unique hlam
  subst L
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := inv_pos.mpr hnpos
  have hz : 0 < (lam-1)+1 := by linarith
  obtain ⟨hh,hC⟩ := matrix_boundary n k (n:ℝ)⁻¹ (lam-1) meanRank h I p r C
    hk ht hz (inv_mul_cancel₀ hnpos.ne') hq hqk h₁ hR hp hRmean hpsd hpd hmean hinv
  refine ⟨hh,hC,?_⟩
  let m : Fin k := ⟨k-1, by omega⟩
  have hm : (m:ℕ)+1=k := by dsimp [m]; omega
  refine ⟨m,hm,?_⟩
  have hm₁ : 1 ≤ (m:ℕ) := by omega
  obtain ⟨i,hi⟩ : ∃ i : I m, 0 < r m i := by
    by_contra! hnone
    have hsum : (∑ i,p m i*(r m i:ℝ))=0 := by
      apply sum_eq_zero
      intro i _
      have hi : r m i=0 := Nat.eq_zero_of_le_zero (hnone i)
      simp [hi]
    exact hR.ne' ((hRmean m).symm.trans hsum)
  refine ⟨i,hi,?_⟩
  rw [hC m hm₁ i,hm,hqk,zero_div,Complex.ofReal_zero,zero_smul]
  intro hc
  have hbad := hc.diag_pos (i:= (⟨0,hi⟩ : Fin (r m i)))
  exact (lt_irrefl (0:ℂ)) hbad

end KUM.Gram
