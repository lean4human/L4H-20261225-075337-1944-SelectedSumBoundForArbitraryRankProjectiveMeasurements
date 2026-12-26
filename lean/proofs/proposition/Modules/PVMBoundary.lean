import PVMWeights
import SelectedBoundary

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

/-- All scalar inputs of the boundary comparison follow from the literal
projection blocks and their finite averages. -/
theorem pvm_boundary (k : ℕ) (hk : Fintype.card κ=k) (hk₂ : 2 ≤ k) (hn : 2 ≤ n)
    (hd : 0 < Fintype.card H) (hP : ∀ i, ∑ b,P i b=1) (lam : ℝ)
    (hlam : IsGreatest {x : ℝ | (KUM.Canonical.source k n).eval (x:ℂ)=0} lam)
    (hD : ∀ m < k, ∀ (s : Layer κ m) (a : Outcomes κ n),
      (shifted F s (restrict s a) (lam-1)).PosDef)
    (hG : ∀ m ≤ k, ∀ (s : Layer κ m) (a : Outcomes κ n),
      (shifted F s (restrict s a) (lam-1)).PosSemidef) :
    (∀ (m : Fin k), 1 ≤ (m:ℕ) → ∀ (s : Layer κ ((m:ℕ)+1)) (i : Inside s)
      (a : Outcomes κ n), complement F i a (lam-1) =
        Complex.ofReal
          ((KUM.Canonical.polynomial n (n:ℝ)⁻¹ ((m:ℕ)+1)).eval (lam-1) /
            (KUM.Canonical.polynomial n (n:ℝ)⁻¹ (m:ℕ)).eval (lam-1)) • 1) ∧
    ∃ (s : Layer κ k) (i : Inside s) (a : Outcomes κ n),
      0 < F.rank i.val (a i.val) ∧ ¬ (shifted F s (restrict s a) (lam-1)).PosDef := by
  let z := lam-1
  let I (m : Fin k) := MarkedChoices κ (m:ℕ) n
  let p (m : Fin k) (_ : I m) := markedWeight (κ:=κ) (n:=n) m
  let r (m : Fin k) (c : I m) := F.rank c.1.2.val (c.2 c.1.2.val)
  let C (m : Fin k) (c : I m) := complement F c.1.2 c.2 z
  have hdim : 0 < (Fintype.card H:ℝ)/(n:ℝ) := by positivity
  have hpos (m : Fin k) : 0 < markedWeight (κ:=κ) (n:=n) (m:ℕ) :=
    sum_markedWeight (by omega) (by rw [hk]; exact m.isLt)
  have hRank (m : Fin k) : ∑ c,p m c*(r m c:ℝ)=(Fintype.card H:ℝ)/n := by
    dsimp only [p,r,I]
    rw [weighted_marked (κ:=κ) (n:=n) m (fun _ i a => (F.rank i.val (a i.val):ℝ))]
    exact marked_rank (by omega) (by rw [hk]; exact m.isLt) F.rank (rank_sum F hP)
  have hPSD (m : Fin k) (c : I m) : (C m c).PosSemidef := by
    dsimp only [C]
    apply schur_psd _ _ (hD (m:ℕ) m.isLt (delete c.1.1 c.1.2) c.2)
    rw [← shifted_blocks F c.1.2 c.2 z]
    exact (hG ((m:ℕ)+1) (by omega) c.1.1 c.2).submatrix _
  have hPD (m : Fin k) (hm : (m:ℕ)+1 < k) (c : I m) : (C m c).PosDef := by
    dsimp only [C]
    apply schur_posDef _ _ (hD (m:ℕ) m.isLt (delete c.1.1 c.1.2) c.2)
    rw [← shifted_blocks F c.1.2 c.2 z]
    exact (hD ((m:ℕ)+1) hm c.1.1 c.2).submatrix (cornerIndex F c.1.2 c.2).injective
  have hmean (m : Fin k) :
      (∑ c,p m c*(C m c).trace.re)/((Fintype.card H:ℝ)/n) =
        KUM.Boundary.denominator (n:ℝ)⁻¹ z m (resolventMean F m z) := by
    dsimp only [p,C,I]
    rw [weighted_marked (κ:=κ) (n:=n) m (fun _ i a => (complement F i a z).trace.re)]
    exact pvm_direct_mean F m z (by omega) hd (by rw [hk]; exact m.isLt) hP (hD m m.isLt)
  have hinv (m : Fin k) (hm : (m:ℕ)+1 < k) :
      (∑ c,p m c*((C m c)⁻¹).trace.re)/((Fintype.card H:ℝ)/n) =
        resolventMean F ((m:ℕ)+1) z / ((m:ℕ)+1:ℝ) := by
    dsimp only [p,C,I]
    rw [weighted_marked (κ:=κ) (n:=n) m (fun _ i a => ((complement F i a z)⁻¹).trace.re)]
    exact pvm_inverse_mean F m z (hD m m.isLt) (hD ((m:ℕ)+1) hm)
  obtain ⟨_, hC, m, hm, c, hr, hc⟩ :=
    selected_boundary n k lam ((Fintype.card H:ℝ)/n) (fun j => resolventMean F j z)
      I p r C hn hk₂ hlam (resolventMean_one F z (by omega) hd (by omega) hP)
      hdim (fun m _ => hpos m) hRank hPSD hPD (fun m _ => hmean m)
      (fun m _ hm => hinv m hm)
  refine ⟨fun m hm s i a => hC m hm (⟨s,i⟩,a),?_⟩
  have he (l : ℕ) (s : Layer κ l) (i : Inside s) (a : Outcomes κ n)
      (h : 0 < F.rank i.val (a i.val))
      (hnpd : ¬ (shifted F s (restrict s a) z).PosDef) :
      ∃ (s : Layer κ l) (i : Inside s) (a : Outcomes κ n),
        0 < F.rank i.val (a i.val) ∧ ¬ (shifted F s (restrict s a) z).PosDef := ⟨s,i,a,h,hnpd⟩
  rw [← hm]
  apply he ((m:ℕ)+1) c.1.1 c.1.2 c.2 hr
  intro hfull
  apply hc
  dsimp only [C]
  apply schur_posDef _ _ (hD (m:ℕ) m.isLt (delete c.1.1 c.1.2) c.2)
  rw [← shifted_blocks F c.1.2 c.2 z]
  exact hfull.submatrix (cornerIndex F c.1.2 c.2).injective

end KUM.Gram
