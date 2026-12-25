import FixedComplementTrace

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

noncomputable def resolventTrace (m : ℕ) (z : ℝ) (s : Layer κ m) (a : Outcomes κ n) : ℝ :=
  ((shifted F s (restrict s a) z)⁻¹).trace.re

noncomputable def resolventMean (m : ℕ) (z : ℝ) : ℝ :=
  layerAverage m n (resolventTrace F m z) / ((Fintype.card H:ℝ)/n)

omit [DecidableEq H] in
theorem pvm_inverse_mean (m : ℕ) (z : ℝ)
    (hD : ∀ (s : Layer κ m) (a : Outcomes κ n), (shifted F s (restrict s a) z).PosDef)
    (hG : ∀ (s : Layer κ (m+1)) (a : Outcomes κ n), (shifted F s (restrict s a) z).PosDef) :
    markedAverage m n (fun _ i a => ((complement F i a z)⁻¹).trace.re) /
        ((Fintype.card H:ℝ)/n) =
      resolventMean F (m+1) z / (m+1:ℝ) := by
  unfold resolventMean
  apply normalized_inverse_mean
  intro s a
  have he := congrArg Complex.re (sum_fixed_inverse_trace F s a z (hG s a)
    (fun i => hD (delete s i) a))
  exact (map_sum Complex.reCLM _ _).symm.trans he

theorem pvm_direct_mean (m : ℕ) (z : ℝ) (hn : 0 < n) (hd : 0 < Fintype.card H)
    (hm : m < Fintype.card κ) (hP : ∀ i, ∑ b,P i b=1)
    (hD : ∀ (s : Layer κ m) (a : Outcomes κ n), (shifted F s (restrict s a) z).PosDef) :
    markedAverage m n (fun _ i a => (complement F i a z).trace.re) /
        ((Fintype.card H:ℝ)/n) =
      KUM.Boundary.denominator (n:ℝ)⁻¹ z m (resolventMean F m z) := by
  unfold resolventMean
  apply normalized_direct_mean hn hd hm z F.rank (rank_sum F hP)
  intro s i a
  let S := extend s i
  let j : Inside S := ⟨i,mem_insert_self _ _⟩
  have hdel : delete S j=s := Subtype.ext (erase_insert i.property)
  have he := sum_fixed_complement_trace F S j a z hP (hD (delete S j) a)
  refine he.trans ?_
  change z*Fintype.card H +
    (∑ l : Inside (delete S j),(F.rank l.val (a l.val):ℝ)) -
      (z+1)*resolventTrace F m z (delete S j) a =
    z*Fintype.card H + (∑ l : Inside s,(F.rank l.val (a l.val):ℝ)) -
      (z+1)*resolventTrace F m z s a
  rw [hdel]

end KUM.Gram
