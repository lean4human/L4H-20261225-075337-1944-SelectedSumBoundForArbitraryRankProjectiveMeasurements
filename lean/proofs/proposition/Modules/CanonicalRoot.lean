import CanonicalPolynomial
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Positivity

open Polynomial

namespace KUM.Canonical

theorem polynomial_monic_degree (n : ℕ) (t : ℝ) (ht : t*(n:ℝ)=1) (m : ℕ) :
    IsMonicOfDegree (polynomial n t m) m := by
  induction m with
  | zero => simp [polynomial_zero]
  | succ m ih =>
    rw [recurrence_succ n t ht]
    have hlin : IsMonicOfDegree (X+C (t*(m:ℝ))) 1 :=
      ⟨natDegree_X_add_C _, monic_X_add_C _⟩
    have hmain := hlin.mul ih
    have hdeg : (C t*(X+1)*(polynomial n t m).derivative).natDegree < m+1 := by
      by_cases hm : m=0
      · subst m
        simp [polynomial_zero]
      have he : (C t*(X+1:ℝ[X])).natDegree ≤ 1 := by
        apply (natDegree_C_mul_le _ _).trans
        simpa only [C_1] using (natDegree_X_add_C (1:ℝ)).le
      have hd := natDegree_derivative_le (polynomial n t m)
      rw [ih.natDegree_eq] at hd
      exact natDegree_mul_le.trans_lt (by omega)
    have hlt : (C t*(X+1)*(polynomial n t m).derivative).natDegree <
        ((X+C (t*(m:ℝ)))*polynomial n t m).natDegree := by
      rw [hmain.natDegree_eq]
      omega
    refine ⟨?_,hmain.monic.sub_of_left ?_⟩
    · rw [natDegree_sub_eq_left_of_natDegree_lt hlt,hmain.natDegree_eq]
      omega
    · exact degree_lt_degree hlt

/-- The largest real root exists for each positive size. Each smaller
polynomial is strictly positive there and everywhere to its right. -/
theorem largest_root (n : ℕ) (t : ℝ) (ht : 0 < t) (htn : t*(n:ℝ)=1) :
    ∀ m, 1 ≤ m → ∃ z : ℝ, 0 ≤ z ∧ (polynomial n t m).IsRoot z ∧
      (∀ y, (polynomial n t m).IsRoot y → y ≤ z) ∧
      (∀ j < m, ∀ y, z ≤ y → 0 < (polynomial n t j).eval y) := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro _
    by_cases hm : m=0
    · subst m
      refine ⟨0,le_rfl,by simp [IsRoot,polynomial_one n t htn],?_,?_⟩
      · intro y hy
        simpa [IsRoot,polynomial_one n t htn] using hy.le
      · intro j hj y _
        have h0 : j=0 := by omega
        simp [h0,polynomial_zero]
    have hm1 : 1 ≤ m := by omega
    obtain ⟨z, hz, hroot, hmax, hbelow⟩ := ih hm1
    let q := polynomial n t (m+1)
    have hmz : (polynomial n t m).eval z=0 := hroot
    have hmd : 0 < (polynomial n t m).derivative.eval z := by
      obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
      rw [derivative_succ,eval_mul,eval_C]
      exact mul_pos (by positivity) (hbelow _ (by omega) _ le_rfl)
    have hneg : q.eval z < 0 := by
      dsimp only [q]
      rw [recurrence_succ n t htn,eval_sub,eval_mul,eval_mul,eval_mul,eval_add,eval_X,eval_C,hmz,
        mul_zero,zero_sub,eval_add,eval_X,eval_one,eval_C,neg_lt_zero]
      exact mul_pos (mul_pos ht (by linarith)) hmd
    have hq := polynomial_monic_degree n t htn (m+1)
    have hqlead : 0 ≤ q.leadingCoeff := by rw [hq.leadingCoeff_eq]; exact zero_le_one
    obtain ⟨r, hr, hzr⟩ : ∃ r, q.IsRoot r ∧ z ≤ r := by
      by_contra! h
      exact hneg.not_gt (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg h hqlead)
    obtain ⟨y, hy⟩ := (finite_setOfPred_isRoot hq.monic.ne_zero).exists_maximal ⟨r,hr⟩
    have hmax' : ∀ w, q.IsRoot w → w ≤ y := fun w hw => le_of_not_gt (fun h => h.not_ge (hy.2 hw h.le))
    have hzy : z < y := by
      refine lt_of_le_of_ne (hzr.trans (hmax' r hr)) ?_
      rintro rfl
      exact hneg.ne hy.1
    refine ⟨y,hz.trans hzy.le,hy.1,hmax',?_⟩
    intro j hj w hw
    by_cases hjm : j=m
    · subst j
      apply zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      · exact fun u hu => (hmax u hu).trans_lt (hzy.trans_le hw)
      · rw [(polynomial_monic_degree n t htn m).leadingCoeff_eq]
        exact zero_le_one
    · exact hbelow j (by omega) w (hzy.le.trans hw)

end KUM.Canonical
