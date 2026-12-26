import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset

namespace KUM.InverseJensen

variable {ι : Type*} [Fintype ι]

/-- Subtract the tangent at the weighted mean. The identity is exact. -/
theorem reciprocal_gap (w x : ι → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hx : ∀ i, 0 < x i) (hW : ∑ i,w i=1) (hm : ∑ i,w i*x i=μ) :
    (∑ i,w i*(x i)⁻¹)-μ⁻¹ =
      ∑ i,w i*((x i-μ)^2/(x i*μ^2)) := by
  have he (i : ι) :
      (x i-μ)^2/(x i*μ^2) = ((x i)⁻¹-μ⁻¹)+(x i-μ)/μ^2 := by
    have hxi := (hx i).ne'
    have hμ0 := hμ.ne'
    field_simp
    ring
  simp_rw [he,mul_add,← mul_div_assoc,mul_sub]
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,sum_sub_distrib,← sum_mul,← sum_mul,hW,hm]
  ring

theorem reciprocal_jensen (w x : ι → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hW : ∑ i,w i=1)
    (hm : ∑ i,w i*x i=μ) :
    μ⁻¹ ≤ ∑ i,w i*(x i)⁻¹ := by
  apply sub_nonneg.mp
  rw [reciprocal_gap w x μ hμ hx hW hm]
  exact sum_nonneg fun i _ =>
    mul_nonneg (hw i) (div_nonneg (sq_nonneg _) (by positivity [(hx i).le]))

theorem reciprocal_equality_iff (w x : ι → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (hW : ∑ i,w i=1)
    (hm : ∑ i,w i*x i=μ) :
    (∑ i,w i*(x i)⁻¹)=μ⁻¹ ↔ ∀ i,x i=μ := by
  constructor
  · intro h i
    have hg := reciprocal_gap w x μ hμ hx hW hm
    rw [h,sub_self] at hg
    have hnonneg (i : ι) : 0 ≤ w i*((x i-μ)^2/(x i*μ^2)) :=
      mul_nonneg (hw i).le (div_nonneg (sq_nonneg _) (by positivity [(hx i).le]))
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hg.symm i (mem_univ i)
    by_contra! hn
    have hh : 0 < w i*((x i-μ)^2/(x i*μ^2)) := by
      have hq : 0 < (x i-μ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      exact mul_pos (hw i) (div_pos hq (by positivity [(hx i)]))
    exact hh.ne' hi
  · intro hi
    simp_rw [hi,← Finset.sum_mul,hW,one_mul]

/-- Each eigenvalue in a rank-r block has the same weight as that block,
divided by the mean rank. A rank-zero block contributes no terms. -/
noncomputable def rankWeight (p : ι → ℝ) (r : ι → ℕ) (meanRank : ℝ)
    (a : Σ i, Fin (r i)) : ℝ := p a.1/meanRank

theorem rankWeight_total (p : ι → ℝ) (r : ι → ℕ) (meanRank : ℝ)
    (hR : 0 < meanRank) (hm : ∑ i,p i*(r i:ℝ)=meanRank) :
    (∑ a : Σ i, Fin (r i),rankWeight p r meanRank a)=1 := by
  rw [Fintype.sum_sigma]
  simp only [rankWeight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← mul_div_assoc,mul_comm (_:ℝ) (p _),← Finset.sum_div]
  rw [hm,div_self hR.ne']

theorem rank_reciprocal_jensen (p : ι → ℝ) (r : ι → ℕ) (meanRank : ℝ)
    (x : (Σ i, Fin (r i)) → ℝ) (μ : ℝ)
    (hp : ∀ i, 0 < p i) (hR : 0 < meanRank) (hm : ∑ i,p i*(r i:ℝ)=meanRank)
    (hx : ∀ a, 0 < x a) (hμ : 0 < μ) (hmean : ∑ a,rankWeight p r meanRank a*x a=μ) :
    (μ⁻¹ ≤ ∑ a,rankWeight p r meanRank a*(x a)⁻¹) ∧
    ((∑ a,rankWeight p r meanRank a*(x a)⁻¹)=μ⁻¹ ↔ ∀ a,x a=μ) := by
  have hW := rankWeight_total p r meanRank hR hm
  have hw (a : Σ i, Fin (r i)) : 0 < rankWeight p r meanRank a := div_pos (hp a.1) hR
  exact ⟨reciprocal_jensen _ x μ hμ (fun a => (hw a).le) hx hW hmean,
    reciprocal_equality_iff _ x μ hμ hw hx hW hmean⟩

end KUM.InverseJensen
