import BoundaryRecursion

open Finset Polynomial
open KUM.InverseJensen

namespace KUM.Boundary

/-- All proper lists are positive; the top list is only required to be
nonnegative. The transition indexed by m produces the list at size m+1. -/
theorem finite_boundary
    (n k : ℕ) (t z : ℝ) (h : ℕ → ℝ)
    (S : Fin k → Type*) [∀ m, Fintype (S m)]
    (w x : (m : Fin k) → S m → ℝ)
    (hk : 2 ≤ k) (ht : 0 < t) (hz : 0 < z+1) (htn : t*(n:ℝ)=1)
    (hq : ∀ m < k, 0 < (KUM.Canonical.polynomial n t m).eval z)
    (hqk : (KUM.Canonical.polynomial n t k).eval z=0)
    (h₁ : h 1=z⁻¹)
    (hw : ∀ m i, 0 < w m i)
    (hW : ∀ m, ∑ i,w m i=1)
    (hx : ∀ m i, 0 ≤ x m i)
    (hp : ∀ m : Fin k, (m:ℕ)+1 < k → ∀ i, 0 < x m i)
    (hmean : ∀ m : Fin k, 1 ≤ (m:ℕ) →
      ∑ i,w m i*x m i=denominator t z m (h m))
    (hinv : ∀ m : Fin k, 1 ≤ (m:ℕ) → (m:ℕ)+1 < k →
      ∑ i,w m i*(x m i)⁻¹=h ((m:ℕ)+1)/((m:ℕ)+1:ℝ)) :
    (∀ m, 1 ≤ m → m < k → h m=reference n t z m) ∧
    (∀ m : Fin k, 1 ≤ (m:ℕ) → ∀ i,
      x m i=(KUM.Canonical.polynomial n t ((m:ℕ)+1)).eval z /
        (KUM.Canonical.polynomial n t m).eval z) := by
  have d_id (m : ℕ) (hm : m < k) :
      denominator t z m (reference n t z m) =
        (KUM.Canonical.polynomial n t (m+1)).eval z /
          (KUM.Canonical.polynomial n t m).eval z :=
    (canonical_denominator n t z htn m (hq m hm).ne').symm
  have d_pos (m : Fin k) (hm : 1 ≤ (m:ℕ)) (hmk : (m:ℕ)+1 < k) :
      0 < denominator t z m (h m) := by
    rw [← hmean m hm]
    obtain ⟨i, hi⟩ : ∃ i : S m, i ∈ (univ : Finset (S m)) := by
      by_contra! he
      have hzsum : (∑ i,w m i)=0 := sum_eq_zero fun i hi => (he i hi).elim
      linarith [hW m]
    exact sum_pos' (fun j _ => mul_nonneg (hw m j).le (hx m j))
      ⟨i, hi, mul_pos (hw m i) (hp m hmk i)⟩
  have next_lower (m : Fin k) (hm : 1 ≤ (m:ℕ)) (hmk : (m:ℕ)+1 < k) :
      ((m:ℕ)+1:ℝ)/denominator t z m (h m) ≤ h ((m:ℕ)+1) := by
    have hj := reciprocal_jensen (w m) (x m) _ (d_pos m hm hmk)
      (fun i => (hw m i).le) (hp m hmk) (hW m) (hmean m hm)
    rw [hinv m hm hmk] at hj
    have hn : 0 < ((m:ℕ)+1:ℝ) := by positivity
    rw [le_div_iff₀ hn] at hj
    simpa only [div_eq_mul_inv, mul_comm] using hj
  have R : ProperSteps k t z h (reference n t z) := by
    refine ⟨h₁.trans (reference_one n t z htn).symm, ?_, ?_, ?_, ?_⟩
    · intro m hm hmk
      exact d_pos ⟨m, by omega⟩ hm hmk
    · intro m _ hmk
      rw [d_id m (by omega)]
      exact div_pos (hq (m+1) hmk) (hq m (by omega))
    · intro m hm hmk
      exact next_lower ⟨m, by omega⟩ hm hmk
    · intro m _ hmk
      exact reference_succ n t z htn m (hq m (by omega)).ne' (hq (m+1) hmk).ne'
  let top : Fin k := ⟨k-1, by omega⟩
  have htop : 1 ≤ (top:ℕ) := by dsimp [top]; omega
  have htopEq : (top:ℕ)+1=k := by dsimp [top]; omega
  have htnonneg : 0 ≤ denominator t z top (h top) := by
    rw [← hmean top htop]
    exact sum_nonneg fun i _ => mul_nonneg (hw top i).le (hx top i)
  have hrefzero : denominator t z top (reference n t z top)=0 := by
    rw [d_id top top.isLt, htopEq, hqk, zero_div]
  obtain ⟨hzero, hsame, hjensen⟩ := boundary_rigidity hk R ht hz htnonneg hrefzero
  refine ⟨hsame, ?_⟩
  intro m hm i
  rw [← d_id m m.isLt, ← hsame m hm m.isLt]
  by_cases hmk : (m:ℕ)+1 < k
  · have hn : 0 < ((m:ℕ)+1:ℝ) := by positivity
    have hj := hjensen m hm hmk
    exact (reciprocal_equality_iff (w m) (x m) _ (d_pos m hm hmk)
      (hw m) (hp m hmk) (hW m) (hmean m hm)).mp (by
        rw [hinv m hm hmk, hj, ← one_div]
        have hd := (d_pos m hm hmk).ne'
        field_simp) i
  · have he : m=top := Fin.ext (by dsimp [top]; have := m.isLt; omega)
    subst m
    rw [hzero]
    have hs := (hmean top htop).trans hzero
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw top j).le (hx top j))).mp
      hs i (mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_left (hw top i).ne'

end KUM.Boundary
