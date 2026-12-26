import CanonicalPolynomial
import InverseJensen

open Finset Polynomial
open KUM.InverseJensen

namespace KUM.Boundary

/-- At a single parameter, the index m labels a set of m+1 settings. -/
def denominator (t z : ℝ) (m : ℕ) (h : ℝ) : ℝ := z+t*m-t*(z+1)*h

theorem canonical_denominator (n : ℕ) (t z : ℝ) (ht : t*(n:ℝ)=1) (m : ℕ)
    (hm : (KUM.Canonical.polynomial n t m).eval z ≠ 0) :
    (KUM.Canonical.polynomial n t (m+1)).eval z/(KUM.Canonical.polynomial n t m).eval z =
      denominator t z m ((KUM.Canonical.polynomial n t m).derivative.eval z /
        (KUM.Canonical.polynomial n t m).eval z) := by
  rw [KUM.Canonical.recurrence_succ n t ht m,denominator]
  simp only [eval_sub,eval_mul,eval_add,eval_X,eval_C,eval_one]
  field_simp

noncomputable def reference (n : ℕ) (t z : ℝ) (m : ℕ) : ℝ :=
  (KUM.Canonical.polynomial n t m).derivative.eval z /
    (KUM.Canonical.polynomial n t m).eval z

theorem reference_succ (n : ℕ) (t z : ℝ) (ht : t*(n:ℝ)=1) (m : ℕ)
    (hm : (KUM.Canonical.polynomial n t m).eval z ≠ 0)
    (hs : (KUM.Canonical.polynomial n t (m+1)).eval z ≠ 0) :
    reference n t z (m+1)=(m+1:ℝ)/(denominator t z m (reference n t z m)) := by
  change _ = (m+1:ℝ) / denominator t z m ((_ : ℝ[X]).derivative.eval z / (_ : ℝ[X]).eval z)
  rw [reference,KUM.Canonical.derivative_succ,eval_mul,eval_C,
    ← canonical_denominator n t z ht m hm]
  field_simp

theorem reference_one (n : ℕ) (t z : ℝ) (ht : t*(n:ℝ)=1) :
    reference n t z 1=z⁻¹ := by
  simp [reference,KUM.Canonical.polynomial_one n t ht]

/-- The forward inequality and the strictness needed when running it backwards. -/
theorem comparison_step {t z h H next : ℝ} {m : ℕ}
    (ht : 0 < t) (hz : 0 < z+1) (hle : H ≤ h)
    (hp : 0 < denominator t z m h) (_hP : 0 < denominator t z m H)
    (hj : (m+1:ℝ)/(denominator t z m h) ≤ next) :
    (m+1:ℝ)/(denominator t z m H) ≤ next ∧
      (next=(m+1:ℝ)/(denominator t z m H) →
        h=H ∧ next=(m+1:ℝ)/(denominator t z m h)) := by
  have he : denominator t z m h ≤ denominator t z m H := by
    unfold denominator
    linarith [mul_nonneg (mul_nonneg ht.le hz.le) (sub_nonneg.mpr hle)]
  have hmul : 0 < (m+1:ℝ) := by positivity
  have hi := div_le_div_of_nonneg_left hmul.le hp he
  refine ⟨hi.trans hj,?_⟩
  intro hr
  have hd := le_antisymm hi (hr ▸ hj)
  have hde : denominator t z m h = denominator t z m H := by
    by_contra hn
    have hs := div_lt_div_of_pos_left hmul hp (lt_of_le_of_ne he hn)
    exact hs.ne hd
  have hh : h=H := by
    unfold denominator at hde
    by_contra hn
    have hs := mul_pos (mul_pos ht hz) (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hn)))
    nlinarith
  exact ⟨hh,hr.trans hd⟩

/-- The boundary step permits a zero full-size Schur complement. -/
theorem zero_boundary {t z h H : ℝ} {m : ℕ}
    (ht : 0 < t) (hz : 0 < z+1) (hle : H ≤ h)
    (hc : 0 ≤ denominator t z m h) (hC : denominator t z m H=0) :
    h=H ∧ denominator t z m h=0 := by
  have hd : denominator t z m h ≤ denominator t z m H := by
    unfold denominator
    linarith [mul_nonneg (mul_nonneg ht.le hz.le) (sub_nonneg.mpr hle)]
  rw [hC] at hd
  have he := le_antisymm hd hc
  refine ⟨?_,he⟩
  by_contra hn
  have hs := mul_pos (mul_pos ht hz) (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hn)))
  unfold denominator at he hC
  nlinarith

structure ProperSteps (k : ℕ) (t z : ℝ) (h H : ℕ → ℝ) : Prop where
  first : h 1=H 1
  pos : ∀ m, 1 ≤ m → m+1 < k → 0 < denominator t z m (h m)
  ref_pos : ∀ m, 1 ≤ m → m+1 < k → 0 < denominator t z m (H m)
  next_lower : ∀ m, 1 ≤ m → m+1 < k → (m+1:ℝ)/denominator t z m (h m) ≤ h (m+1)
  ref_next : ∀ m, 1 ≤ m → m+1 < k → H (m+1)=(m+1:ℝ)/denominator t z m (H m)

theorem proper_lower {k : ℕ} {t z : ℝ} {h H : ℕ → ℝ}
    (R : ProperSteps k t z h H) (ht : 0 < t) (hz : 0 < z+1) :
    ∀ m, 1 ≤ m → m < k → H m ≤ h m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro h₁ hk
    by_cases hm : m=0
    · subst m
      exact R.first.symm.le
    have hm₁ : 1 ≤ m := by omega
    obtain ⟨he,_⟩ := comparison_step (m:=m) ht hz (ih hm₁ (by omega))
      (R.pos m hm₁ hk) (R.ref_pos m hm₁ hk) (R.next_lower m hm₁ hk)
    rw [R.ref_next m hm₁ hk]
    exact he

theorem boundary_rigidity {k : ℕ} {t z : ℝ} {h H : ℕ → ℝ}
    (hk : 2 ≤ k) (R : ProperSteps k t z h H) (ht : 0 < t) (hz : 0 < z+1)
    (hc : 0 ≤ denominator t z (k-1) (h (k-1)))
    (hC : denominator t z (k-1) (H (k-1))=0) :
    denominator t z (k-1) (h (k-1))=0 ∧
      (∀ m, 1 ≤ m → m < k → h m=H m) ∧
      (∀ m, 1 ≤ m → m+1 < k →
        h (m+1)=(m+1:ℝ)/denominator t z m (h m)) := by
  have hl := proper_lower R ht hz
  obtain ⟨he,hzero⟩ := zero_boundary ht hz (hl (k-1) (by omega) (by omega)) hc hC
  have prev (m : ℕ) (hm₁ : 1 ≤ m) (hmk : m+1 < k) (hn : h (m+1)=H (m+1)) :
      h m=H m ∧ h (m+1)=(m+1:ℝ)/denominator t z m (h m) := by
    obtain ⟨_,hi⟩ := comparison_step (m:=m) ht hz (hl m hm₁ (by omega))
      (R.pos m hm₁ hmk) (R.ref_pos m hm₁ hmk) (R.next_lower m hm₁ hmk)
    exact hi (hn.trans (R.ref_next m hm₁ hmk))
  have hall : ∀ m, 1 ≤ m → m < k → h m=H m := by
    have Hback : ∀ j, j+1 < k → h (k-1-j)=H (k-1-j) := by
      intro j
      induction j with
      | zero => intro _; simpa only [Nat.sub_zero] using he
      | succ j ih =>
        intro hj
        have hnext : k-1-(j+1)+1=k-1-j := by omega
        exact (prev (k-1-(j+1)) (by omega) (by omega) (by rw [hnext]; exact ih (by omega))).1
    intro m hm₁ hmk
    have hidx : k-1-(k-1-m)=m := by omega
    rw [← hidx]
    exact Hback (k-1-m) (by omega)
  exact ⟨hzero,hall,fun m hm₁ hmk => (prev m hm₁ hmk (hall (m+1) (by omega) hmk)).2⟩

end KUM.Boundary
