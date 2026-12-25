import PVMMeans
import Mathlib.Data.Nat.Cast.Basic

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

abbrev MarkedChoices (κ : Type*) [Fintype κ] [DecidableEq κ] (m n : ℕ) :=
  (Σ s : Layer κ (m+1), Inside s) × Outcomes κ n

noncomputable def markedWeight (m : ℕ) : ℝ :=
  (Fintype.card (MarkedChoices κ m n):ℝ)⁻¹

theorem sum_markedWeight {m : ℕ} (hn : 0 < n) (hm : m < Fintype.card κ) :
    0 < markedWeight (κ:=κ) (n:=n) m := by
  obtain ⟨s⟩ := layer_nonempty (κ:=κ) (m+1) (by omega)
  obtain ⟨i⟩ := inside_nonempty s
  let : Nonempty (MarkedChoices κ m n) := ⟨(⟨s,i⟩,fun _ => ⟨0,hn⟩)⟩
  unfold markedWeight
  positivity

theorem weighted_marked (m : ℕ)
    (f : (s : Layer κ (m+1)) → Inside s → Outcomes κ n → ℝ) :
    (∑ c : MarkedChoices κ m n, markedWeight (κ:=κ) (n:=n) m * f c.1.1 c.1.2 c.2) =
      markedAverage m n f := by
  unfold markedWeight markedAverage average
  rw [← mul_sum, ← div_eq_inv_mul, Fintype.sum_prod_type,Fintype.sum_sigma,
    Fintype.card_prod,Fintype.card_sigma]
  simp_rw [card_inside, sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,← sum_div,div_div]
  rw [mul_comm (Fintype.card (Outcomes κ n):ℝ) ((m:ℝ)+1)]
  apply congrArg (fun d : ℝ => _ / d)
  rw [Nat.cast_id]
  ring

omit [DecidableEq H] in
theorem singleton_trace (s : Layer κ 1) (a : Outcomes κ n) (z : ℝ) :
    resolventTrace F 1 z s a =
      z⁻¹ * (∑ i : Inside s,(F.rank i.val (a i.val):ℝ)) := by
  have hG : (concat F s (restrict s a))ᴴ * concat F s (restrict s a)=1 := by
    obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp (card_inside s)
    ext u v
    rcases u with ⟨i,u⟩
    rcases v with ⟨i',v⟩
    have hsame : i'=i := (hj i').trans (hj i).symm
    subst i'
    have h := congrArg (fun M : Matrix (Fin (F.rank i.val (a i.val)))
        (Fin (F.rank i.val (a i.val))) ℂ => M u v) (F.orthonormal i.val (a i.val))
    have hiff : ((⟨i,u⟩ : Cols F s (restrict s a))=⟨i,v⟩) ↔ u=v := by
      constructor
      · intro he
        exact Fin.ext (congrArg (fun t => t.2.val) he)
      · rintro rfl
        rfl
    simp only [Matrix.mul_apply,conjTranspose_apply,concat,one_apply,hiff]
    exact h
  have he : shifted F s (restrict s a) z=(z:ℂ) • 1 := by
    rw [shifted,hG,add_smul,one_smul,add_sub_cancel_right]
  have hinv : (((z:ℂ) • 1 : Matrix (Cols F s (restrict s a)) (Cols F s (restrict s a)) ℂ)⁻¹) =
      ((z:ℂ)⁻¹) • 1 := by
    by_cases h : (z:ℂ)=0
    · simp [h, Matrix.inv_zero]
    · apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ h,one_smul]
  rw [resolventTrace,he,hinv,trace_smul,trace_one,smul_eq_mul,
    ← Complex.ofReal_inv,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re,
    card_cols,Nat.cast_sum]

theorem resolventMean_one (z : ℝ) (hn : 0 < n) (hd : 0 < Fintype.card H)
    (hk : 0 < Fintype.card κ) (hP : ∀ i, ∑ b,P i b=1) :
    resolventMean F 1 z=z⁻¹ := by
  have hp : 0 < (Fintype.card H:ℝ)/(n:ℝ) := by positivity
  let : Nonempty (Layer κ 1) := layer_nonempty 1 hk
  unfold resolventMean layerAverage
  have he (s : Layer κ 1) : average (resolventTrace F 1 z s) = z⁻¹*((1:ℝ)*((Fintype.card H:ℝ)/n)) := by
    have heq : resolventTrace F 1 z s = fun a => z⁻¹ * (∑ i : Inside s,(F.rank i.val (a i.val):ℝ)) :=
      funext fun a => singleton_trace F s a z
    rw [heq]
    rw [average_mul, average_selected_rank s n hn F.rank (Fintype.card H) (rank_sum F hP), Nat.cast_one]
  simp_rw [he]
  rw [one_mul,average_const,mul_div_cancel_right₀ _ hp.ne']

end KUM.Gram
