import MarkedCorner

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}
variable (F : RangeFactors P)

omit [Fintype H] [DecidableEq H] in
theorem restrict_update_deleted {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (b : Fin n) :
    restrict (delete s i) (Function.update a i.val b) = restrict (delete s i) a := by
  funext j
  exact Function.update_of_ne (mem_erase.mp j.property).1 b a

omit [DecidableEq H] in
theorem complement_eq_rectangular {m : ℕ} {s : Layer κ (m+1)}
    (i : Inside s) (a : Outcomes κ n) (z : ℝ) :
    let V := concat F (delete s i) (restrict (delete s i) a)
    let W := F.col i.val (a i.val)
    let R := (shifted F (delete s i) (restrict (delete s i) a) z)⁻¹
    complement F i a z = (z:ℂ) • 1 - Wᴴ * V * R * Vᴴ * W := by
  simp only [complement,crossBlock,Matrix.neg_mul,conjTranspose_neg,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem sum_fixed_complement_trace {m : ℕ} (s : Layer κ (m+1))
    (i : Inside s) (a : Outcomes κ n) (z : ℝ) (hP : ∀ j, ∑ b,P j b=1)
    (hD : (shifted F (delete s i) (restrict (delete s i) a) z).PosDef) :
    (∑ b : Fin n,(complement F i (Function.update a i.val b) z).trace.re) =
      z*Fintype.card H + (∑ j : Inside (delete s i),(F.rank j.val (a j.val):ℝ)) -
        (z+1)*((shifted F (delete s i) (restrict (delete s i) a) z)⁻¹).trace.re := by
  let T := Cols F (delete s i) (restrict (delete s i) a)
  let V := concat F (delete s i) (restrict (delete s i) a)
  let R := (shifted F (delete s i) (restrict (delete s i) a) z)⁻¹
  have hw : (∑ b : Fin n,F.col i.val b*(F.col i.val b)ᴴ)=1 := by
    simp_rw [F.projection]
    exact hP i.val
  have he := sum_complement_trace_re (fun b : Fin n => Fin (F.rank i.val b))
    (F.col i.val) V z hw ((isUnit_iff_isUnit_det _).mp hD.isUnit)
  change (∑ b : Fin n,
    (trace ((z:ℂ) • 1-(F.col i.val b)ᴴ * V * R * Vᴴ * F.col i.val b)).re) =
      z*(∑ b : Fin n,(Fintype.card (Fin (F.rank i.val b)):ℝ))+
        (Fintype.card T:ℝ)-(z+1)*R.trace.re at he
  simp_rw [Fintype.card_fin,← Nat.cast_sum,rank_sum F hP, T,card_cols] at he
  rw [Nat.cast_sum] at he
  rw [← he]
  apply sum_congr rfl
  intro b hb
  rw [complement_eq_rectangular]
  let evalTrace (d : Inside (delete s i) → Fin n) (c : Fin n) : ℝ :=
    let M := concat F (delete s i) d
    let Q := (shifted F (delete s i) d z)⁻¹
    (trace ((z:ℂ) • 1-(F.col i.val c)ᴴ*M*Q*Mᴴ*F.col i.val c)).re
  change evalTrace (restrict (delete s i) (Function.update a i.val b)) (Function.update a i.val b i.val)
    = evalTrace (restrict (delete s i) a) b
  rw [restrict_update_deleted i a b,Function.update_self]

end KUM.Gram
