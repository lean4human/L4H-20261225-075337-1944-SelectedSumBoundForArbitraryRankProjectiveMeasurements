import SelectedMoments
import BoundaryRecursion

open Finset

namespace KUM.Marking

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem layer_nonempty (m : ℕ) (hm : m ≤ Fintype.card κ) :
    Nonempty (Layer κ m) := by
  apply Fintype.card_pos_iff.mp
  rw [card_layer]
  exact Nat.choose_pos hm

theorem inside_nonempty {m : ℕ} (s : Layer κ (m+1)) : Nonempty (Inside s) :=
  Fintype.card_pos_iff.mp (by rw [card_inside]; omega)

theorem outside_nonempty {m : ℕ} (s : Layer κ m) (hm : m < Fintype.card κ) :
    Nonempty (Outside s) :=
  Fintype.card_pos_iff.mp (by rw [card_outside]; omega)

theorem average_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    average (fun i => f i+g i)=average f+average g := by
  simp only [average,sum_add_distrib,add_div]

theorem average_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    average (fun i => c*f i)=c*average f := by
  simp only [average,← mul_sum,mul_div_assoc]

theorem average_div {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    average (fun i => f i/c)=average f/c := by
  simp only [average,← sum_div,div_div,mul_comm (Fintype.card ι:ℝ)]

/-- The marked rank mean is the mean rank of any complete measurement. -/
theorem marked_rank {m n d : ℕ} (hn : 0 < n) (hm : m < Fintype.card κ)
    (r : κ → Fin n → ℕ) (hr : ∀ i, ∑ b,r i b=d) :
    markedAverage (κ:=κ) m n (fun _ i a => (r i.val (a i.val):ℝ))=(d:ℝ)/n := by
  let : Nonempty (Layer κ (m+1)) := layer_nonempty (m+1) (by omega)
  unfold markedAverage
  have he (s : Layer κ (m+1)) (i : Inside s) :
      average (fun a : Outcomes κ n => (r i (a i):ℝ))=(d:ℝ)/n := by
    rw [average_coordinate n hn i.val (fun b => (r i b:ℝ)), average,Fintype.card_fin,
      ← Nat.cast_sum, hr]
  simp_rw [he]
  have hc (s : Layer κ (m+1)) :
      (average fun _ : Inside s => (d:ℝ)/n)=(d:ℝ)/n := by
    let := inside_nonempty s
    exact average_const _
  simp_rw [hc]
  exact average_const _

/-- Normalize the trace identity after summing over the marked anchor in
one fixed complete selection. -/
theorem normalized_inverse_mean {m n : ℕ} (meanRank : ℝ)
    (R : Layer κ (m+1) → Outcomes κ n → ℝ)
    (Cinv : (s : Layer κ (m+1)) → Inside s → Outcomes κ n → ℝ)
    (htrace : ∀ s a, ∑ i,Cinv s i a=R s a) :
    markedAverage m n Cinv / meanRank =
      (layerAverage (m+1) n R / meanRank)/(m+1:ℝ) := by
  unfold markedAverage layerAverage
  have hf (s : Layer κ (m+1)) :
      average (fun i => average (Cinv s i)) = average (R s)/(m+1:ℝ) := by
    unfold average
    rw [card_inside,← sum_div,sum_comm]
    simp_rw [htrace, Nat.cast_add, Nat.cast_one]
  simp_rw [hf,average_div]
  rw [div_div, div_div, mul_comm (m+1:ℝ)]

/-- Normalize the complement mean after deleting the mark and summing
the fresh anchor outcome at fixed remaining selection. -/
theorem normalized_direct_mean {m n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hm : m < Fintype.card κ) (z : ℝ)
    (r : κ → Fin n → ℕ) (hr : ∀ i, ∑ b,r i b=d)
    (R : Layer κ m → Outcomes κ n → ℝ)
    (C : (s : Layer κ (m+1)) → Inside s → Outcomes κ n → ℝ)
    (htrace : ∀ (s : Layer κ m) (i : Outside s) (a : Outcomes κ n),
      (∑ b : Fin n,C (extend s i) ⟨i,mem_insert_self _ _⟩ (Function.update a i b)) =
        z*d + (∑ j : Inside s,(r j (a j):ℝ)) - (z+1)*R s a) :
    markedAverage m n C / ((d:ℝ)/n) =
      KUM.Boundary.denominator (n:ℝ)⁻¹ z m (layerAverage m n R / ((d:ℝ)/n)) := by
  let : Nonempty (Layer κ m) := layer_nonempty m hm.le
  let : Nonempty (Outcomes κ n) := ⟨fun _ => ⟨0,hn⟩⟩
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf (s : Layer κ m) (i : Outside s) :
      average (C (extend s i) ⟨i,mem_insert_self _ _⟩) =
        (z*d+(m:ℝ)*((d:ℝ)/n)-(z+1)*average (R s))/(n:ℝ) := by
    rw [← average_update n hn i.val]
    have hinner (a : Outcomes κ n) :
        average (fun b : Fin n =>
          C (extend s i) ⟨i,mem_insert_self _ _⟩ (Function.update a i b)) =
          (z*d+(∑ j : Inside s,(r j (a j):ℝ))-(z+1)*R s a)/(n:ℝ) := by
      unfold average
      rw [htrace, Fintype.card_fin]
    simp_rw [hinner,average_div]
    rw [average_linear,average_selected_rank s n hn r d hr]
  unfold markedAverage
  rw [average_unmark]
  simp_rw [hf]
  have hc (s : Layer κ m) :
      (average fun _ : Outside s =>
        (z*d+(m:ℝ)*((d:ℝ)/n)-(z+1)*average (R s))/(n:ℝ)) =
        (z*d+(m:ℝ)*((d:ℝ)/n)-(z+1)*average (R s))/(n:ℝ) := by
    let := outside_nonempty s hm
    exact average_const _
  simp_rw [hc,average_div,average_linear,average_const]
  unfold layerAverage KUM.Boundary.denominator
  field_simp

end KUM.Marking
