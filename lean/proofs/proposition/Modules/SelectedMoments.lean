import OutcomeAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

namespace KUM.Marking

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

abbrev Outcomes (κ : Type*) (n : ℕ) := κ → Fin n

noncomputable def average {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ a, f a)/(Fintype.card ι:ℝ)

noncomputable def layerAverage (m n : ℕ)
    (f : Layer κ m → Outcomes κ n → ℝ) : ℝ :=
  average (fun s => average (f s))

noncomputable def markedAverage (m n : ℕ)
    (f : (s : Layer κ (m+1)) → Inside s → Outcomes κ n → ℝ) : ℝ :=
  average (fun s => average (fun i => average (f s i)))

theorem average_linear {ι : Type*} [Fintype ι] [Nonempty ι]
    (c scale : ℝ) (f g : ι → ℝ) :
    average (fun i => c+f i-scale*g i) = c+average f-scale*average g := by
  have h : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  field_simp

theorem average_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    average (fun _ : ι => c) = c := by
  have h : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average,nsmul_eq_mul,mul_comm, h]

theorem average_product {ι η : Type*} [Fintype ι] [Fintype η]
    (f : ι → η → ℝ) : average (fun a : ι × η => f a.1 a.2) =
      average (fun i => average (f i)) := by
  simp only [average,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card η:ℝ)]

theorem average_coordinate (n : ℕ) (hn : 0 < n) (i : κ) (f : Fin n → ℝ) :
    average (fun a : Outcomes κ n => f (a i)) = average f := by
  let : Nonempty (Outcomes κ n) := ⟨fun _ => ⟨0,hn⟩⟩
  have h₁ : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₂ : (Fintype.card (Outcomes κ n):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  rw [Fintype.card_fin]
  apply (div_eq_div_iff h₂ h₁).mpr
  simpa only [nsmul_eq_mul,mul_comm] using sum_coordinate n i f

theorem average_update (n : ℕ) (hn : 0 < n) (i : κ) (f : Outcomes κ n → ℝ) :
    average (fun a => average (fun b : Fin n => f (Function.update a i b))) =
      average f := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold average
  rw [Fintype.card_fin,← sum_div,sum_update, nsmul_eq_mul,mul_comm (n:ℝ),mul_div_cancel_right₀ _ hn']

theorem average_unmark (m : ℕ)
    (f : (s : Layer κ (m+1)) → Inside s → ℝ) :
    average (fun s => average (f s)) =
      average (fun s : Layer κ m =>
        average (fun i : Outside s => f (extend s i) ⟨i,mem_insert_self _ _⟩)) := by
  have he := ((equivalence (κ:=κ) m).symm.sum_comp (fun a => f a.1 a.2)).symm
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at he
  unfold average
  simp_rw [card_inside,card_outside, ← sum_div,div_div, ← Nat.cast_mul]
  rw [he]
  congr 2
  rw [card_layer,card_layer, mul_comm (m+1), mul_comm (Fintype.card κ-m), card_marked (κ:=κ)]

theorem average_selected_rank (s : Layer κ m) (n : ℕ) (hn : 0 < n)
    (r : κ → Fin n → ℕ) (d : ℕ) (hr : ∀ i, ∑ j,r i j=d) :
    average (fun a : Outcomes κ n => ∑ i : Inside s,(r i (a i):ℝ)) =
      (m:ℝ)*((d:ℝ)/n) := by
  have hi (i : κ) : average (fun a : Outcomes κ n => (r i (a i):ℝ))=(d:ℝ)/n := by
    rw [average_coordinate n hn i (fun j => (r i j : ℝ)),average,Fintype.card_fin, ← Nat.cast_sum,hr]
  unfold average
  rw [sum_comm, Finset.sum_div]
  change (∑ i : Inside s, average (fun a : Outcomes κ n => (r i (a i):ℝ))) = _
  simp_rw [hi]
  rw [sum_const,card_univ,card_inside,nsmul_eq_mul]

end KUM.Marking
