import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic

open Finset

namespace KUM.Marking

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A selected set of a fixed size, including the empty selection. -/
abbrev Layer (κ : Type*) [Fintype κ] [DecidableEq κ] (m : ℕ) :=
  ↥((univ : Finset κ).powersetCard m)

abbrev Inside {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (s : Layer κ m) :=
  {i : κ // i ∈ s.val}

abbrev Outside {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (s : Layer κ m) :=
  {i : κ // i ∉ s.val}

theorem card_layer_set (s : Layer κ m) : s.val.card = m :=
  (mem_powersetCard.mp s.property).2

theorem card_layer (m : ℕ) : Fintype.card (Layer κ m) = (Fintype.card κ).choose m := by
  rw [Fintype.card_coe, card_powersetCard, card_univ]

theorem card_inside (s : Layer κ m) : Fintype.card (Inside s) = m :=
  (Fintype.card_coe _).trans (card_layer_set s)

theorem card_outside (s : Layer κ m) : Fintype.card (Outside s) = Fintype.card κ - m := by
  have he : Outside s ≃ ↥s.valᶜ :=
    Equiv.subtypeEquivRight fun i => (mem_compl).symm
  rw [Fintype.card_congr he, Fintype.card_coe, card_compl, card_layer_set]

abbrev delete {m : ℕ} (s : Layer κ (m+1)) (i : Inside s) : Layer κ m :=
  ⟨s.val.erase i.val, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_erase_of_mem i.property, card_layer_set]; omega⟩⟩

abbrev extend {m : ℕ} (s : Layer κ m) (i : Outside s) : Layer κ (m+1) :=
  ⟨insert i.val s.val, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem i.property, card_layer_set]⟩⟩

private theorem sigma_mem_ext {l : ℕ} {s u : Layer κ l} (h : s=u)
    {a : Inside s} {b : Inside u} (hc : a.val=b.val) :
    (⟨s,a⟩ : Σ v : Layer κ l, Inside v)=⟨u,b⟩ := by
  subst u
  rw [Subtype.ext hc]

private theorem sigma_notMem_ext {l : ℕ} {s u : Layer κ l} (h : s=u)
    {a : Outside s} {b : Outside u} (hc : a.val=b.val) :
    (⟨s,a⟩ : Σ v : Layer κ l, Outside v)=⟨u,b⟩ := by
  subst u
  rw [Subtype.ext hc]

/-- Uniform marking can be counted by insertion or by deletion. -/
def equivalence (m : ℕ) : (Σ s : Layer κ (m+1), Inside s) ≃
    (Σ s : Layer κ m, Outside s) where
  toFun a := ⟨delete a.1 a.2, ⟨a.2, notMem_erase _ _⟩⟩
  invFun a := ⟨extend a.1 a.2, ⟨a.2, mem_insert_self _ _⟩⟩
  left_inv := by
    rintro ⟨s,i⟩
    have hs : (extend (delete s i) ⟨i,notMem_erase _ _⟩)=s :=
      Subtype.ext (insert_erase i.property)
    exact sigma_mem_ext hs rfl
  right_inv := by
    rintro ⟨s,i⟩
    have hs : (delete (extend s i) ⟨i,mem_insert_self _ _⟩)=s :=
      Subtype.ext (erase_insert i.property)
    exact sigma_notMem_ext hs rfl

theorem card_marked (m : ℕ) :
    (Fintype.card κ).choose (m+1)*(m+1) =
      (Fintype.card κ).choose m*(Fintype.card κ-m) := by
  have he := Fintype.card_congr (equivalence (κ:=κ) m)
  simpa only [Fintype.card_sigma, card_inside, card_outside, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, card_layer] using he

theorem sum_marked {V : Type*} [AddCommMonoid V] (m : ℕ)
    (f : (s : Layer κ m) → Outside s → V) :
    (∑ s : Layer κ (m+1), ∑ i : Inside s,
      f (delete s i) ⟨i, notMem_erase _ _⟩) =
    ∑ s : Layer κ m, ∑ i : Outside s, f s i := by
  have he := (equivalence (κ:=κ) m).sum_comp (fun a => f a.1 a.2)
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at he
  exact he

end KUM.Marking
