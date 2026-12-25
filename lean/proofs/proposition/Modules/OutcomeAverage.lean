import MarkedSubsets
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic

open Finset

namespace KUM.Marking

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {V : Type*} [AddCommMonoid V]

/-- The outcome at one setting can be replaced by a fresh uniform label
without changing its sum over all outcome strings. -/
theorem sum_update (n : ℕ) (i : κ) (f : (κ → Fin n) → V) :
    (∑ a : κ → Fin n, ∑ b : Fin n, f (Function.update a i b)) =
      n • ∑ a : κ → Fin n, f a := by
  let e : ((κ → Fin n) × Fin n) ≃ ((κ → Fin n) × Fin n) :=
    { toFun := fun a => (Function.update a.1 i a.2,a.1 i)
      invFun := fun a => (Function.update a.1 i a.2,a.1 i)
      left_inv := by intro a; simp [Function.update_idem,Function.update_eq_self]
      right_inv := by intro a; simp [Function.update_idem,Function.update_eq_self] }
  have h := e.sum_comp (fun a => f a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hn (N : ℕ) : (∑ a : κ → Fin n, N • f a) = N • ∑ a : κ → Fin n, f a := by
    induction N with
    | zero => simp
    | succ n ih => simp only [succ_nsmul, sum_add_distrib, ih]
  rw [← hn n]
  simpa only [e, Equiv.coe_fn_mk, Finset.sum_const, Finset.card_univ,Fintype.card_fin ] using h

theorem sum_coordinate (n : ℕ) (i : κ) (f : Fin n → V) :
    n • (∑ a : κ → Fin n, f (a i)) =
      Fintype.card (κ → Fin n) • (∑ b : Fin n, f b) := by
  rw [← sum_update n i (fun a => f (a i))]
  simp only [Function.update_self,Finset.sum_const,Finset.card_univ]

end KUM.Marking
