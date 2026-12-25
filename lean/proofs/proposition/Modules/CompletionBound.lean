import SchurBlocks
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Module

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram

/-- Averaging independently over the omitted outcome labels makes each
omitted complete measurement contribute its mean effect. -/
theorem average_missing_settings
    {ι H : Type*} [Fintype H] [DecidableEq H]
    (n : ℕ) (hn : 0 < n) (P : ι → Fin n → Matrix H H ℂ)
    (hP : ∀ i, ∑ a : Fin n,P i a=1)
    (s : Finset ι) (X : Matrix H H ℂ)
    (hX : ∀ a : ι → Fin n, (X-∑ i ∈ s,P i (a i)).PosSemidef) :
    (X-((s.card:ℂ)/(n:ℂ)) • 1).PosSemidef := by
  classical
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  induction s using Finset.induction_on generalizing X with
  | empty => simpa using hX (fun _ => ⟨0,hn⟩)
  | @insert i s hi ih =>
    have ha : ∀ a : ι → Fin n, ((X-(n:ℂ)⁻¹ • 1)-∑ j ∈ s,P j (a j)).PosSemidef := by
      intro a
      let Y := X-∑ j ∈ s,P j (a j)
      have hb (b : Fin n) : (Y-P i b).PosSemidef := by
        have he := hX (Function.update a i b)
        rw [sum_insert hi, Function.update_self] at he
        have hs : (∑ j ∈ s,P j (Function.update a i b j)) = ∑ j ∈ s,P j (a j) := by
          apply sum_congr rfl
          intro j hj
          have hjne : j ≠ i := by intro hh; exact hi (hh ▸ hj)
          rw [Function.update_of_ne hjne]
        rw [hs] at he
        convert he using 1
        dsimp only [Y]
        abel
      have hs : (∑ b : Fin n, (Y-P i b)).PosSemidef := posSemidef_sum univ fun b _ => hb b
      rw [sum_sub_distrib,hP, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ] at hs
      have hsc : (0:ℂ) ≤ (n:ℂ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        exact (RCLike.ofReal_nonneg (K:=ℂ)).mpr (inv_nonneg.mpr hnR.le)
      have hf := hs.smul hsc
      rw [smul_sub,smul_smul, inv_mul_cancel₀ hnC,one_smul] at hf
      convert hf using 1
      dsimp only [Y]
      abel
    have he := ih (X-(n:ℂ)⁻¹ • 1) ha
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, add_div, add_smul, one_div]
    convert he using 1
    abel

/-- The operator cap for full selections improves by one mean effect
per missing setting on every fixed partial selection. -/
theorem proper_selection_cap
    {ι H : Type*} [DecidableEq ι] [Fintype H] [DecidableEq H]
    (n : ℕ) (hn : 0 < n) (P : ι → Fin n → Matrix H H ℂ)
    (hP : ∀ i, ∑ a : Fin n,P i a=1)
    (s u : Finset ι) (hdisj : Disjoint s u) (Y : Matrix H H ℂ)
    (hY : ∀ a : ι → Fin n, (Y-∑ i ∈ s ∪ u,P i (a i)).PosSemidef)
    (a : ι → Fin n) :
    (Y-(∑ i ∈ s,P i (a i))-((u.card:ℂ)/(n:ℂ)) • 1).PosSemidef := by
  classical
  apply average_missing_settings n hn P hP u
  intro b
  let c : ι → Fin n := fun i => if i ∈ s then a i else b i
  have hs : (∑ i ∈ s,P i (c i))=∑ i ∈ s,P i (a i) := by
    exact sum_congr rfl fun i hi => by simp [c,hi]
  have hu : (∑ i ∈ u,P i (c i))=∑ i ∈ u,P i (b i) := by
    apply sum_congr rfl
    intro i hi
    have hnot : i ∉ s := fun h => disjoint_left.mp hdisj h hi
    simp [c,hnot]
  have h := hY c
  rw [sum_union hdisj,hs,hu] at h
  simpa only [sub_sub] using h

end KUM.Gram
