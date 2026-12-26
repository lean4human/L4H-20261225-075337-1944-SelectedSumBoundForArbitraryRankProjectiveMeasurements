import PVMBoundary
import CompletionBound
import GramCap

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace KUM.Gram
open KUM.Marking

variable {κ H : Type*} [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H]
variable {n : ℕ} {P : κ → Fin n → Matrix H H ℂ}

omit [Fintype H] [DecidableEq H] in
theorem sum_inside {m : ℕ} (s : Layer κ m) (a : Outcomes κ n) :
    (∑ i : Inside s,P i (a i.val))=∑ i ∈ s.val,P i (a i) :=
  sum_attach s.val (fun i => P i (a i))

/-- A full physical cap yields the required proper definite blocks and
full semidefinite blocks at a positive parameter. -/
theorem selected_gram_caps (F : RangeFactors P) (hn : 0 < n) (hP : ∀ i,∑ b,P i b=1)
    {L : ℝ} (hL : 1 < L)
    (hCap : ∀ a : Outcomes κ n, (L • (1 : Matrix H H ℂ) - ∑ i,P i (a i)).PosSemidef) :
    (∀ m < Fintype.card κ, ∀ (s : Layer κ m) (a : Outcomes κ n),
      (shifted F s (restrict s a) (L-1)).PosDef) ∧
    (∀ m, ∀ (s : Layer κ m) (a : Outcomes κ n),
      (shifted F s (restrict s a) (L-1)).PosSemidef) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < L := by linarith
  have hz : (((L-1:ℝ):ℂ)+1)=L := by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel]
  have hc {m : ℕ} (s : Layer κ m) (a : Outcomes κ n) :
      (L • (1 : Matrix H H ℂ)-concat F s (restrict s a)*(concat F s (restrict s a))ᴴ-
        ((s.valᶜ.card:ℝ)/n) • 1).PosSemidef := by
    rw [concat_physical,sum_inside]
    have he := proper_selection_cap n hn P hP s.val s.valᶜ (disjoint_compl_right) (L • 1)
      (by simpa only [union_compl] using hCap) a
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div] at he
    exact he
  constructor
  · intro m hm s a
    let c := (s.valᶜ.card:ℝ)/n
    let M := concat F s (restrict s a)
    have hcpos : 0 < c := by
      apply div_pos _ hnR
      exact_mod_cast (by rw [card_compl,card_layer_set]; omega : 0 < s.valᶜ.card)
    have hδ : 0 < min c (L/2) := lt_min hcpos (by linarith)
    have hguard : 0 ≤ c-min c (L/2) := sub_nonneg.mpr (min_le_left _ _)
    have hsmall : ((L-min c (L/2)) • (1 : Matrix H H ℂ)-M*Mᴴ).PosSemidef := by
      have he := (hc s a).add (Matrix.PosSemidef.one.smul hguard)
      rw [sub_smul] at he ⊢
      convert he using 1
      abel
    have hpos : 0 < L-min c (L/2) := by linarith [min_le_right c (L/2)]
    unfold shifted
    rw [hz]
    exact gram_strict_cap hpos (sub_lt_self _ hδ) M hsmall
  · intro m s a
    have hnonneg : 0 ≤ (s.valᶜ.card:ℝ)/n := by positivity
    have he := (hc s a).add (Matrix.PosSemidef.one.smul hnonneg)
    rw [sub_add_cancel] at he
    unfold shifted
    rw [hz]
    exact gram_cap h0 _ he

/-- The lower bound in operator-cap form, for the literal finite PVM.
Every universal scalar cap is at least the largest source root. -/
theorem physical_selected_cap_lower (k : ℕ) (hk : Fintype.card κ=k) (hk₂ : 2 ≤ k) (hn : 2 ≤ n)
    (hd : 0 < Fintype.card H)
    (hPsd : ∀ i b,(P i b).PosSemidef) (hpr : ∀ i b,P i b*P i b=P i b)
    (hP : ∀ i,∑ b,P i b=1) (L M : ℝ)
    (hL : IsGreatest {x : ℝ | (KUM.Canonical.source k n).eval (x:ℂ)=0} L)
    (hCap : ∀ a : Outcomes κ n,(M • (1 : Matrix H H ℂ) - ∑ i,P i (a i)).PosSemidef) :
    L ≤ M := by
  obtain ⟨lam,hlam,hlam₁,_,_⟩ := KUM.Canonical.root_parameter k n hk₂ hn
  have hl := hlam.unique hL
  have hL₁ : 1 < L := hl ▸ hlam₁
  by_contra! hlt
  obtain ⟨F⟩ := range_factors P hPsd hpr
  have hF (a : Outcomes κ n) :
      (L • (1 : Matrix H H ℂ) - ∑ i,P i (a i)).PosSemidef := by
    have he := (hCap a).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hlt.le) :
      ((L-M) • (1 : Matrix H H ℂ)).PosSemidef)
    rw [sub_smul] at he
    convert he using 1
    abel
  obtain ⟨hD,hG⟩ := selected_gram_caps F (by omega) hP hL₁ hF
  obtain ⟨_,s,i,a,_,hab⟩ := pvm_boundary F k hk hk₂ hn hd hP L hL
    (fun m hm => hD m (hk ▸ hm)) (fun m _ => hG m)
  have hs : s.val=univ := by
    apply eq_univ_of_card
    rw [card_layer_set,hk]
  let V := concat F s (restrict s a)
  let y := max M (L/2)
  have hLy : y < L := max_lt hlt (by linarith)
  have hy0 : 0 < y := (by linarith : 0 < L/2).trans_le (le_max_right _ _)
  have hc : (y • (1 : Matrix H H ℂ)-V*Vᴴ).PosSemidef := by
    dsimp only [V]
    rw [concat_physical,sum_inside,hs]
    have he := (hCap a).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_left M (L/2))) :
      ((y-M) • (1 : Matrix H H ℂ)).PosSemidef)
    rw [sub_smul] at he
    convert he using 1
    abel
  apply hab
  unfold shifted
  have hz : (((L-1:ℝ):ℂ)+1)=L := by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel]
  rw [hz]
  exact gram_strict_cap hy0 hLy V hc

end KUM.Gram
