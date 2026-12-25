import Target
import PhysicalNormBound

open Finset Matrix Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk hn
  obtain ⟨L,hL,hpos,_,_⟩ := KUM.Canonical.root_parameter k n hk hn
  refine ⟨L,hL,?_⟩
  intro d hd P hP
  have hlo : dfKUMSelectedSumLowerBound P L :=
    KUM.Gram.physical_maximum_lower k n d hk hn hd P hP.1.1 hP.2.1 hP.1.2 L hL
  refine ⟨hlo,?_⟩
  rintro ⟨r,_hr,_,_,_,hpoly⟩
  apply le_antisymm _ hlo
  apply (Finset.fold_max_le L).mpr
  refine ⟨by linarith, ?_⟩
  intro j hj
  let S : Matrix (Fin d) (Fin d) ℂ := dfKUMSelectedSum P j
  have hp : S.PosSemidef := posSemidef_sum univ fun i _ => hP.1.1 i (j i)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hnmem := CStarAlgebra.norm_mem_spectrum_of_nonneg S hp.nonneg
  have hc : (‖S‖:ℂ) ∈ spectrum ℂ S :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hnmem
  have hroot : S.charpoly.eval (‖S‖:ℂ)=0 :=
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hc).eq_zero
  change (∑ i,P i (j i)).charpoly.eval (‖S‖:ℂ)=0 at hroot
  rw [hpoly j,eval_pow] at hroot
  apply hL.2
  change (dfKUMMu k n).eval (‖S‖:ℂ)=0
  by_contra hx
  exact (pow_ne_zero r hx) hroot
