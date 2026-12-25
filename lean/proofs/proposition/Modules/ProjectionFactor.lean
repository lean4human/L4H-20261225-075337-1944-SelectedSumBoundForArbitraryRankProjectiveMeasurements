import SchurSpectrum

open Matrix
open scoped Matrix ComplexOrder

namespace KUM.Gram

/-- Every Hermitian projection has an isometric column factor, including
an empty column space for the zero projection. -/
theorem projection_factor {H : Type*} [Fintype H] [DecidableEq H]
    (P : Matrix H H ℂ) (hp : P.IsHermitian) (hi : P*P=P) :
    ∃ (r : ℕ) (W : Matrix H (Fin r) ℂ), Wᴴ*W=1 ∧ W*Wᴴ=P := by
  classical
  let U : Matrix H H ℂ := hp.eigenvectorUnitary
  let D : Matrix H H ℂ := diagonal (RCLike.ofReal ∘ hp.eigenvalues)
  have hu : Uᴴ*U=1 := Unitary.coe_star_mul_self hp.eigenvectorUnitary
  have hv : U*Uᴴ=1 := Unitary.coe_mul_star_self hp.eigenvectorUnitary
  have hP : P=U*D*Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hp.spectral_theorem
  have hDP : Uᴴ*P*U=D := by
    rw [hP]
    calc
      _ = ((Uᴴ*U)*D)*(Uᴴ*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one]
  have hd : D*D=D := by
    calc
      _ = Uᴴ*(P*P)*U := by
        rw [← hDP]
        calc
          _ = Uᴴ * (P * ((U*Uᴴ)*P)) * U := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hv,Matrix.one_mul]
      _ = D := by rw [hi,hDP]
  have he (j : H) : hp.eigenvalues j=0 ∨ hp.eigenvalues j=1 := by
    dsimp only [D] at hd
    rw [diagonal_mul_diagonal] at hd
    have hh := congrArg (fun M : Matrix H H ℂ => M j j) hd
    change diagonal _ j j = diagonal _ j j at hh
    rw [diagonal_apply_eq,diagonal_apply_eq] at hh
    change (hp.eigenvalues j:ℂ)*(hp.eigenvalues j:ℂ)=(hp.eigenvalues j:ℂ) at hh
    have hx : hp.eigenvalues j * hp.eigenvalues j=hp.eigenvalues j := by exact_mod_cast hh
    have hz : hp.eigenvalues j * (hp.eigenvalues j-1)=0 := by rw [mul_sub,mul_one,hx,sub_self]
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
  let S := {j : H // hp.eigenvalues j = 1}
  let e := (Fintype.equivFin S).symm
  let V : Matrix H (Fin (Fintype.card S)) ℂ := fun i j => if i=(e j).val then 1 else 0
  have hconj (j : Fin (Fintype.card S)) (i : H) : Vᴴ j i=V i j := by
    rw [Matrix.conjTranspose_apply]
    dsimp only [V]
    split <;> simp
  have hV : Vᴴ*V=1 := by
    ext i j
    rw [Matrix.mul_apply,one_apply]
    simp only [hconj, V, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e i).val]
    · by_cases h : i=j
      · subst j
        simp
      · have hv : (e i).val ≠ (e j).val :=
          fun heq => h (e.injective (Subtype.ext heq))
        simp [h,hv]
    · simp_all
    · simp
  have hVV : V*Vᴴ=D := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hconj, V, ite_mul, one_mul, zero_mul]
    by_cases h : hp.eigenvalues i=1
    · let a := e.symm ⟨i,h⟩
      have ha : (e a).val=i := congrArg Subtype.val (e.apply_symm_apply ⟨i,h⟩)
      rw [Finset.sum_eq_single a]
      · simp only [ha]
        by_cases hij : i=j
        · subst j
          simp [D,h]
        · simp [D,hij,Ne.symm hij]
      · intro b _ hb
        have hb' : i ≠ (e b).val := fun h => hb (e.injective (Subtype.ext (h.symm.trans ha.symm)))
        simp [hb']
      · simp
    · have hz := (he i).resolve_right h
      have hh (a : Fin (Fintype.card S)) : i ≠ (e a).val := fun hh =>
        h (hh ▸ (e a).property)
      simp only [hh, ite_false, Finset.sum_const_zero]
      by_cases hij : i=j
      · subst j
        simp [D,hz]
      · simp [D,hij]
  refine ⟨Fintype.card S,U*V,?_,?_⟩
  · rw [conjTranspose_mul]
    calc
      _ = Vᴴ*(Uᴴ*U)*V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one,hV]
  · rw [conjTranspose_mul]
    calc
      _ = U*(V*Vᴴ)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hVV]; exact hP.symm

end KUM.Gram
