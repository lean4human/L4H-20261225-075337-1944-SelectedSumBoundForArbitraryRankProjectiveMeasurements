import SchurBlocks

open Matrix Finset
open scoped Matrix ComplexOrder

namespace KUM.Gram

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem trace_re_eq_sum_spectrum {S : Matrix A A ℂ} (h : S.IsHermitian) :
    S.trace.re = ∑ i,h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues]
  simp

theorem trace_inv_re_eq_sum_reciprocal {S : Matrix A A ℂ} (h : S.PosDef) :
    S⁻¹.trace.re = ∑ i,(h.isHermitian.eigenvalues i)⁻¹ := by
  let U := h.isHermitian.eigenvectorUnitary
  let D : Matrix A A ℂ := diagonal (RCLike.ofReal ∘ h.isHermitian.eigenvalues)
  let D' : Matrix A A ℂ := diagonal (fun i => (Complex.ofReal ((h.isHermitian.eigenvalues i)⁻¹)))
  have spec : S=(U : Matrix A A ℂ)*D*star (U : Matrix A A ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.isHermitian.spectral_theorem
  have hU : star (U : Matrix A A ℂ)*(U : Matrix A A ℂ)=1 := Unitary.coe_star_mul_self U
  have hUs : (U : Matrix A A ℂ)*star (U : Matrix A A ℂ)=1 := Unitary.coe_mul_star_self U
  have hD : D*D'=1 := by
    dsimp only [D, D']
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    change Complex.ofReal (h.isHermitian.eigenvalues i) * Complex.ofReal ((h.isHermitian.eigenvalues i)⁻¹) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (h.eigenvalues_pos i).ne']
    exact Complex.ofReal_one
  have hinv : S⁻¹=(U : Matrix A A ℂ)*D'*star (U : Matrix A A ℂ) := by
    have he : S*((U : Matrix A A ℂ)*D'*star (U : Matrix A A ℂ))=1 := by
      rw [spec]
      calc
        _ = (U : Matrix A A ℂ)*(D*((star (U : Matrix A A ℂ)*U)*D'))*star (U : Matrix A A ℂ) := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU, Matrix.one_mul, hD, Matrix.mul_one, hUs]
    let := h.isUnit.invertible
    simpa only [Matrix.mul_one] using
      (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).mpr he.symm
  rw [hinv, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  dsimp only [D']
  rw [trace_diagonal]
  simp

theorem matrix_eq_scalar_of_spectrum {S : Matrix A A ℂ} (h : S.IsHermitian) (c : ℝ)
    (hc : ∀ i,h.eigenvalues i=c) : S=(c:ℂ) • (1 : Matrix A A ℂ) := by
  have hd : diagonal (RCLike.ofReal ∘ h.eigenvalues)=(c:ℂ) • (1 : Matrix A A ℂ) := by
    ext i j
    by_cases he : i=j
    · subst j
      simp [hc, Matrix.smul_apply, smul_eq_mul]
    · simp [he, Matrix.smul_apply, smul_eq_mul]
  rw [h.spectral_theorem, hd, Unitary.conjStarAlgAut_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]

end KUM.Gram
