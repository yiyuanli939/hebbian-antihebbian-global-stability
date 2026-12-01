import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Finite-dimensional order estimates for the Jacobian on each fixed-feedback slice. -/

namespace HebbianConditionalGram
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X G : Matrix ι ι ℝ}

/-- A strictly positive lower bound on the rectangular variation Gramian yields
invertibility of the square rectangular-weight derivative. -/
theorem isUnit_det (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) : IsUnit X.det := by
  have h : (Xᵀ*X).PosDef := by simpa using Matrix.PosDef.posSemidef_add hX hg
  have hn := h.det_pos.ne'
  rw [Matrix.det_mul,Matrix.det_transpose] at hn
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)

/-- The inverse Gramian controls every output tangent direction from below. -/
theorem weighted_inverse_lower (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) :
    (X*G⁻¹*Xᵀ-1).PosSemidef := by
  let D := Xᵀ*X-G
  have hDs : Dᴴ=D := hX.1.eq
  have hD : (D*G⁻¹*D+D).PosSemidef := by
    have hp := hg.inv.posSemidef.mul_mul_conjTranspose_same D
    rw [hDs] at hp
    exact hp.add hX
  have hx : IsUnit X := X.isUnit_iff_isUnit_det.mpr (isUnit_det hg hX)
  apply hx.posSemidef_star_left_conjugate_iff.mp
  have hi := G.isUnit_iff_isUnit_det.mp hg.isUnit
  have eq : Xᵀ*X = D+G := (sub_add_cancel _ _).symm
  have h :
      (Xᵀ*X)*G⁻¹*(Xᵀ*X)-(Xᵀ*X) = D*G⁻¹*D+D := by
    rw [eq,Matrix.add_mul,G.mul_nonsing_inv hi,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
      G.nonsing_inv_mul_cancel_right D hi,Matrix.one_mul,Matrix.one_mul]
    abel
  convert hD using 1
  rw [← h]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]

/-- The determinant of one plus a positive semidefinite matrix is at least one. -/
theorem one_le_det_one_add {H : Matrix ι ι ℝ} (hH : H.PosSemidef) : 1 ≤ (1+H).det := by
  let U := Unitary.conjStarAlgAut ℝ _ hH.1.eigenvectorUnitary
  let D := diagonal hH.1.eigenvalues
  have he : H=U D := by
    simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hH.1.spectral_theorem
  have he' : 1+H=U (1+D) := by rw [map_add,map_one,← he]
  rw [he']
  simp only [U,Unitary.conjStarAlgAut_apply,Matrix.det_mul_right_comm _ (1+D),
    ← Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.one_mul]
  rw [show 1+D = diagonal (fun i => 1+hH.1.eigenvalues i) by
    rw [← Matrix.diagonal_add,Matrix.diagonal_one],Matrix.det_diagonal]
  exact Finset.one_le_prod (fun i _ => by linarith [hH.eigenvalues_nonneg i])

/-- The absolute conditional Jacobian controls the square root of the weighted
Gram determinant, also when the orientation of X has not been specified. -/
theorem sqrt_det_le_abs_det (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) :
    Real.sqrt G.det ≤ |X.det| := by
  have hb := one_le_det_one_add (weighted_inverse_lower hg hX)
  rw [add_sub_cancel, Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at hb
  apply Real.sqrt_le_iff.mpr
  refine ⟨abs_nonneg _,?_⟩
  rw [sq_abs]
  have hg' := hg.det_pos
  field_simp [hg'.ne'] at hb
  nlinarith only [hb]

#print axioms isUnit_det
#print axioms weighted_inverse_lower
#print axioms one_le_det_one_add
#print axioms sqrt_det_le_abs_det

end HebbianConditionalGram
