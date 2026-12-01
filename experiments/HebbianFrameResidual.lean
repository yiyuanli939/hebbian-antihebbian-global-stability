import hebbian_lemmas
import HebbianFrameCorrection

/-! Quantitative estimates from the physical velocities to the row-frame
and its input-space commutator, in Frobenius norms. -/

namespace HebbianFrameResidual

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

/-- A single nonsymmetrized coupling identity controls the physical Gram
defect even before it is sandwiched by the inverse feedback matrix. -/
theorem defect_le_velocity (hτ : τ ≠ 0) (hM : M.PosDef) :
    ‖W*Wᵀ-M*M‖ ≤ |τ| *‖M‖*‖rhsM τ A W M‖ + (1/2:ℝ)*‖W‖*‖rhsW A W M‖ := by
  let P := rhsW A W M
  let Q := rhsM τ A W M
  have hD : W*Wᵀ-M*M = τ • (Q*M) - (1/2:ℝ) • (P*Wᵀ) :=
    eq_sub_of_add_eq (OMA.HebbianLemmas.hebbian_coupling_identity τ hτ A W M hM).symm
  rw [hD]
  calc
    ‖τ • (Q*M) - (1/2:ℝ) • (P*Wᵀ)‖ ≤ ‖τ • (Q*M)‖ + ‖(1/2:ℝ) • (P*Wᵀ)‖ := norm_sub_le _ _
    _ = |τ| *‖Q*M‖ + (1/2:ℝ)*‖P*Wᵀ‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs]; norm_num
    _ ≤ |τ| *(‖Q‖*‖M‖) + (1/2:ℝ)*(‖P‖*‖Wᵀ‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by norm_num))
    _ = _ := by rw [Matrix.frobenius_norm_transpose]; dsimp [P,Q]; ring

/-- On a bounded tail the maximum of the two coefficients is a common
constant for both velocity components. -/
theorem defect_le_velocity_sum (hτ : τ ≠ 0) (hM : M.PosDef) :
    ‖W*Wᵀ-M*M‖ ≤ max (|τ| * ‖M‖) ((1/2:ℝ)*‖W‖) *
      (‖rhsM τ A W M‖+‖rhsW A W M‖) := by
  rw [mul_add]
  apply (defect_le_velocity hτ hM).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The filter's Gram error is the inverse-feedback sandwich of the physical
Gram defect, with its direct Frobenius bound. -/
theorem filter_gram_error (hM : M.PosDef) :
    let E := M⁻¹*W
    ‖E*Eᵀ-1‖ ≤ ‖M⁻¹‖^2 * ‖W*Wᵀ-M*M‖ := by
  let D := W*Wᵀ-M*M
  have hu := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hs := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hI : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv,hs]
  have hD : (M⁻¹*W)*(M⁻¹*W)ᵀ-1 = (M⁻¹ * D) * M⁻¹ := by
    simp only [D,transpose_mul,hI,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hu,Matrix.mul_one,Matrix.nonsing_inv_mul M hu]
  change ‖(M⁻¹*W)*(M⁻¹*W)ᵀ-1‖ ≤ ‖M⁻¹‖^2 * ‖D‖
  rw [hD]
  calc
    ‖M⁻¹*D*M⁻¹‖ ≤ ‖M⁻¹*D‖*‖M⁻¹‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖M⁻¹‖*‖D‖)*‖M⁻¹‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The physical output velocity is twice the intertwining residual. -/
theorem filter_intertwining (hM : M.PosDef) :
    (M⁻¹*W)*A-M*(M⁻¹*W) = (1/2:ℝ) • rhsW A W M := by
  rw [← Matrix.mul_assoc M,Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mul,rhsW,smul_smul]
  norm_num

/-- Perturbing a filter by a small amount perturbs its intertwining
residual by at most the sum of the two operator Frobenius norms. -/
theorem intertwining_perturb (E U : Matrix (Fin k) (Fin n) ℝ) :
    ‖U*A-M*U‖ ≤ ‖E*A-M*E‖ + (‖A‖+‖M‖)*‖U-E‖ := by
  have he : U*A-M*U=(E*A-M*E)+((U-E)*A-M*(U-E)) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  calc
    ‖U*A-M*U‖ ≤ ‖E*A-M*E‖ + ‖(U-E)*A-M*(U-E)‖ := he ▸ norm_add_le _ _
    _ ≤ ‖E*A-M*E‖ + (‖(U-E)*A‖+‖M*(U-E)‖) :=
      add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ‖E*A-M*E‖ + (‖U-E‖*‖A‖+‖M‖*‖U-E‖) :=
      add_le_add le_rfl (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
    _ = _ := by ring

/-- The input commutator is controlled by the intertwining error. This
bound applies in particular to the unit-row correction of the physical filter. -/
theorem commutator_le (hA : Aᵀ=A) (hM : Mᵀ=M) (U : Matrix (Fin k) (Fin n) ℝ) :
    ‖A*(Uᵀ*U)-(Uᵀ*U)*A‖ ≤ 2*‖U‖*‖U*A-M*U‖ := by
  let B := U*A-M*U
  have he : A*(Uᵀ*U)-(Uᵀ*U)*A=Bᵀ*U-Uᵀ*B := by
    simp only [B,transpose_sub,transpose_mul,hA,hM,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [he]
  calc
    ‖Bᵀ*U-Uᵀ*B‖ ≤ ‖Bᵀ*U‖+‖Uᵀ*B‖ := norm_sub_le _ _
    _ ≤ ‖Bᵀ‖*‖U‖+‖Uᵀ‖*‖B‖ := add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = _ := by simp only [Matrix.frobenius_norm_transpose,B]; ring

/-- A small physical velocity supplies a nearby orthonormal row frame
and a quantitative bound on the commutator of its row projection. -/
theorem normalized_physical_frame (hτ : τ ≠ 0) (hM : M.PosDef) (hA : Aᵀ=A) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let G := ‖M⁻¹‖^2 * (|τ| *‖M‖*‖Q‖+(1/2:ℝ)*‖W‖*‖P‖)
    G < 1 → ∃ U : Matrix (Fin k) (Fin n) ℝ, U*Uᵀ=1 ∧ ‖U-M⁻¹*W‖ ≤ G ∧
      ‖A*(Uᵀ*U)-(Uᵀ*U)*A‖ ≤ 2*‖U‖*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) := by
  intro P Q G hg
  let E := M⁻¹*W
  have hG : ‖E*Eᵀ-1‖ ≤ G := (filter_gram_error (W:=W) hM).trans
    (mul_le_mul_of_nonneg_left (defect_le_velocity (A:=A) hτ hM) (sq_nonneg _))
  obtain ⟨B,_,hO,hB⟩ := HebbianFrameCorrection.normalize_near_identity E (hG.trans_lt hg)
  let U := B*E
  have hu : ‖U-E‖ ≤ G := hB.trans hG
  refine ⟨U,hO,hu,?_⟩
  have he : ‖E*A-M*E‖ = (1/2:ℝ)*‖P‖ := by
    change ‖(M⁻¹*W)*A-M*(M⁻¹*W)‖ = _
    rw [filter_intertwining hM,norm_smul,Real.norm_eq_abs]
    norm_num [P]
  have hh := intertwining_perturb (A:=A) (M:=M) E U
  rw [he] at hh
  exact (commutator_le hA (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq U).trans
    (mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu (add_nonneg (norm_nonneg _) (norm_nonneg _)))) ) (by positivity))

#print axioms normalized_physical_frame
#print axioms defect_le_velocity
#print axioms defect_le_velocity_sum
#print axioms filter_gram_error
#print axioms filter_intertwining
#print axioms intertwining_perturb
#print axioms commutator_le

end HebbianFrameResidual
