import HebbianJointTraceRaw
import HebbianEndpointSecant

/-! # Weighted divergence of the actual rescaled endpoint vector field

Both diagonal block actions are proved from the strict derivative of the
field. The feedback coordinate and its variation use fixed upper entries.
-/

namespace HebbianEndpointTrueDivergence

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat scaledField filterAt secant)
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}

noncomputable def inverseAt (z : State k n) : Mat k k := (symOf z.2)⁻¹
noncomputable def gramAt (A : Mat n n) (z : State k n) : Mat k k :=
  filterAt z * A * (filterAt z)ᵀ

private theorem sym_feedback (y : UT k → ℝ) : (symOf y).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [symOf, h.le, h.not_ge]
  · subst j; rfl
  · simp [symOf, h.le, h.not_ge]

private theorem midpoint_self (F : Mat k n) : HebbianEndpointSecant.midpoint F F = F := by
  ext i j
  simp only [HebbianEndpointSecant.midpoint, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem gram_symm {A : Mat n n} (hA : A.IsSymm) (z : State k n) : (gramAt A z).IsSymm := by
  change (filterAt z * A * (filterAt z)ᵀ)ᵀ = _
  simp only [gramAt, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Varying the rectangular matrix while fixing the feedback. -/
theorem rect_secant (A : Mat n n) (z : State k n) (X : Mat k n) :
    Matrix.of ((secant A z z (Matrix.of.symm X,0)).1) = inverseAt z * X * A := by
  rw [HebbianEndpointSecant.secant_apply]
  change inverseAt z * (X - symOf (0 : UT k → ℝ) * filterAt z) * A = _
  have hz : symOf (0 : UT k → ℝ) = 0 := by
    ext i j
    simp [symOf]
  rw [hz, Matrix.zero_mul, sub_zero]

/-- Varying an arbitrary independent symmetric feedback coordinate while fixing the weights. -/
theorem feedback_secant (A : Mat n n) (z : State k n) (hN : (symOf z.2).PosDef)
    (y : UT k → ℝ) :
    (secant A z z (0,y)).2 = upper (-(inverseAt z * symOf y * gramAt A z) -
      (gramAt A z * symOf y * inverseAt z)) := by
  rw [HebbianEndpointSecant.secant_apply]
  dsimp only
  rw [midpoint_self]
  change upper ((inverseAt z * (0 - symOf y * filterAt z)) * A * (filterAt z)ᵀ +
    filterAt z * A * (inverseAt z * (0 - symOf y * filterAt z))ᵀ) = _
  have hi : (inverseAt z).IsSymm := Matrix.isHermitian_iff_isSymm.mp hN.inv.isHermitian
  simp only [gramAt, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_neg,
    Matrix.transpose_mul, (sym_feedback y).eq, hi.eq, Matrix.mul_assoc, sub_eq_add_neg]

/-- The determinant-density correction cancels tr(PQ) in the Fréchet
derivative of the actual endpoint field. Only A symmetry and N positivity are hypotheses. -/
theorem weighted_divergence {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) :
    LinearMap.trace ℝ _ (fderiv ℝ (scaledField A) z).toLinearMap +
        (inverseAt z * gramAt A z).trace =
      (inverseAt z).trace * (A.trace - (gramAt A z).trace) := by
  rw [(HebbianEndpointSecant.hasStrictFDerivAt_scaledField A hN.isUnit).hasFDerivAt.fderiv]
  apply HebbianJointTraceRaw.weighted_joint_trace
    (Matrix.isHermitian_iff_isSymm.mp hN.inv.isHermitian) (gram_symm hA z)
  · exact rect_secant A z
  · intro y e
    exact congrFun (feedback_secant A z hN y) e

end HebbianEndpointTrueDivergence
