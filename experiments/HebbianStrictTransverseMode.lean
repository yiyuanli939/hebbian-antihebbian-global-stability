import HebbianStrictScaledDivergence

namespace HebbianStrictTransverseMode

open Matrix HebbianPhysicalPullback HebbianEndpointSecant HebbianEndpointTrueDivergence
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianStrictScaledDivergence
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}

/-- Perturbations on a missing input eigendirection evolve by the full inverse
feedback on the output, even when its eigendirections rotate along the trajectory. -/
theorem missing_input_action (τ s μ : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) (X : Mat k n)
    (hR : X * A = μ • X) (horth : X * (filterAt z)ᵀ = 0) :
    fderiv ℝ (commonField τ s A) z (Matrix.of.symm X,0) =
      (((1-2*τ)/s) • Matrix.of.symm X +
        (2*τ) • Matrix.of.symm (μ • (inverseAt z * X)),0) := by
  let U := inverseAt z * X
  have hU : U * A = μ • U := by
    simp only [U,Matrix.mul_assoc,hR,Matrix.mul_smul]
  have hu : U * (filterAt z)ᵀ = 0 := by
    simp [U,Matrix.mul_assoc,horth]
  have hzero : (U*A) * (filterAt z)ᵀ = 0 := by simp [hU,Matrix.smul_mul,hu]
  have hzero' : filterAt z * A * Uᵀ = 0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,
      Matrix.transpose_zero,Matrix.mul_assoc] using congrArg Matrix.transpose hzero
  have hmid : HebbianEndpointSecant.midpoint (filterAt z) (filterAt z) = filterAt z := by
    ext i j
    simp only [HebbianEndpointSecant.midpoint,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have hz : symOf (0 : UT k → ℝ) = 0 := by ext i j; simp [symOf]
  have he : secant A z z (Matrix.of.symm X,0) =
      (Matrix.of.symm (μ • U),0) := by
    rw [secant_apply]
    dsimp only
    let dF := inverseAt z * (X - symOf (0 : UT k → ℝ) * filterAt z)
    let G := HebbianEndpointSecant.midpoint (filterAt z) (filterAt z)
    change (Matrix.of.symm (dF*A), upper (dF*A*Gᵀ+ G*A*dFᵀ)) = _
    dsimp only [dF,G]
    rw [hz,Matrix.zero_mul,sub_zero,hmid]
    change (Matrix.of.symm (U*A),upper (U*A*(filterAt z)ᵀ+filterAt z*A*Uᵀ)) = _
    rw [hzero,hzero',zero_add,hU]
    rfl
  rw [common_fderiv_apply τ s A z _ hN,he]

/-- For a missed input eigenvector v, the k-dimensional variation u vᵀ has
the coefficient (1-2τ)/s I + 2τμ N⁻¹ on u, in fixed output coordinates. -/
theorem missing_eigenvector_block (τ s μ : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) (v : Fin n → ℝ) (u : Fin k → ℝ)
    (hv : A *ᵥ v = μ • v) (hzero : filterAt z *ᵥ v = 0) :
    fderiv ℝ (commonField τ s A) z (Matrix.of.symm (vecMulVec u v),0) =
      (Matrix.of.symm (vecMulVec
        (((1-2*τ)/s) • u + (2*τ*μ) • (inverseAt z *ᵥ u)) v),0) := by
  have hr : vecMulVec u v * A = μ • vecMulVec u v := by
    rw [vecMulVec_mul, ← hA.eq,vecMul_transpose,hv,vecMulVec_smul]
  have ho : vecMulVec u v * (filterAt z)ᵀ = 0 := by
    rw [vecMulVec_mul,vecMul_transpose,hzero,vecMulVec_zero]
  rw [missing_input_action τ s μ hA z hN _ hr ho,mul_vecMulVec,add_vecMulVec,
    smul_vecMulVec,smul_vecMulVec]
  apply Prod.ext
  · ext i j
    change ((1-2*τ)/s)*(vecMulVec u v i j)+(2*τ)*(μ*(vecMulVec (inverseAt z *ᵥ u) v i j)) =
      ((1-2*τ)/s)*(vecMulVec u v i j)+(2*τ*μ)*(vecMulVec (inverseAt z *ᵥ u) v i j)
    ring
  · rfl

/-- When the left direction is itself a feedback eigenvector, the instantaneous
transverse multiplier is explicit in any dimension. -/
theorem isolated_mode (τ s η μ : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) (X : Mat k n)
    (hP : inverseAt z * X = η • X) (hR : X * A = μ • X)
    (horth : X * (filterAt z)ᵀ = 0) :
    fderiv ℝ (commonField τ s A) z (Matrix.of.symm X,0) =
      (((1-2*τ)/s)+2*τ*η*μ) • (Matrix.of.symm X,0) := by
  rw [missing_input_action τ s μ hA z hN X hR horth,hP]
  apply Prod.ext
  · ext i j
    change ((1-2*τ)/s)*(X i j)+(2*τ)*(μ*(η*(X i j))) = _*(X i j)
    ring
  · simp

end HebbianStrictTransverseMode
