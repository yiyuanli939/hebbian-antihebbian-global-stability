import HebbianEndpointTrueDivergence

namespace HebbianStrictScaledDivergence

open Matrix HebbianPhysicalPullback HebbianEndpointSecant HebbianEndpointTrueDivergence
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}

private noncomputable def scaleOutput (a b : ℝ) : State k n →L[ℝ] State k n :=
  (a • ContinuousLinearMap.fst ℝ _ _).prod (b • ContinuousLinearMap.snd ℝ _ _)

/-- Vector field at fixed rescaled time, with separate rectangular and symmetric coefficients. -/
noncomputable def fieldAt (a b : ℝ) (A : Mat n n) (z : State k n) :=
  scaleOutput a b (scaledField A z)

/-- True weighted divergence of the time-dependent rescaled physical field.
In scaled time s=e^(t/τ), take a=2τ and b=(s^(1-2τ))². -/
theorem weighted_divergence_at (a b : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) :
    LinearMap.trace ℝ _ (fderiv ℝ (fieldAt a b A) z).toLinearMap +
        (inverseAt z * (b • gramAt A z)).trace =
      (inverseAt z).trace * (a*A.trace - (b • gramAt A z).trace) := by
  let L := (scaleOutput (k := k) (n := n) a b).comp (secant A z z)
  have hd : HasFDerivAt (fieldAt a b A) L z :=
    (scaleOutput a b).hasFDerivAt.comp z (hasStrictFDerivAt_scaledField A hN.isUnit).hasFDerivAt
  rw [hd.fderiv]
  have hQ : (b • gramAt A z).IsSymm := by
    show (b • gramAt A z)ᵀ = _
    rw [Matrix.transpose_smul,(gram_symm hA z).eq]
  have hrect (X : Mat k n) : (L (X,0)).1 = inverseAt z * X * (a • A) := by
    change a • (secant A z z (Matrix.of.symm X,0)).1 = _
    rw [Matrix.mul_smul]
    exact congrArg (fun D : Mat k n => a • D) (rect_secant A z X)
  have hfb (y : UT k → ℝ) (e : UT k) :
      (L (0,y)).2 e = -((inverseAt z * symOf y * (b • gramAt A z)) e.1.1 e.1.2) -
        (((b • gramAt A z) * symOf y * inverseAt z) e.1.1 e.1.2) := by
    change b * ((secant A z z (0,y)).2 e) = _
    rw [feedback_secant A z hN y]
    simp only [upper,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [show a*A.trace = (a • A).trace by simp]
  apply HebbianJointTraceRaw.weighted_joint_trace (P := inverseAt z) (Q := b • gramAt A z)
    (Matrix.isHermitian_iff_isSymm.mp hN.inv.isHermitian) hQ
  · exact hrect
  · exact hfb

/-- Common scaling R=sW, N=sM keeps the filter unchanged. Away from the endpoint
the only additional term in the field is the linear rectangular drift. -/
noncomputable def commonField (τ s : ℝ) (A : Mat n n) (z : State k n) : State k n :=
  scaleOutput ((1-2*τ)/s) 0 z + fieldAt (2*τ) 1 A z

theorem commonField_apply (τ s : ℝ) (A : Mat n n) (z : State k n) :
    commonField τ s A z = (((1-2*τ)/s) • z.1+(2*τ) • Matrix.of.symm (filterAt z*A),
      upper (gramAt A z)) := by
  ext <;> simp [commonField,fieldAt,scaleOutput,scaledField,gramAt]

/-- Action on an arbitrary perturbation in the independent physical coordinates. -/
theorem common_fderiv_apply (τ s : ℝ) (A : Mat n n) (z v : State k n)
    (hN : (symOf z.2).PosDef) :
    fderiv ℝ (commonField τ s A) z v =
      (((1-2*τ)/s) • v.1 + (2*τ) • (secant A z z v).1, (secant A z z v).2) := by
  let D := scaleOutput (k := k) (n := n) ((1-2*τ)/s) 0
  let L := (scaleOutput (k := k) (n := n) (2*τ) 1).comp (secant A z z)
  have hl : HasFDerivAt (fieldAt (2*τ) 1 A) L z :=
    (scaleOutput (2*τ) 1).hasFDerivAt.comp z (hasStrictFDerivAt_scaledField A hN.isUnit).hasFDerivAt
  have hf : HasFDerivAt (commonField τ s A) (D+L) z := D.hasFDerivAt.add hl
  simp [hf.fderiv,D,L,scaleOutput]

/-- The determinant-density divergence of the scaled actual field has only
an additional explicit logarithmic-time drift. -/
theorem common_weighted_divergence (τ s : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hN : (symOf z.2).PosDef) :
    LinearMap.trace ℝ _ (fderiv ℝ (commonField τ s A) z).toLinearMap +
      (inverseAt z * gramAt A z).trace =
      (k*n:ℕ)*((1-2*τ)/s)+(inverseAt z).trace*(2*τ*A.trace-(gramAt A z).trace) := by
  let c := (1-2*τ)/s
  let D := scaleOutput (k := k) (n := n) c 0
  let L := (scaleOutput (k := k) (n := n) (2*τ) 1).comp (secant A z z)
  have hd : HasFDerivAt (fieldAt (2*τ) 1 A) L z :=
    (scaleOutput (2*τ) 1).hasFDerivAt.comp z (hasStrictFDerivAt_scaledField A hN.isUnit).hasFDerivAt
  have hf : HasFDerivAt (commonField τ s A) (D+L) z := D.hasFDerivAt.add hd
  have htr := weighted_divergence_at (2*τ) 1 hA z hN
  rw [hd.fderiv] at htr
  simp only [one_smul] at htr
  have hD : LinearMap.trace ℝ _ D.toLinearMap = (k*n:ℕ)*c := by
    rw [HebbianJointDivergence.trace_blocks]
    have he : (((LinearMap.fst ℝ _ _).comp D.toLinearMap).comp (LinearMap.inl ℝ _ _)) =
        c • (LinearMap.id : (Fin k → Fin n → ℝ) →ₗ[ℝ] _) := by ext; rfl
    have he' : (((LinearMap.snd ℝ _ _).comp D.toLinearMap).comp (LinearMap.inr ℝ _ _)) = 0 := by
      apply LinearMap.ext
      intro y
      funext i
      change (0:ℝ)*y i=0
      simp
    rw [he,he',map_zero,add_zero,map_smul,LinearMap.trace_id]
    have hdim : Module.finrank ℝ (Fin k → Fin n → ℝ) = k*n := by
      rw [Module.finrank_pi_fintype]
      simp
    simp [hdim, mul_comm]
  rw [hf.fderiv]
  change LinearMap.trace ℝ _ (D.toLinearMap+L.toLinearMap) + _ = _
  rw [map_add,hD,add_assoc,htr]

end HebbianStrictScaledDivergence
