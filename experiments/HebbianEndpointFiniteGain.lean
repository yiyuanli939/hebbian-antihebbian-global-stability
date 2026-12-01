import HebbianEndpointTrueDivergence
import HebbianEndpointCutoffInvariants
import HebbianFundamentalDetPositive
import HebbianEndpointTailMeasure
import HebbianInverseTraceDerivative

/-! # Finite-time weighted volume gain for the rescaled endpoint field -/

namespace HebbianEndpointFiniteGain

open Set Matrix Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat filterAt scaledField secant)
open HebbianEndpointTrueDivergence (inverseAt gramAt)
open scoped Topology

variable {k n m : ℕ}

noncomputable def feedback (z : State k n) : Mat k k := symOf z.2
noncomputable def defect (z : State k n) : Mat k k :=
  of z.1 * (of z.1)ᵀ - feedback z * feedback z

/-- In the independent upper coordinates the derivative of the unpacked
feedback is the entire symmetric Gram matrix. -/
theorem feedback_derivative {A : Mat n n} (hA : A.IsSymm) {z : ℝ → State k n}
    {S : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z (scaledField A (z t)) S t)
    (i j : Fin k) : HasDerivWithinAt (fun r => feedback (z r) i j)
      (gramAt A (z t) i j) S t := by
  by_cases hij : i ≤ j
  · simp only [feedback,symOf,Matrix.of_apply,hij,reduceDIte]
    exact hasDerivWithinAt_pi.mp hz.snd ⟨(i,j),hij⟩
  · simp only [feedback,symOf,Matrix.of_apply,hij,reduceDIte]
    have hd := hasDerivWithinAt_pi.mp hz.snd ⟨(j,i),(le_total i j).resolve_left hij⟩
    change HasDerivWithinAt _ (gramAt A (z t) j i) _ _ at hd
    rwa [(HebbianEndpointTrueDivergence.gram_symm hA (z t)).apply i j] at hd

/-- The initial defect upper bound gives the positive-semidefinite ridge
remainder everywhere the actual scaled orbit is defined. -/
theorem ridge_slack {z z₀ : State k n} {a : ℝ} (hN : (feedback z).PosDef)
    (hc : defect z = defect z₀) (hbound : (a • (1 : Mat k k) - defect z₀).PosSemidef) :
    (1 + a • (inverseAt z * inverseAt z) - filterAt z * (filterAt z)ᵀ).PosSemidef := by
  rw [← hc] at hbound
  let N := feedback z
  let P := N⁻¹
  let R := of z.1
  have hd := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hN.inv.isHermitian).eq
  have hp : P * (N*N) * P = 1 := by
    calc P * (N*N) * P = (P*N)*(N*P) := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [show P*N=1 from N.nonsing_inv_mul hd,
                           show N*P=1 from N.mul_nonsing_inv hd, Matrix.one_mul]
  have h := hbound.mul_mul_conjTranspose_same P
  rw [show Pᴴ = P from hN.inv.isHermitian.eq] at h
  change (P * (a • 1 - (R*Rᵀ - N*N)) * P).PosSemidef at h
  change (1 + a • (P*P) - (P*R)*(P*R)ᵀ).PosSemidef
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hp,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  simp only [Matrix.transpose_mul, hPT, Matrix.mul_assoc] at h ⊢
  convert h using 1
  abel

/-- Matrix of the actual field derivative in a fixed basis. -/
noncomputable def coefficient (b : Module.Basis (Fin m) ℝ (State k n)) (A : Mat n n)
    (z : State k n) : Mat m m :=
  LinearMap.toMatrix b b (fderiv ℝ (scaledField A) z).toLinearMap

/-- The variational coefficient has continuous trace on a positive feedback trajectory. -/
theorem trace_continuous (b : Module.Basis (Fin m) ℝ (State k n)) (A : Mat n n)
    {z : ℝ → State k n} {S : Set ℝ} (hz : ContinuousOn z S)
    (hp : ∀ t ∈ S, (feedback (z t)).PosDef) :
    ContinuousOn (fun t => (coefficient b A (z t)).trace) S := by
  let trLin : (State k n →L[ℝ] State k n) →ₗ[ℝ] ℝ :=
    { toFun := fun T => (LinearMap.toMatrix b b T.toLinearMap).trace
      map_add' := fun T U => by simp [map_add]
      map_smul' := fun c T => by simp [map_smul] }
  have hc : ContinuousOn (fun t => secant A (z t) (z t)) S := by
    intro t ht
    have hn := (hp t ht).isUnit
    exact (HebbianEndpointSecant.continuousAt_secant A hn hn).comp_continuousWithinAt
      (f := fun u => (z u,z u)) ((hz t ht).prodMk (hz t ht))
  apply (trLin.toContinuousLinearMap.continuous.comp_continuousOn hc).congr
  intro t ht
  change (LinearMap.toMatrix b b (fderiv ℝ (scaledField A) (z t)).toLinearMap).trace = _
  rw [(HebbianEndpointSecant.hasStrictFDerivAt_scaledField A (hp t ht).isUnit).hasFDerivAt.fderiv]
  rfl

/-- The unnormalized image density is (det J)(det N). Its logarithmic
derivative is computed from J' = D(scaledField) J and the actual field ODE. -/
theorem log_weight_derivative (b : Module.Basis (Fin m) ℝ (State k n))
    {A : Mat n n} (hA : A.IsSymm) {z : ℝ → State k n} {J : ℝ → Mat m m}
    {S : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z (scaledField A (z t)) S t)
    (hp : (feedback (z t)).PosDef) (hj : 0 < (J t).det)
    (hJ : ∀ i j, HasDerivWithinAt (fun r => J r i j)
      ((coefficient b A (z t) * J t) i j) S t) :
    HasDerivWithinAt (fun r => Real.log ((J r).det * (feedback (z r)).det))
      ((inverseAt (z t)).trace * (A.trace - (gramAt A (z t)).trace)) S t := by
  have hinv := (feedback (z t)).nonsing_inv_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have h := HebbianWeightedLiouville.log_weightedDet_within (N₀ := (1 : Mat k k))
    hJ (feedback_derivative hA hz) hinv hj hp.det_pos (by simp)
  simp only [HebbianWeightedLiouville.weightedDet,Matrix.det_one,div_one] at h
  apply h.congr_deriv
  rw [coefficient, ← LinearMap.trace_eq_matrix_trace ℝ b]
  exact HebbianEndpointTrueDivergence.weighted_divergence hA (z t) hp

/-- As N' is positive semidefinite, differentiation and cyclicity give the
sign of the inverse trace derivative. -/
theorem trace_rate_nonneg {A : Mat n n} (hA : A.PosSemidef) {z : State k n}
    (hp : (feedback z).PosDef) :
    0 ≤ ((inverseAt z * inverseAt z) * gramAt A z).trace := by
  have hQ : (gramAt A z).PosSemidef := by
    simpa only [gramAt,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (filterAt z)
  have h := (hQ.mul_mul_conjTranspose_same (inverseAt z)).trace_nonneg
  rw [show (inverseAt z)ᴴ = inverseAt z from hp.inv.isHermitian.eq] at h
  rwa [Matrix.trace_mul_cycle (inverseAt z) (gramAt A z) (inverseAt z)] at h

/-- Finite-horizon gain along one actual scaled solution. Only the initial
feedback is assumed positive and only the initial Gram defect is bounded. -/
theorem matrix_log_gain (b : Module.Basis (Fin m) ℝ (State k n))
    {s a ℓ : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hkn : k ≤ n)
    {A : Mat n n} (hA : A.PosSemidef) (hfloor : (A - ℓ • 1).PosSemidef)
    {z : ℝ → State k n} {J : ℝ → Mat m m} (hp : (feedback (z 1)).PosDef)
    (hbound : (a • (1 : Mat k k) - defect (z 1)).PosSemidef)
    (hz : ∀ t ∈ Icc 1 s, HasDerivWithinAt z (scaledField A (z t)) (Icc 1 s) t)
    (hJ₀ : J 1 = 1)
    (hJ : ∀ t ∈ Icc 1 s, ∀ i j, HasDerivWithinAt (fun r => J r i j)
      ((coefficient b A (z t) * J t) i j) (Icc 1 s) t) :
    0 < (J s).det * (feedback (z s)).det ∧
    Real.log (feedback (z 1)).det +
      (ℓ * ((n : ℝ) - k)) * (inverseAt (z s)).trace * (s-1) -
      a/2 * (inverseAt (z 1)).trace ^ 2 ≤
      Real.log ((J s).det * (feedback (z s)).det) := by
  let H := fun t => (inverseAt (z t)).trace
  let H' := fun t => -((inverseAt (z t) * inverseAt (z t)) * gramAt A (z t)).trace
  let d := ℓ * ((n : ℝ) - (k : ℝ))
  have hd : 0 ≤ d := mul_nonneg hℓ (sub_nonneg.mpr (by exact_mod_cast hkn))
  have hasym := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hu (t) (ht : t ∈ Icc 1 s) := HebbianEndpointCutoffInvariants.packed_invariants
    (χ := fun _ => 1) hA hp (fun _ _ => zero_le_one) (fun r hr => by simpa only [one_smul] using hz r hr) ht
  have hpos (t) (ht : t ∈ Icc 1 s) : (feedback (z t)).PosDef := (hu t ht).2.1
  have hct := trace_continuous b A (fun t ht => (hz t ht).continuousWithinAt) hpos
  have hjpos (t) (ht : t ∈ Icc 1 s) : 0 < (J t).det := by
    have hsub : Icc 1 t ⊆ Icc 1 s := Icc_subset_Icc_right ht.2
    exact HebbianFundamentalDetPositive.fundamental_det_pos ht.1 hJ₀ (hct.mono hsub)
      (fun r hr i j => (hJ r (hsub hr) i j).mono hsub)
  have hh (t) (ht : t ∈ Icc 1 s) : HasDerivWithinAt H (H' t) (Icc 1 s) t := by
    simpa only [H,H',inverseAt,feedback,pow_two] using
      HebbianInverseTraceDerivative.inverse_trace_deriv_within
        (feedback_derivative hasym (hz t ht)) (hpos t ht).det_pos.ne'
  have hm : AntitoneOn H (Icc 1 s) := by
    have hneg : MonotoneOn (fun t => -H t) (Icc 1 s) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 s)
        (fun t ht => (hh t ht).neg.continuousWithinAt)
        (fun t ht => (hh t (interior_subset ht)).neg.mono interior_subset)
      intro t ht
      simpa only [H', neg_neg] using trace_rate_nonneg hA (hpos t (interior_subset ht))
    exact fun t ht u hu htu => neg_le_neg_iff.mp (hneg ht hu htu)
  have gain := HebbianEndpointTailMeasure.log_gain hs ha hd hm
    (fun t ht => log_weight_derivative b hasym (hz t ht) (hpos t ht) (hjpos t ht) (hJ t ht))
    hh (fun t ht => HebbianJointPersistence.corrected_divergence
      (filterAt (z t)) (feedback (z t)) A hℓ (hpos t ht).inv.posSemidef.trace_nonneg hfloor
      (ridge_slack (hpos t ht) (hu t ht).2.2 hbound))
  exact ⟨mul_pos (hjpos s ⟨hs,le_rfl⟩) (hpos s ⟨hs,le_rfl⟩).det_pos,
    by simpa only [H,d,hJ₀,Matrix.det_one,one_mul] using gain⟩

/-- The same fundamental operator as in the image-area formula can be used.
Its matrix satisfies the genuine variational equation in any fixed basis. -/
theorem operator_gain {s a ℓ H₀ : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hkn : k ≤ n)
    {A : Mat n n} (hA : A.PosSemidef) (hfloor : (A - ℓ • 1).PosSemidef)
    {z : ℝ → State k n} {J : ℝ → State k n →L[ℝ] State k n} (hp : (feedback (z 1)).PosDef)
    (hbound : (a • (1 : Mat k k) - defect (z 1)).PosSemidef)
    (hH₀ : (inverseAt (z 1)).trace ≤ H₀)
    (hz : ∀ t ∈ Icc 1 s, HasDerivWithinAt z (scaledField A (z t)) (Icc 1 s) t)
    (hJ₀ : J 1 = ContinuousLinearMap.id ℝ (State k n))
    (hJ : ∀ t ∈ Icc 1 s, HasDerivWithinAt J
      ((secant A (z t) (z t)).comp (J t)) (Icc 1 s) t) :
    (feedback (z 1)).det *
      Real.exp ((ℓ * ((n : ℝ) - k)) * (inverseAt (z s)).trace * (s-1) - a/2 * H₀^2)
      ≤ (J s).det * (feedback (z s)).det := by
  let b := Module.finBasis ℝ (State k n)
  let T := fun (Y : State k n →L[ℝ] State k n) => LinearMap.toMatrix b b Y.toLinearMap
  have hinit : T (J 1) = 1 := by simp [T,hJ₀]
  have htpos (t) (ht : t ∈ Icc 1 s) : (feedback (z t)).PosDef :=
    (HebbianEndpointCutoffInvariants.packed_invariants (χ := fun _ => 1) hA hp
      (fun _ _ => zero_le_one) (fun r hr => by simpa only [one_smul] using hz r hr) ht).2.1
  have hjm (t) (ht : t ∈ Icc 1 s) (i j) : HasDerivWithinAt (fun u => T (J u) i j)
      ((coefficient b A (z t) * T (J t)) i j) (Icc 1 s) t := by
    let e : (State k n →L[ℝ] State k n) →ₗ[ℝ] ℝ :=
      { toFun := fun Y => T Y i j
        map_add' := fun U V => by simp [T,map_add]
        map_smul' := fun c Y => by simp [T,map_smul] }
    have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hJ t ht)
    apply h.congr_deriv
    change LinearMap.toMatrix b b ((secant A (z t) (z t)).comp (J t)).toLinearMap i j = _
    rw [ContinuousLinearMap.toLinearMap_comp,LinearMap.toMatrix_comp b b b]
    rw [coefficient,(HebbianEndpointSecant.hasStrictFDerivAt_scaledField A
      (htpos t ht).isUnit).hasFDerivAt.fderiv]
  obtain ⟨hw,hg⟩ := matrix_log_gain b hs ha hℓ hkn hA hfloor hp hbound hz hinit hjm
  have heq : (T (J s)).det = (J s).det := LinearMap.det_toMatrix b (J s).toLinearMap
  rw [heq] at hw hg
  have hpow := pow_le_pow_left₀ hp.inv.posSemidef.trace_nonneg hH₀ 2
  change (inverseAt (z 1)).trace^2 ≤ H₀^2 at hpow
  rw [← Real.exp_log hp.det_pos, ← Real.exp_add]
  apply (Real.exp_le_exp.mpr ?_).trans (Real.exp_log hw).le
  change Real.log (feedback (z 1)).det + _ ≤ _
  linarith only [hg, mul_le_mul_of_nonneg_left hpow (show 0 ≤ a/2 by positivity)]

end HebbianEndpointFiniteGain
