import HebbianJointPersistence

/-! Quantitative one-time exclusion of a large inverse trace. This uses the
whole past lower bound H(r) ≥ H(s), so the event H(s) ≥ u need not be invariant. -/
namespace HebbianEndpointTailMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Finite-horizon form of the integrated weighted divergence. -/
theorem log_gain {s a d : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {L H L' H' : ℝ → ℝ} (hm : AntitoneOn H (Icc 1 s))
    (hL : ∀ r ∈ Icc 1 s, HasDerivWithinAt L (L' r) (Icc 1 s) r)
    (hH : ∀ r ∈ Icc 1 s, HasDerivWithinAt H (H' r) (Icc 1 s) r)
    (hdiv : ∀ r ∈ Icc 1 s, d*H r + a*H r*H' r ≤ L' r) :
    L 1+d*H s*(s-1)-a/2*(H 1)^2 ≤ L s := by
  let f (r : ℝ) := L r-a/2*(H r)^2-(d*H s)*r
  have hf (r : ℝ) (hr : r ∈ Icc 1 s) : HasDerivWithinAt f
      (L' r-a*H r*H' r-d*H s) (Icc 1 s) r := by
    apply (((hL r hr).sub (((hH r hr).pow 2).const_mul (a/2))).sub
      ((hasDerivWithinAt_id r (Icc 1 s)).const_mul (d*H s))).congr_deriv
    ring
  have hmo : MonotoneOn f (Icc 1 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 s)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h := interior_subset ht
    linarith only [hdiv t h,mul_le_mul_of_nonneg_left (hm h ⟨hs,le_rfl⟩ h.2) hd]
  have hi := hmo ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs
  dsimp only [f] at hi
  nlinarith only [hi,mul_nonneg ha (sq_nonneg (H s))]

/-- Markov's inequality restricted to the original initial patch; the density
may be specified just on that patch. -/
theorem measure_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {K S : Set X}
    {J : X → ℝ≥0∞} {c U : ℝ≥0∞} (hS : MeasurableSet S) (hsk : S ⊆ K)
    (hgain : ∀ x ∈ S, c ≤ J x)
    (harea : ∫⁻ x in K, J x ∂μ ≤ U) : c*μ S ≤ U := by
  calc
    c * μ S = ∫⁻ _ in S, c ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S, J x ∂μ := setLIntegral_mono' hS hgain
    _ ≤ ∫⁻ x in K, J x ∂μ := lintegral_mono_set hsk
    _ ≤ U := harea

end HebbianEndpointTailMeasure
