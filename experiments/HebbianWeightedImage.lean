import Mathlib.MeasureTheory.Function.Jacobian
import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-! A polynomial image-volume bound in the endpoint argument. The fixed initial
normalization of the density is unnecessary for pointwise exponential growth. -/
namespace HebbianWeightedImage

open Matrix MeasureTheory MeasureTheory.Measure Set Module
open scoped Pointwise ENNReal

/-- Change of variables on the actual injective flow map. A density homogeneous
of degree k on an image contained in r times a fixed bounded set costs exactly
k powers in addition to the physical dimension. -/
theorem weighted_image_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {K D : Set E} (hK : MeasurableSet K)
    {f : E → E} {L : E → E →L[ℝ] E} (hf : ∀ x ∈ K, HasFDerivWithinAt f (L x) K x)
    (hinj : InjOn f K) {r : ℝ} (hr : 0 ≤ r) (himage : f '' K ⊆ r • D)
    (ρ : E → ℝ) (k : ℕ) {b : ℝ} (hb : ∀ y ∈ D, ρ y ≤ b)
    (hhom : ∀ y ∈ D, ρ (r • y) = r^k * ρ y) :
    ∫⁻ x in K, ENNReal.ofReal |(L x).det| * ENNReal.ofReal (ρ (f x)) ∂μ ≤
      (ENNReal.ofReal b * μ D) * (ENNReal.ofReal r)^(finrank ℝ E + k) := by
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hK hf hinj
    (fun y => ENNReal.ofReal (ρ y))]
  calc
    _ ≤ ∫⁻ _ in f '' K, ENNReal.ofReal (r^k*b) ∂μ := by
      apply setLIntegral_mono measurable_const
      intro x hx
      obtain ⟨y,hy,rfl⟩ := himage hx
      exact ENNReal.ofReal_le_ofReal ((hhom y hy).le.trans
        (mul_le_mul_of_nonneg_left (hb y hy) (pow_nonneg hr k)))
    _ ≤ ∫⁻ _ in r • D, ENNReal.ofReal (r^k*b) ∂μ := lintegral_mono_set himage
    _ = _ := by
      rw [setLIntegral_const, addHaar_smul_of_nonneg μ hr,
        ENNReal.ofReal_mul (pow_nonneg hr k), ENNReal.ofReal_pow hr, ENNReal.ofReal_pow hr, pow_add]
      ac_rfl

/-- The determinant of the actual packed feedback has the required degree. -/
theorem feedback_density_smul {k n : ℕ} (r : ℝ)
    (x : (Fin k → Fin n → ℝ) × (OMA.S_aist_hebbian_antihebbian_global_stability.UT k → ℝ)) :
    let ρ := fun y : (Fin k → Fin n → ℝ) × (OMA.S_aist_hebbian_antihebbian_global_stability.UT k → ℝ) =>
      (OMA.S_aist_hebbian_antihebbian_global_stability.symOf y.2).det
    ρ (r • x) = r^k * ρ x := by
  dsimp only
  have hs : OMA.S_aist_hebbian_antihebbian_global_stability.symOf (r • x.2) =
      r • OMA.S_aist_hebbian_antihebbian_global_stability.symOf x.2 := by
    ext i j
    by_cases h : i ≤ j <;> simp [OMA.S_aist_hebbian_antihebbian_global_stability.symOf,h]
  change (OMA.S_aist_hebbian_antihebbian_global_stability.symOf (r • x.2)).det = _
  rw [hs,Matrix.det_smul,Fintype.card_fin]

end HebbianWeightedImage
