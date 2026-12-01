import HebbianFlowSecant
import HebbianWeightedImage

/-! Bound the integral of a variational determinant as the volume of an actual
finite-time image. Initial-state differentiability of the time map is derived
from the two-point lift instead of being an input assumption. -/
namespace HebbianFlowImage

open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise ENNReal

/-- The determinant in the volume estimate is the one reached by integrating
the diagonal variational ODE. Off-diagonal lifts enter only through their exact
two-point equation and their continuity at the initial point. -/
theorem variational_image_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {K D : Set E} (hK : MeasurableSet K)
    {a b : ℝ} (hab : a ≤ b) {φ : E → ℝ → E} {F : E → E} {B J : E → E → ℝ → E →L[ℝ] E}
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (F (φ y t)) (Icc a b) t)
    (hj : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (J x y)
      ((B x y t).comp (J x y t)) (Icc a b) t)
    (hja : ∀ x ∈ K, ∀ y ∈ K, J x y a = ContinuousLinearMap.id ℝ E)
    (hb : ∀ x ∈ K, ∀ y ∈ K, ∃ L : ℝ, ∀ t ∈ Ico a b, ‖B x y t‖ ≤ L)
    (he : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Ico a b,
      F (φ y t)-F (φ x t) = B x y t (φ y t-φ x t))
    (hc : ∀ x ∈ K, ContinuousWithinAt (fun y => J x y b) K x)
    (hinj : InjOn (fun x => φ x b) K) {r : ℝ} (hr : 0 ≤ r)
    (himage : (fun x => φ x b) '' K ⊆ r • D) (ρ : E → ℝ) (k : ℕ) {C : ℝ}
    (hC : ∀ y ∈ D, ρ y ≤ C) (hhom : ∀ y ∈ D, ρ (r • y) = r^k * ρ y) :
    ∫⁻ x in K, ENNReal.ofReal |(J x x b).det| * ENNReal.ofReal (ρ (φ x b)) ∂μ ≤
      (ENNReal.ofReal C * μ D) * (ENNReal.ofReal r)^(finrank ℝ E+k) := by
  exact HebbianWeightedImage.weighted_image_bound μ hK (fun x hx =>
    HebbianFlowSecant.derivative_of_lift hab hx hinit hφ (hj x hx) (hja x hx)
      (hb x hx) (he x hx) (hc x hx)) hinj hr himage ρ k hC hhom

end HebbianFlowImage
