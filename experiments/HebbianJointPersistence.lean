import HebbianPolynomialVolume
import HebbianRidgeTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Integration of the corrected weighted divergence and the resulting
null-set criterion, on one compact part of the joint initial coordinates. -/

namespace HebbianJointPersistence

open Set Filter Matrix MeasureTheory
open scoped Topology ENNReal

/-- The inverse-square trace remainder is the derivative of a bounded
correction to the logarithmic Jacobian. -/
theorem corrected_divergence {k n : ℕ}
    (F : Matrix (Fin k) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {ℓ a H : ℝ} (hl : 0 ≤ ℓ) (hp : 0 ≤ H)
    (hA : (A - ℓ • 1).PosSemidef)
    (hC : (1 + a • (N⁻¹ * N⁻¹) - F * Fᵀ).PosSemidef) :
    (ℓ * ((n:ℝ)-k)) * H + a * H * (-((N⁻¹*N⁻¹)*(F*A*Fᵀ)).trace)
      ≤ H * (A.trace - (F*A*Fᵀ).trace) := by
  have hh := mul_le_mul_of_nonneg_left
    (HebbianRidgeTrace.inverse_square_deficit F N A hl hA hC) hp
  linarith only [hh]

/-- Pointwise exponential growth, with rate and prefactor allowed to vary
among trajectories. Times start at one in the scaled ODE. -/
theorem exponential_jacobian {L H L' H' : ℝ → ℝ} {d a b : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a)
    (hL : ∀ s ≥ 1, HasDerivWithinAt L (L' s) (Ici 1) s)
    (hH : ∀ s ≥ 1, HasDerivWithinAt H (H' s) (Ici 1) s)
    (hdiv : ∀ s ≥ 1, d * H s + a * H s * H' s ≤ L' s)
    (hfloor : ∀ s ≥ 1, b ≤ H s) :
    ∃ c > (0:ℝ), ∀ s ≥ 1, c * Real.exp ((d*b)*s) ≤ Real.exp (L s) := by
  let f (s : ℝ) := L s - a/2*(H s)^2 - (d*b)*s
  have hf (s : ℝ) (hs : 1 ≤ s) : HasDerivWithinAt f
      (L' s - a * H s * H' s - d*b) (Ici 1) s := by
    apply (((hL s hs).sub (((hH s hs).pow 2).const_mul (a/2))).sub
      ((hasDerivWithinAt_id s (Ici 1)).const_mul (d*b))).congr_deriv
    ring
  have hm : MonotoneOn f (Ici (1:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun s hs => (hf s hs).continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).mono interior_subset)
    intro s hs
    have hh := interior_subset hs
    linarith [hdiv s hh, mul_le_mul_of_nonneg_left (hfloor s hh) hd.le]
  refine ⟨Real.exp (f 1), Real.exp_pos _, fun s hs => ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh := hm (le_refl (1:ℝ)) hs hs
  dsimp only [f] at hh ⊢
  linarith [mul_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (H s))]

/-- A polynomial integral bound for the actual weighted Jacobian excludes
all trajectories on which the inverse trace has a positive lower bound. -/
theorem positive_inverse_trace_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hK : MeasurableSet K) {L H L' H' : X → ℝ → ℝ} {d a : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (p : ℕ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmeas : ∀ n : ℕ, Measurable (fun x => Real.exp (L x ((n:ℝ)+1))))
    (hvol : ∀ n : ℕ, ∫⁻ x in K, ENNReal.ofReal (Real.exp (L x ((n:ℝ)+1))) ∂μ
      ≤ C * ((n:ℝ≥0∞)+1)^p)
    (hL : ∀ x ∈ K, ∀ s ≥ 1, HasDerivWithinAt (L x) (L' x s) (Ici 1) s)
    (hH : ∀ x ∈ K, ∀ s ≥ 1, HasDerivWithinAt (H x) (H' x s) (Ici 1) s)
    (hdiv : ∀ x ∈ K, ∀ s ≥ 1, d * H x s + a * H x s * H' x s ≤ L' x s) :
    μ {x ∈ K | ∃ b > (0:ℝ), ∀ s ≥ 1, b ≤ H x s} = 0 := by
  let B := {x ∈ K | ∃ b > (0:ℝ), ∀ s ≥ 1, b ≤ H x s}
  have he : B ∩ K = B := inter_eq_left.mpr (fun _ hx => hx.1)
  change μ B = 0
  rw [← he]
  apply HebbianPolynomialVolume.exponential_growth_subset_null hK hmeas hC p hvol
  rintro x ⟨hx,b,hb,hfloor⟩
  obtain ⟨c,hc,hg⟩ := exponential_jacobian hd ha (hL x hx) (hH x hx) (hdiv x hx) hfloor
  exact ⟨c,hc,d*b,mul_pos hd hb, Eventually.of_forall (fun n => hg _ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))⟩

end HebbianJointPersistence
