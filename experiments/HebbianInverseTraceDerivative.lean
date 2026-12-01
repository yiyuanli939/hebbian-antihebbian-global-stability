import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Derivative of the inverse feedback trace
The feedback path is specified entrywise, as in the physical equations. Only
invertibility at the time under consideration is required. -/

namespace HebbianInverseTraceDerivative

open scoped Matrix.Norms.Operator
open Matrix

variable {k : ℕ} {N : ℝ → Matrix (Fin k) (Fin k) ℝ}
  {Q : Matrix (Fin k) (Fin k) ℝ} {S : Set ℝ} {t : ℝ}

/-- The full inverse derivative along a matrix path, including at one-sided times. -/
theorem inverse_deriv_within
    (hN : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Q i j) S t)
    (hinv : (N t).det ≠ 0) :
    HasDerivWithinAt (fun s => (N s)⁻¹) (-((N t)⁻¹ * Q * (N t)⁻¹)) S t := by
  let hu : IsUnit (N t) := (N t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hinv)
  have hd : HasDerivWithinAt N Q S t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hN i)
  have hI := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at hI
  have h := hI.comp_hasDerivWithinAt t hd
  simp only [Matrix.coe_units_inv, hu.unit_spec, Matrix.nonsing_inv_eq_ringInverse,
    Function.comp_def] at h ⊢
  convert! h using 0

/-- The exact trace identity H' = -tr(N⁻² Q), with a derivative within any time set. -/
theorem inverse_trace_deriv_within
    (hN : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Q i j) S t)
    (hinv : (N t).det ≠ 0) :
    HasDerivWithinAt (fun s => (N s)⁻¹.trace) (-(((N t)⁻¹)^2 * Q).trace) S t := by
  have hd := inverse_deriv_within hN hinv
  have hd' := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hd i) i)
  rw [pow_two, ← Matrix.trace_mul_cycle (N t)⁻¹ Q (N t)⁻¹, ← Matrix.trace_neg]
  exact hd'

/-- Interior-time form of the inverse feedback trace derivative. -/
theorem inverse_trace_deriv
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (Q i j) t)
    (hinv : (N t).det ≠ 0) :
    HasDerivAt (fun s => (N s)⁻¹.trace) (-(((N t)⁻¹)^2 * Q).trace) t :=
  hasDerivWithinAt_univ.mp (inverse_trace_deriv_within
    (fun i j => (hN i j).hasDerivWithinAt) hinv)

end HebbianInverseTraceDerivative
