import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Real.Basic

namespace HebbianStationaryRank

open Matrix

/-- The Gram matrix of a stationary spectral response has trace equal to the
squared input eigenvalue times an integer bounded by the output dimension. -/
theorem trace_eq_scaled_rank {k n : ℕ} (B : Matrix (Fin k) (Fin n) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hcubic : (B * Bᵀ) * B = (μ ^ 2) • B) :
    ∃ r : ℕ, r ≤ k ∧ (B * Bᵀ).trace = μ ^ 2 * (r : ℝ) := by
  let G := B * Bᵀ
  let a := μ ^ 2
  have ha : a ≠ 0 := pow_ne_zero 2 hμ.ne'
  have hG : G * G = a • G := by
    change (B * Bᵀ) * (B * Bᵀ) = (μ^2) • (B * Bᵀ)
    rw [← Matrix.mul_assoc (B * Bᵀ), hcubic, Matrix.smul_mul]
  let P := a⁻¹ • G
  have hP : P * P = P := by
    change (a⁻¹ • G) * (a⁻¹ • G) = a⁻¹ • G
    rw [Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul a⁻¹ a G, inv_mul_cancel₀ ha, one_smul]
  have hid : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  let r := Module.finrank ℝ (LinearMap.range P.toLin')
  have htr : P.trace = (r : ℝ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hid).trace
  have hr : r ≤ k := by
    simpa [r] using Submodule.finrank_le (LinearMap.range P.toLin')
  refine ⟨r, hr, ?_⟩
  change G.trace = a * (r : ℝ)
  rw [← htr]
  change G.trace = a * (a⁻¹ • G).trace
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- Pointwise pinning on the response image implies the rectangular cubic identity. -/
theorem cubic_of_image_pinning {k n : ℕ} (B : Matrix (Fin k) (Fin n) ℝ) (μ : ℝ)
    (hp : ∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ ^ 2 • (B *ᵥ x)) :
    (B * Bᵀ) * B = (μ ^ 2) • B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simpa only [Matrix.mulVec_mulVec, Matrix.smul_mulVec] using hp x

/-- One finite set works simultaneously for every pinned response in the sector. -/
theorem finite_pinned_values (k n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ T : Finset ℝ, ∀ B : Matrix (Fin k) (Fin n) ℝ,
      (∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ ^ 2 • (B *ᵥ x)) →
      (B * Bᵀ).trace ∈ T := by
  classical
  refine ⟨(Finset.range (k + 1)).image (fun r : ℕ => μ ^ 2 * (r : ℝ)), ?_⟩
  intro B hp
  obtain ⟨r, hr, he⟩ := trace_eq_scaled_rank B hμ (cubic_of_image_pinning B μ hp)
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), he.symm⟩

/-- Transfer pinning by the full Gram matrix to the Gram matrix of a
single input sector. A symmetric idempotent matrix represents its projection. -/
theorem pinning_restrict_input {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (hp : ∀ x, P *ᵥ (Wᵀ *ᵥ ((W * P) *ᵥ x)) = Wᵀ *ᵥ ((W * P) *ᵥ x))
    (hg : ∀ x, (W * Wᵀ) *ᵥ ((W * P) *ᵥ x) = μ ^ 2 • ((W * P) *ᵥ x)) :
    ∀ x, ((W * P) * (W * P)ᵀ) *ᵥ ((W * P) *ᵥ x) = μ ^ 2 • ((W * P) *ᵥ x) := by
  intro x
  rw [Matrix.transpose_mul, hs, ← Matrix.mul_assoc (W * P), Matrix.mul_assoc W P P, hi,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp x, Matrix.mulVec_mulVec]
  exact hg x

end HebbianStationaryRank
