import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace OMA.HebbianLemmas

open Matrix
open OMA.S_aist_hebbian_antihebbian_global_stability

/-- Equilibrium algebra (H1): at any equilibrium with `M` positive definite and `τ ≠ 0`,
the neural filters `F = M⁻¹ * W` have orthonormal rows `F * Fᵀ = 1`. -/
theorem eq_filter_orthonormal {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef)
    (hW : rhsW A W M = 0) (hM0 : rhsM τ A W M = 0) :
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWA : M⁻¹ * W * A = W := by
    have h1 : M⁻¹ * W * A - W = 0 := by
      have h2 := congrArg ((2 : ℝ)⁻¹ • ·) hW
      simpa [rhsW, smul_smul] using h2
    exact sub_eq_zero.mp h1
  have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    have h1 : M⁻¹ * W * A * Wᵀ * M⁻¹ - M = 0 := by
      have h2 := congrArg (τ • ·) hM0
      simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ] using h2
    exact sub_eq_zero.mp h1
  have hWW : W * Wᵀ * M⁻¹ = M := by
    rwa [hWA] at hMA
  calc
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
      simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [hWW]
    _ = 1 := hMinvM

/-- Exact non-symmetrized algebraic coupling identity (all `k, n`, `τ ≠ 0`, SPD `M`):
`τ • (rhsM * M) = (W * Wᵀ - M * M) + (1/2) • (rhsW * Wᵀ)`. -/
theorem hebbian_coupling_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    τ • (rhsM τ A W M * M) =
      (W * Wᵀ - M * M) + (1 / 2 : ℝ) • (rhsW A W M * Wᵀ) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hL : τ • (rhsM τ A W M * M) = M⁻¹ * W * A * Wᵀ - M * M := by
    simp only [rhsM, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ, one_smul,
      Matrix.sub_mul, Matrix.mul_assoc, hMinvM, Matrix.mul_one]
  have hR : (1 / 2 : ℝ) • (rhsW A W M * Wᵀ) = M⁻¹ * W * A * Wᵀ - W * Wᵀ := by
    simp only [rhsW, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_assoc]
    norm_num
  rw [hL, hR]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

/-- Exact symmetric differential identity for `W * Wᵀ - 2 τ M²`, proved directly from
`hebbian_coupling_identity` and its transpose. -/
theorem hebbian_symm_diff_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • (W * Wᵀ - M * M) := by
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hrhsMT : (rhsM τ A W M)ᵀ = rhsM τ A W M := by
    simp only [rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hc := hebbian_coupling_identity τ hτ A W M hM
  have hcT := congrArg Matrix.transpose hc
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, hrhsMT, hMT, Matrix.transpose_transpose] at hcT
  have hsum : τ • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (2 : ℝ) • (W * Wᵀ - M * M) + (1 / 2 : ℝ) • (rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ) := by
    rw [smul_add, hc, hcT]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [show (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (2 : ℝ) • (τ • (rhsM τ A W M * M + M * rhsM τ A W M)) by rw [smul_smul]]
  rw [hsum]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact `O(k)`-invariant matrix ODE for `Z = Wᵀ * M⁻¹ * W` in terms of `Y = (M⁻¹ * W)ᵀ * (M⁻¹ * W)`
and `Z`, valid for all `k, n`, symmetric `A`, SPD `M`, and `τ ≠ 0`. -/
theorem hebbian_Z_ode_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    let F := M⁻¹ * W
    let Y := Fᵀ * F
    let Z := Wᵀ * M⁻¹ * W
    (rhsW A W M)ᵀ * M⁻¹ * W + Wᵀ * M⁻¹ * rhsW A W M -
      Wᵀ * M⁻¹ * rhsM τ A W M * M⁻¹ * W =
      (τ⁻¹ - 4) • Z + (4 * τ) • A -
        τ⁻¹ • ((Y - (2 * τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * A *
               (Y - (2 * τ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro F Y Z
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hY : Y = Wᵀ * M⁻¹ * M⁻¹ * W := by
    simp only [Y, F, Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
  have h1 : (rhsW A W M)ᵀ * M⁻¹ * W = (2 : ℝ) • (A * Y - Z) := by
    simp only [rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, hY, Z]
  have h2 : Wᵀ * M⁻¹ * rhsW A W M = (2 : ℝ) • (Y * A - Z) := by
    simp only [rhsW, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc, hY, Z]
  have h3 : Wᵀ * M⁻¹ * rhsM τ A W M * M⁻¹ * W = τ⁻¹ • (Y * A * Y - Z) := by
    simp only [rhsM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hY, Z]
    have hMM : M⁻¹ * (M * (M⁻¹ * W)) = M⁻¹ * W := by
      rw [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
    rw [hMM]
  have hsq : (Y - (2 * τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * A *
      (Y - (2 * τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Y * A * Y - (2 * τ) • (A * Y + Y * A) + (4 * τ * τ) • A := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, h3, hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hτ]
  ring

/-- Exact trace cancellation identity for the generalized energy
`E_0(W, M) = tr(W A Wᵀ) + 4 τ tr(M³/3 - M²/2)`:
the `± 4 tr(W A Wᵀ)` terms cancel identically for all `k, n`, symmetric `A`, SPD `M`, `τ ≠ 0`. -/
theorem hebbian_energy_trace_cancellation {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    (rhsW A W M * A * Wᵀ + W * A * (rhsW A W M)ᵀ +
      (4 * τ) • ((M * M - M) * rhsM τ A W M)).trace =
      (4 : ℝ) * (M⁻¹ * W * (A * A - A) * Wᵀ - (M * M * M - M * M)).trace := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have ht1 : (rhsW A W M * A * Wᵀ).trace =
      2 * ((M⁻¹ * W * A * A * Wᵀ).trace - (W * A * Wᵀ).trace) := by
    simp only [rhsW, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul, Matrix.mul_assoc]
  have ht2 : (W * A * (rhsW A W M)ᵀ).trace =
      2 * ((M⁻¹ * W * A * A * Wᵀ).trace - (W * A * Wᵀ).trace) := by
    have htr : (W * A * (rhsW A W M)ᵀ).trace = (rhsW A W M * A * Wᵀ).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
    rw [htr, ht1]
  have hM1 : (M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹)).trace = (W * A * Wᵀ).trace := by
    have h1 : M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = M * (W * A * Wᵀ) * M⁻¹ := by
      calc M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹)
          = M * (M * M⁻¹) * (W * A * Wᵀ) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M * (W * A * Wᵀ) * M⁻¹ := by rw [hMMinv, Matrix.mul_one]
    rw [h1, Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  have hM2 : (M * (M⁻¹ * W * A * Wᵀ * M⁻¹)).trace = (M⁻¹ * W * A * Wᵀ).trace := by
    have h1 : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = (W * A * Wᵀ) * M⁻¹ := by
      calc M * (M⁻¹ * W * A * Wᵀ * M⁻¹)
          = (M * M⁻¹) * (W * A * Wᵀ) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (W * A * Wᵀ) * M⁻¹ := by rw [hMMinv, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht3 : ((4 * τ) • ((M * M - M) * rhsM τ A W M)).trace =
      4 * ((W * A * Wᵀ).trace - (M⁻¹ * W * A * Wᵀ).trace -
           ((M * M * M).trace - (M * M).trace)) := by
    simp only [rhsM, Matrix.mul_smul, smul_smul]
    have hc : 4 * τ * τ⁻¹ = 4 := by field_simp [hτ]
    rw [hc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hM1, hM2]
  have hR : (M⁻¹ * W * (A * A - A) * Wᵀ - (M * M * M - M * M)).trace =
      (M⁻¹ * W * A * A * Wᵀ).trace - (M⁻¹ * W * A * Wᵀ).trace -
      ((M * M * M).trace - (M * M).trace) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_add, Matrix.trace_add, ht1, ht2, ht3, hR]
  ring

/-- Exact trace derivative identity for the global coercive dissipative barrier
`B(W, M) = tr(W Wᵀ) - 2 τ tr(M²) + (2 τ / (3 L)) tr(M³)` (for any `L ≠ 0`, `τ ≠ 0`,
symmetric `A`, SPD `M`):
when `A ≤ L • 1`, `tr(W A Wᵀ) ≤ L tr(W Wᵀ)` immediately implies
`dB/dt ≤ -2 tr(W Wᵀ) + 4 tr(M²) - (2 / L) tr(M³)`. -/
theorem hebbian_barrier_trace_identity {k n : ℕ} (τ L : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    ((rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
        (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M)) +
      (2 * τ / L) • (M * M * rhsM τ A W M)).trace =
      (-4 : ℝ) * (W * Wᵀ - M * M).trace +
      (2 / L) * ((W * A * Wᵀ).trace - (M * M * M).trace) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hsym := hebbian_symm_diff_identity τ hτ A hA W M hM
  have hM1 : (M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹)).trace = (W * A * Wᵀ).trace := by
    have h1 : M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = M * (W * A * Wᵀ) * M⁻¹ := by
      calc M * M * (M⁻¹ * W * A * Wᵀ * M⁻¹)
          = M * (M * M⁻¹) * (W * A * Wᵀ) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M * (W * A * Wᵀ) * M⁻¹ := by rw [hMMinv, Matrix.mul_one]
    rw [h1, Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  rw [Matrix.trace_add, hsym, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [rhsM, Matrix.mul_smul, smul_smul]
  have hc : 2 * τ / L * τ⁻¹ = 2 / L := by field_simp [hτ]
  rw [hc, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub, hM1]

/-- Elementary scalar inequality powering the matrix Lyapunov function for degenerate top-`k`
spectrum: `m³ - m² + m⁻¹ - 1 = (m - 1)² (m² + m + 1) / m ≥ 0` for all `m > 0`. -/
theorem scalar_lyap_nonneg {m : ℝ} (hm : 0 < m) :
    0 ≤ m ^ 3 - m ^ 2 + m⁻¹ - 1 := by
  have h : m ^ 3 - m ^ 2 + m⁻¹ - 1 = (m - 1) ^ 2 * (m ^ 2 + m + 1) / m := by
    field_simp [hm.ne']
    ring
  rw [h]
  positivity

end OMA.HebbianLemmas
