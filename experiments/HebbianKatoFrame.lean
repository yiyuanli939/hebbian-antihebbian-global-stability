import HebbianOrderedSplitting
import HebbianLinearFlowExistence
import HebbianQuarticLyapunov

/-!
# Smooth Spectral Projection, Kato Parallel-Transport Block Frame, Exact Block ODE, and Sylvester Bound

Formalization of Sections 2 and 3 of `HebbianCollapseGeneralK.md`:
1. Smooth real spectral projection `specProj c M` via the compact real integral
   `(1 / 2) • 1 + π⁻¹ • ∫ θ in 0..(π / 2), (M - c • 1) * (cos²θ • 1 + sin²θ • (M - c • 1)²)⁻¹ dθ`,
   with exact spectral diagonalization, idempotence, symmetry, commutation, trace, and `C¹` derivative.
2. Global linear ODE existence on `[T₀, ∞)` stitched from `HebbianLinearFlowExistence.exists_linear_path`,
   and Kato parallel transport `Q' = (P' P - P P') Q` preserving orthogonality and diagonalizing `P(t)`.
3. Exclusion of complete collapse (`r = 0` impossible when `W 0 ≠ 0`, Lemma 2.2).
4. Exact 5-equation block-frame ODE, condition-number-free algebraic Sylvester bound (zero infinite series),
   and `L²`/`L¹` tail bounds plus exponential convergence `Q(t) → Q_∞` (Lemma 3.1).
-/

namespace HebbianKatoFrame

open Matrix Set Filter MeasureTheory
open scoped MatrixOrder Topology
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOrderedMinmax HebbianOrderedContinuity HebbianOrderedSplitting
open HebbianLinearFlowExistence HebbianQuarticLyapunov

/-! ### Section 1. Smooth Real Spectral Projection `specProj` -/

/-- The positive-definite denominator `cos²θ • 1 + sin²θ • (M - c • 1)²` in `specProj`. -/
noncomputable def specProjDenom {k : ℕ} (c : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (θ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Real.cos θ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) +
    (Real.sin θ ^ 2) • ((M - c • 1) * (M - c • 1))

/-- The matrix integrand `(M - c • 1) * (specProjDenom c M θ)⁻¹`. -/
noncomputable def specProjIntegrand {k : ℕ} (c : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (θ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (M - c • 1) * (specProjDenom c M θ)⁻¹

/-- Smooth real spectral projection onto eigenvalues of `M` strictly greater than `c`,
defined via a compact-interval real integral without complex contour integrals. -/
noncomputable def specProj {k : ℕ} (c : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) +
    Real.pi⁻¹ • Matrix.of fun i j =>
      ∫ θ in (0 : ℝ)..(Real.pi / 2), specProjIntegrand c M θ i j

/-- Integrand for the directional derivative of `specProj c` at `M` along `M'`. -/
noncomputable def specProjDerivIntegrand {k : ℕ} (c : ℝ)
    (M M' : Matrix (Fin k) (Fin k) ℝ) (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let A := M - c • (1 : Matrix (Fin k) (Fin k) ℝ)
  let Ginv := (specProjDenom c M θ)⁻¹
  M' * Ginv - A * Ginv * ((Real.sin θ ^ 2) • (M' * A + A * M')) * Ginv

/-- Directional derivative of `specProj c` at `M` along `M'`. -/
noncomputable def specProjDeriv {k : ℕ} (c : ℝ) (M M' : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Real.pi⁻¹ • Matrix.of fun i j =>
    ∫ θ in (0 : ℝ)..(Real.pi / 2), specProjDerivIntegrand c M M' θ i j

private theorem scalar_denom_pos {y : ℝ} (hy : y ≠ 0) (θ : ℝ) :
    0 < Real.cos θ ^ 2 + Real.sin θ ^ 2 * y ^ 2 := by
  by_cases hc : Real.cos θ = 0
  · have hs : Real.sin θ ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [hc] at h
      linarith
    rw [hc, hs]
    positivity
  · have h1 : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hc
    have h2 : 0 ≤ Real.sin θ ^ 2 * y ^ 2 := by positivity
    linarith

/-- Exact 1D scalar integral underlying `specProj`: for `y ≠ 0`,
`π⁻¹ * ∫₀^{π/2} y / (cos²θ + sin²θ · y²) dθ = ±1/2` according to the sign of `y`. -/
theorem scalar_specProj_integral {y : ℝ} (hy : y ≠ 0) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        y / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * y ^ 2) =
      if 0 < y then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  let g (θ : ℝ) : ℝ := y / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * y ^ 2)
  have hg_cont : Continuous g := by
    refine continuous_const.div ?_ fun θ => (scalar_denom_pos hy θ).ne'
    exact (Real.continuous_cos.pow 2).add ((Real.continuous_sin.pow 2).mul continuous_const)
  have hftc : ∀ b ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      ∫ θ in (0 : ℝ)..b, g θ = Real.arctan (y * Real.tan b) := by
    intro b hb
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun x => Real.arctan (y * Real.tan x)) (g θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hb.1] at hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hb.2⟩
      have hcos : Real.cos θ ≠ 0 := hcos_pos.ne'
      have h1 : HasDerivAt (fun x => y * Real.tan x) (y * (1 / Real.cos θ ^ 2)) θ :=
        (Real.hasDerivAt_tan hcos).const_mul y
      have h2 := (Real.hasDerivAt_arctan (y * Real.tan θ)).comp θ h1
      apply h2.congr_deriv
      dsimp only [g]
      rw [Real.tan_eq_sin_div_cos]
      have hd : Real.cos θ ^ 2 + Real.sin θ ^ 2 * y ^ 2 ≠ 0 := (scalar_denom_pos hy θ).ne'
      have hden : 1 + (y * (Real.sin θ / Real.cos θ)) ^ 2 ≠ 0 := by positivity
      field_simp [hcos, hd, hden]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable 0 b)
    simpa [Real.tan_zero, mul_zero, Real.arctan_zero] using hint
  have hlhs : Tendsto (fun b => ∫ θ in (0 : ℝ)..b, g θ) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ)) :=
    (intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ b in 𝓝[<] (Real.pi / 2),
      (∫ θ in (0 : ℝ)..b, g θ) = Real.arctan (y * Real.tan b) := by
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with b hb
    exact hftc b ⟨hb.1.le, hb.2⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  split_ifs with hpos
  · have hrhs : Tendsto (fun b => Real.arctan (y * Real.tan b)) (𝓝[<] (Real.pi / 2))
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Tendsto.const_mul_atTop hpos Real.tendsto_tan_pi_div_two)
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) = Real.pi / 2 :=
      tendsto_nhds_unique hlhs (hrhs.congr' (hev.mono fun _ h => h.symm))
    change Real.pi⁻¹ * (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) = 1 / 2
    rw [heq]
    field_simp [hpi]
  · have hneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hy
    have hrhs : Tendsto (fun b => Real.arctan (y * Real.tan b)) (𝓝[<] (Real.pi / 2))
        (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (Tendsto.const_mul_atTop_of_neg hneg Real.tendsto_tan_pi_div_two)
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) = -(Real.pi / 2) :=
      tendsto_nhds_unique hlhs (hrhs.congr' (hev.mono fun _ h => h.symm))
    change Real.pi⁻¹ * (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) = -(1 / 2)
    rw [heq]
    field_simp [hpi]

private theorem hermitian_spectral_real {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) :
    let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem

private theorem conj_diag_inv {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)
      = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * (1 : Matrix (Fin k) (Fin k) ℝ) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hd i)]
          · simp [hij]
    _ = 1 := by simpa only [Matrix.mul_one] using hU1

/-- For any real symmetric `M` with no eigenvalue equal to `c`, `specProjDenom c M θ` is
positive definite for every real angle `θ`. -/
theorem specProjDenom_posDef {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) (θ : ℝ) :
    (specProjDenom c M θ).PosDef := by
  obtain ⟨hU1, hU2, hspec⟩ := hermitian_spectral_real hM
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let ev := hM.eigenvalues
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hA : M - c • (1 : Matrix (Fin k) (Fin k) ℝ) = U * Matrix.diagonal (fun i => ev i - c) * Uᵀ := by
    have hc : c • (1 : Matrix (Fin k) (Fin k) ℝ) = U * Matrix.diagonal (fun _ => c) * Uᵀ := by
      rw [show Matrix.diagonal (fun _ : Fin k => c) = c • (1 : Matrix (Fin k) (Fin k) ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hdiag : Matrix.diagonal (fun i => ev i - c) =
        Matrix.diagonal ev - Matrix.diagonal (fun _ => c) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc M - c • 1 = U * Matrix.diagonal ev * Uᵀ - U * Matrix.diagonal (fun _ => c) * Uᵀ := by
            rw [← hspec, ← hc]
      _ = U * (Matrix.diagonal ev - Matrix.diagonal (fun _ => c)) * Uᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ev i - c) * Uᵀ := by rw [← hdiag]
  have hA2 : (M - c • 1) * (M - c • 1) = U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ := by
    rw [hA]
    calc U * Matrix.diagonal (fun i => ev i - c) * Uᵀ * (U * Matrix.diagonal (fun i => ev i - c) * Uᵀ)
        = U * Matrix.diagonal (fun i => ev i - c) * (Uᵀ * U) *
            Matrix.diagonal (fun i => ev i - c) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ev i - c) * Matrix.diagonal (fun i => ev i - c)) * Uᵀ := by
            rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [sq]
  have hG : specProjDenom c M θ =
      U * Matrix.diagonal (fun i => Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2) * Uᵀ := by
    unfold specProjDenom
    rw [hA2]
    have hc1 : (Real.cos θ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) =
        U * Matrix.diagonal (fun _ => Real.cos θ ^ 2) * Uᵀ := by
      rw [show Matrix.diagonal (fun _ : Fin k => Real.cos θ ^ 2) =
          (Real.cos θ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hs1 : (Real.sin θ ^ 2) • (U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ) =
        U * Matrix.diagonal (fun i => Real.sin θ ^ 2 * (ev i - c) ^ 2) * Uᵀ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hc1, hs1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hG]
  have hd_pos : (Matrix.diagonal (fun i => Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact scalar_denom_pos (sub_ne_zero.mpr (hgap i)) θ
  have hU_unit : IsUnit U.det := by
    have : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    exact isUnit_of_mul_eq_one _ _ this
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd_pos.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hU_unit)

/-- Exact spectral diagonalization of `specProj c M` whenever `M` is Hermitian with no
eigenvalue equal to `c`. -/
theorem specProj_eq_conj_diagonal {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) :
    specProj c M =
      (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) *
      Matrix.diagonal (fun i => if c < hM.eigenvalues i then (1 : ℝ) else 0) *
      (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)ᵀ := by
  obtain ⟨hU1, hU2, hspec⟩ := hermitian_spectral_real hM
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let ev := hM.eigenvalues
  have hA : M - c • (1 : Matrix (Fin k) (Fin k) ℝ) = U * Matrix.diagonal (fun i => ev i - c) * Uᵀ := by
    have hc : c • (1 : Matrix (Fin k) (Fin k) ℝ) = U * Matrix.diagonal (fun _ => c) * Uᵀ := by
      rw [show Matrix.diagonal (fun _ : Fin k => c) = c • (1 : Matrix (Fin k) (Fin k) ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hdiag : Matrix.diagonal (fun i => ev i - c) =
        Matrix.diagonal ev - Matrix.diagonal (fun _ => c) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc M - c • 1 = U * Matrix.diagonal ev * Uᵀ - U * Matrix.diagonal (fun _ => c) * Uᵀ := by
            rw [← hspec, ← hc]
      _ = U * (Matrix.diagonal ev - Matrix.diagonal (fun _ => c)) * Uᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ev i - c) * Uᵀ := by rw [← hdiag]
  have hint_eq : ∀ θ : ℝ, specProjIntegrand c M θ =
      U * Matrix.diagonal (fun i =>
        (ev i - c) / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)) * Uᵀ := by
    intro θ
    have hA2 : (M - c • 1) * (M - c • 1) = U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ := by
      rw [hA]
      calc U * Matrix.diagonal (fun i => ev i - c) * Uᵀ * (U * Matrix.diagonal (fun i => ev i - c) * Uᵀ)
          = U * Matrix.diagonal (fun i => ev i - c) * (Uᵀ * U) *
              Matrix.diagonal (fun i => ev i - c) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ev i - c) * Matrix.diagonal (fun i => ev i - c)) * Uᵀ := by
              rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hG : specProjDenom c M θ =
        U * Matrix.diagonal (fun i => Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2) * Uᵀ := by
      unfold specProjDenom
      rw [hA2]
      have hc1 : (Real.cos θ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) =
          U * Matrix.diagonal (fun _ => Real.cos θ ^ 2) * Uᵀ := by
        rw [show Matrix.diagonal (fun _ : Fin k => Real.cos θ ^ 2) =
            (Real.cos θ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) by
          ext i j; by_cases hij : i = j <;> simp [hij]]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      have hs1 : (Real.sin θ ^ 2) • (U * Matrix.diagonal (fun i => (ev i - c) ^ 2) * Uᵀ) =
          U * Matrix.diagonal (fun i => Real.sin θ ^ 2 * (ev i - c) ^ 2) * Uᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hc1, hs1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hGinv : (specProjDenom c M θ)⁻¹ =
        U * Matrix.diagonal (fun i => (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)⁻¹) * Uᵀ := by
      rw [hG]
      exact conj_diag_inv hU1 hU2 fun i => (scalar_denom_pos (sub_ne_zero.mpr (hgap i)) θ).ne'
    unfold specProjIntegrand
    rw [hA, hGinv]
    calc U * Matrix.diagonal (fun i => ev i - c) * Uᵀ *
          (U * Matrix.diagonal (fun i => (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun i => ev i - c) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ev i - c) *
            Matrix.diagonal (fun i => (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)⁻¹)) * Uᵀ := by
            rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
            (ev i - c) / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [div_eq_mul_inv]
  have hmat_int : Real.pi⁻¹ • Matrix.of (fun a b =>
        ∫ θ in (0 : ℝ)..(Real.pi / 2), specProjIntegrand c M θ a b) =
      U * Matrix.diagonal (fun i => if c < ev i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * Uᵀ := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hpt : ∀ θ, specProjIntegrand c M θ a b =
        ∑ i : Fin k, U a i * U b i *
          ((ev i - c) / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)) := by
      intro θ
      rw [hint_eq θ]
      simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hsc := scalar_specProj_integral (sub_ne_zero.mpr (hgap i))
      have hcond : (0 < ev i - c) ↔ (c < ev i) := sub_pos
      simp only [hcond] at hsc
      calc Real.pi⁻¹ * (U a i * U b i *
              ∫ θ in (0 : ℝ)..(Real.pi / 2),
                (ev i - c) / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2))
          = U a i * (Real.pi⁻¹ *
              ∫ θ in (0 : ℝ)..(Real.pi / 2),
                (ev i - c) / (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (ev i - c) ^ 2)) * U b i := by ring
        _ = U a i * (if c < ev i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * U b i := by rw [hsc]
    · intro i _
      refine (continuous_const.mul (continuous_const.div ?_ fun θ =>
        (scalar_denom_pos (sub_ne_zero.mpr (hgap i)) θ).ne')).intervalIntegrable 0 (Real.pi / 2)
      exact (Real.continuous_cos.pow 2).add ((Real.continuous_sin.pow 2).mul continuous_const)
  unfold specProj
  rw [hmat_int]
  have hhalf : (1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) =
      U * Matrix.diagonal (fun _ => (1 / 2 : ℝ)) * Uᵀ := by
    rw [show Matrix.diagonal (fun _ : Fin k => (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  rw [hhalf, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hc : c < ev i <;> simp [hc]; norm_num
  · simp [hij]

theorem specProj_symm {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) :
    (specProj c M)ᵀ = specProj c M := by
  rw [specProj_eq_conj_diagonal hM hgap]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

theorem specProj_idem {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) :
    specProj c M * specProj c M = specProj c M := by
  obtain ⟨_, hU2, _⟩ := hermitian_spectral_real hM
  rw [specProj_eq_conj_diagonal hM hgap]
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let d : Fin k → ℝ := fun i => if c < hM.eigenvalues i then 1 else 0
  calc U * Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal d * Uᵀ)
      = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Matrix.diagonal d * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; dsimp only [d]; split_ifs <;> simp
          · simp [hij]

theorem specProj_comm {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) :
    M * specProj c M = specProj c M * M := by
  obtain ⟨_, hU2, hspec⟩ := hermitian_spectral_real hM
  rw [specProj_eq_conj_diagonal hM hgap]
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let d : Fin k → ℝ := fun i => if c < hM.eigenvalues i then 1 else 0
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  calc U * Matrix.diagonal hM.eigenvalues * Uᵀ * (U * Matrix.diagonal d * Uᵀ)
      = U * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal hM.eigenvalues * Matrix.diagonal d) * Uᵀ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal hM.eigenvalues) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_comm]
          · simp [hij]
    _ = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal hM.eigenvalues * Uᵀ := by
          rw [hU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal hM.eigenvalues * Uᵀ) := by
          simp only [Matrix.mul_assoc]

theorem specProj_mulVec_of_gt {k : ℕ} {c μ : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) {v : Fin k → ℝ}
    (hv : M *ᵥ v = μ • v) (hμ : c < μ) : specProj c M *ᵥ v = v := by
  obtain ⟨hU1, hU2, hspec⟩ := hermitian_spectral_real hM
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let w := Uᵀ *ᵥ v
  have hw : ∀ i, hM.eigenvalues i * w i = μ * w i := by
    intro i
    have h1 : Matrix.diagonal hM.eigenvalues *ᵥ w = μ • w := by
      calc Matrix.diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ v)
          = (Uᵀ * U) *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by rw [hU2, Matrix.one_mulVec]
        _ = Uᵀ *ᵥ ((U * Matrix.diagonal hM.eigenvalues * Uᵀ) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (M *ᵥ v) := by rw [← hspec]
        _ = Uᵀ *ᵥ (μ • v) := by rw [hv]
        _ = μ • w := Matrix.mulVec_smul _ _ _
    have hi := congrFun h1 i
    simpa [Matrix.mulVec_diagonal] using hi
  rw [specProj_eq_conj_diagonal hM hgap]
  change (U * Matrix.diagonal (fun i => if c < hM.eigenvalues i then (1 : ℝ) else 0) * Uᵀ) *ᵥ v = v
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hd : Matrix.diagonal (fun i => if c < hM.eigenvalues i then (1 : ℝ) else 0) *ᵥ w = w := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hci : c < hM.eigenvalues i
    · simp [hci]
    · have hne : hM.eigenvalues i ≠ μ := ne_of_lt (lt_of_le_of_lt (le_of_not_gt hci) hμ)
      have hwi : w i = 0 := by
        have h := hw i
        have : (hM.eigenvalues i - μ) * w i = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      simp [hci, hwi]
  change U *ᵥ (Matrix.diagonal _ *ᵥ w) = v
  rw [hd, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]

theorem specProj_mulVec_of_lt {k : ℕ} {c μ : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) {v : Fin k → ℝ}
    (hv : M *ᵥ v = μ • v) (hμ : μ < c) : specProj c M *ᵥ v = 0 := by
  obtain ⟨_, hU2, hspec⟩ := hermitian_spectral_real hM
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  let w := Uᵀ *ᵥ v
  have hw : ∀ i, hM.eigenvalues i * w i = μ * w i := by
    intro i
    have h1 : Matrix.diagonal hM.eigenvalues *ᵥ w = μ • w := by
      calc Matrix.diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ v)
          = (Uᵀ * U) *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by rw [hU2, Matrix.one_mulVec]
        _ = Uᵀ *ᵥ ((U * Matrix.diagonal hM.eigenvalues * Uᵀ) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (M *ᵥ v) := by rw [← hspec]
        _ = Uᵀ *ᵥ (μ • v) := by rw [hv]
        _ = μ • w := Matrix.mulVec_smul _ _ _
    simpa [Matrix.mulVec_diagonal] using congrFun h1 i
  rw [specProj_eq_conj_diagonal hM hgap]
  change (U * Matrix.diagonal (fun i => if c < hM.eigenvalues i then (1 : ℝ) else 0) * Uᵀ) *ᵥ v = 0
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hd : Matrix.diagonal (fun i => if c < hM.eigenvalues i then (1 : ℝ) else 0) *ᵥ w = 0 := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hci : c < hM.eigenvalues i
    · have hne : hM.eigenvalues i ≠ μ := ne_of_gt (lt_trans hμ hci)
      have hwi : w i = 0 := by
        have h := hw i
        have : (hM.eigenvalues i - μ) * w i = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      simp [hci, hwi]
    · simp [hci]
  change U *ᵥ (Matrix.diagonal _ *ᵥ w) = 0
  rw [hd, Matrix.mulVec_zero]

theorem specProj_trace {k : ℕ} {c : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hgap : ∀ i, hM.eigenvalues i ≠ c) :
    (specProj c M).trace = ((Finset.univ.filter fun i => c < hM.eigenvalues i).card : ℝ) := by
  obtain ⟨_, hU2, _⟩ := hermitian_spectral_real hM
  rw [specProj_eq_conj_diagonal hM hgap, Matrix.trace_mul_cycle, hU2, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp [Finset.sum_boole]

/-! #### Matrix Calculus Helpers for `specProj` Differentiability -/

private theorem continuousOn_matrix_mul {X : Type*} [TopologicalSpace X] {a b c : ℕ}
    {U : X → Matrix (Fin a) (Fin b) ℝ} {V : X → Matrix (Fin b) (Fin c) ℝ} {s : Set X}
    (hU : ∀ i j, ContinuousOn (fun x => U x i j) s)
    (hV : ∀ i j, ContinuousOn (fun x => V x i j) s) (i : Fin a) (j : Fin c) :
    ContinuousOn (fun x => (U x * V x) i j) s := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finset_sum _ fun l _ => (hU i l).mul (hV l j)

private theorem continuousOn_matrix_det {X : Type*} [TopologicalSpace X] {k : ℕ}
    {G : X → Matrix (Fin k) (Fin k) ℝ} {s : Set X}
    (hG : ∀ i j, ContinuousOn (fun x => G x i j) s) :
    ContinuousOn (fun x => (G x).det) s := by
  simp only [Matrix.det_apply]
  refine continuousOn_finset_sum _ fun σ _ => ?_
  have hprod : ContinuousOn (fun x => ∏ i : Fin k, G x (σ i) i) s :=
    continuousOn_finset_prod _ fun i _ => hG (σ i) i
  simpa only [Units.smul_def, zsmul_eq_mul] using continuousOn_const.mul hprod

private theorem continuousOn_matrix_inv {X : Type*} [TopologicalSpace X] {k : ℕ}
    {G : X → Matrix (Fin k) (Fin k) ℝ} {s : Set X}
    (hG : ∀ i j, ContinuousOn (fun x => G x i j) s)
    (hdet : ∀ x ∈ s, (G x).det ≠ 0) (i j : Fin k) :
    ContinuousOn (fun x => (G x)⁻¹ i j) s := by
  have hdet_c : ContinuousOn (fun x => (G x).det) s := continuousOn_matrix_det hG
  have hadj_c : ContinuousOn (fun x => (G x).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    refine continuousOn_matrix_det (G := fun x => (G x).updateRow j (Pi.single i 1)) fun a b => ?_
    by_cases haj : a = j
    · subst haj; simp [Matrix.updateRow_self]; exact continuousOn_const
    · simp [Matrix.updateRow_ne haj]; exact hG a b
  have heq : EqOn (fun x => (G x)⁻¹ i j) (fun x => ((G x).det)⁻¹ * (G x).adjugate i j) s := by
    intro x _
    simp [Matrix.inv_def, Ring.inverse]
  exact ((hdet_c.inv₀ hdet).mul hadj_c).congr heq

private theorem hasDerivAt_matrix_mul {a b c : ℕ}
    {U : ℝ → Matrix (Fin a) (Fin b) ℝ} {V : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {U' : Matrix (Fin a) (Fin b) ℝ} {V' : Matrix (Fin b) (Fin c) ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivAt (fun u => U u i j) (U' i j) t)
    (hV : ∀ i j, HasDerivAt (fun u => V u i j) (V' i j) t) (i : Fin a) (j : Fin c) :
    HasDerivAt (fun u => (U u * V u) i j) ((U' * V t + U t * V') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hU i l).mul (hV l j)

private theorem differentiableAt_matrix_det {k : ℕ} {G : ℝ → Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hG : ∀ i j, DifferentiableAt ℝ (fun u => G u i j) t) :
    DifferentiableAt ℝ (fun u => (G u).det) t := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  have hprod : DifferentiableAt ℝ (fun u => ∏ i : Fin k, G u (σ i) i) t :=
    DifferentiableAt.fun_finset_prod fun i _ => hG (σ i) i
  simpa only [Units.smul_def, zsmul_eq_mul] using (differentiableAt_const _).mul hprod

private theorem hasDerivAt_matrix_inv {k : ℕ} {G : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {G' : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) (G' i j) t) (hdet : (G t).det ≠ 0) (i j : Fin k) :
    HasDerivAt (fun u => (G u)⁻¹ i j) (-((G t)⁻¹ * G' * (G t)⁻¹) i j) t := by
  have hGdiff : ∀ a b, DifferentiableAt ℝ (fun u => G u a b) t := fun a b => (hG a b).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun u => (G u).det) t := differentiableAt_matrix_det hGdiff
  have hinv_diff : ∀ a b, DifferentiableAt ℝ (fun u => (G u)⁻¹ a b) t := by
    intro a b
    have hadj : DifferentiableAt ℝ (fun u => (G u).adjugate a b) t := by
      simp only [Matrix.adjugate_apply]
      refine differentiableAt_matrix_det (G := fun u => (G u).updateRow b (Pi.single a 1)) fun r c => ?_
      by_cases hrb : r = b
      · subst hrb; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hrb]; exact hGdiff r c
    have heq : (fun u => (G u)⁻¹ a b) = fun u => ((G u).det)⁻¹ * (G u).adjugate a b := by
      funext u; simp [Matrix.inv_def, Ring.inverse]
    rw [heq]
    exact (hdet_diff.inv hdet).mul hadj
  let H' : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => deriv (fun u => (G u)⁻¹ a b) t
  have hH : ∀ a b, HasDerivAt (fun u => (G u)⁻¹ a b) (H' a b) t := fun a b =>
    (hinv_diff a b).hasDerivAt
  have hev_det : ∀ᶠ u in 𝓝 t, (G u).det ≠ 0 :=
    hdet_diff.continuousAt.eventually_ne hdet
  have hprod0 : G' * (G t)⁻¹ + G t * H' = 0 := by
    ext a b
    have h1 := hasDerivAt_matrix_mul hG hH a b
    have h2 : HasDerivAt (fun u => (G u * (G u)⁻¹) a b) 0 t := by
      refine (hasDerivAt_const t ((1 : Matrix (Fin k) (Fin k) ℝ) a b)).congr_of_eventuallyEq ?_
      filter_upwards [hev_det] with u hu
      rw [Matrix.mul_nonsing_inv (G u) (isUnit_iff_ne_zero.mpr hu)]
    exact h1.unique h2
  have hH_eq : H' = -((G t)⁻¹ * G' * (G t)⁻¹) := by
    have hleft : (G t)⁻¹ * G t = 1 := Matrix.nonsing_inv_mul (G t) (isUnit_iff_ne_zero.mpr hdet)
    have hmul := congrArg ((G t)⁻¹ * ·) hprod0
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hleft, Matrix.one_mul] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  simpa only [hH_eq] using hH i j

/-- Differentiability of `t ↦ specProj c (M t)` along any `C¹` matrix path near a point `t₀`
where `M t₀` is symmetric and has no eigenvalue equal to `c`. -/
theorem specProj_hasDerivAt {k : ℕ} {c t₀ : ℝ} {s : Set ℝ}
    {M M' : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hs : IsOpen s) (ht₀ : t₀ ∈ s)
    (hM_deriv : ∀ t ∈ s, ∀ i j, HasDerivAt (fun u => M u i j) (M' t i j) t)
    (hM'_cont : ∀ i j, ContinuousOn (fun t => M' t i j) s)
    (hM₀ : (M t₀).IsHermitian) (hgap₀ : ∀ i, hM₀.eigenvalues i ≠ c) (i j : Fin k) :
    HasDerivAt (fun u => specProj c (M u) i j) (specProjDeriv c (M t₀) (M' t₀) i j) t₀ := by
  have hM_cont : ∀ a b, ContinuousOn (fun t => M t a b) s := fun a b t ht =>
    (hM_deriv t ht a b).continuousAt.continuousWithinAt
  -- Joint continuity of specProjDenom on s ×ˢ univ
  have hG_cont : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => specProjDenom c (M p.1) p.2 a b) (s ×ˢ univ) := by
    have hA_cont : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => (M p.1 - c • (1 : Matrix (Fin k) (Fin k) ℝ)) a b)
        (s ×ˢ univ) := fun a b => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hM_cont a b).comp continuous_fst.continuousOn (fun p hp => hp.1)).sub continuousOn_const
    have hA2_cont := continuousOn_matrix_mul hA_cont hA_cont
    intro a b
    unfold specProjDenom
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2 ^ 2) (s ×ˢ univ) :=
      ((Real.continuous_cos.comp continuous_snd).pow 2).continuousOn
    have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2 ^ 2) (s ×ˢ univ) :=
      ((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn
    exact (hcos.mul continuousOn_const).add (hsin.mul (hA2_cont a b))
  have hdet_cont : ContinuousOn (fun p : ℝ × ℝ => (specProjDenom c (M p.1) p.2).det) (s ×ˢ univ) :=
    continuousOn_matrix_det hG_cont
  -- Tube lemma: det ≠ 0 on closedBall t₀ ε ×ˢ Icc 0 (π / 2)
  let W_open : Set (ℝ × ℝ) := {p | p.1 ∈ s ∧ (specProjDenom c (M p.1) p.2).det ≠ 0}
  have hW_open : IsOpen W_open := by
    have h1 : IsOpen (s ×ˢ (univ : Set ℝ)) := hs.prod isOpen_univ
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hp1 : p ∈ s ×ˢ (univ : Set ℝ) := ⟨hp.1, trivial⟩
    have hc : ContinuousAt (fun q : ℝ × ℝ => (specProjDenom c (M q.1) q.2).det) p :=
      hdet_cont.continuousAt (h1.mem_nhds hp1)
    filter_upwards [h1.mem_nhds hp1, hc.eventually_ne hp.2] with q hq1 hq2
    exact ⟨hq1.1, hq2⟩
  have hsub : ({t₀} : Set ℝ) ×ˢ Icc (0 : ℝ) (Real.pi / 2) ⊆ W_open := by
    rintro ⟨t, θ⟩ ⟨ht, _⟩
    simp only [mem_singleton_iff] at ht
    subst ht
    exact ⟨ht₀, (Matrix.isUnit_iff_isUnit_det _).mp (specProjDenom_posDef hM₀ hgap₀ θ).isUnit |>.ne_zero⟩
  obtain ⟨u, v, hu_open, _, ht₀u, hIv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW_open hsub
  obtain ⟨δ, hδ_pos, hball_u⟩ := Metric.isOpen_iff.mp hu_open t₀ (ht₀u rfl)
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hcb_u : Metric.closedBall t₀ ε ⊆ u :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_u
  have hK_sub : Metric.closedBall t₀ ε ×ˢ Icc (0 : ℝ) (Real.pi / 2) ⊆ W_open :=
    (prod_mono hcb_u hIv).trans huv
  let Kbox : Set (ℝ × ℝ) := Metric.closedBall t₀ ε ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hK_compact : IsCompact Kbox := (isCompact_closedBall t₀ ε).prod isCompact_Icc
  have hK_s : Kbox ⊆ s ×ˢ univ := fun p hp => ⟨(hK_sub hp).1, trivial⟩
  -- Continuity of integrand and deriv integrand on Kbox
  have hGinv_K : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => (specProjDenom c (M p.1) p.2)⁻¹ a b) Kbox :=
    fun a b => continuousOn_matrix_inv (fun r l => (hG_cont r l).mono hK_s)
      (fun p hp => (hK_sub hp).2) a b
  have hA_K : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => (M p.1 - c • (1 : Matrix (Fin k) (Fin k) ℝ)) a b) Kbox :=
    fun a b => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hM_cont a b).comp continuous_fst.continuousOn (fun p hp => (hK_sub hp).1)).sub continuousOn_const
  have hM'_K : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => M' p.1 a b) Kbox := fun a b =>
    (hM'_cont a b).comp continuous_fst.continuousOn (fun p hp => (hK_sub hp).1)
  have hF_K : ∀ a b, ContinuousOn (fun p : ℝ × ℝ => specProjIntegrand c (M p.1) p.2 a b) Kbox :=
    fun a b => continuousOn_matrix_mul hA_K hGinv_K a b
  have hF'_K : ContinuousOn (fun p : ℝ × ℝ => specProjDerivIntegrand c (M p.1) (M' p.1) p.2 i j) Kbox := by
    unfold specProjDerivIntegrand
    have h1 := continuousOn_matrix_mul hM'_K hGinv_K i j
    have hMA := continuousOn_matrix_mul hM'_K hA_K
    have hAM := continuousOn_matrix_mul hA_K hM'_K
    have hmid : ∀ a b, ContinuousOn (fun p : ℝ × ℝ =>
        ((Real.sin p.2 ^ 2) • (M' p.1 * (M p.1 - c • 1) + (M p.1 - c • 1) * M' p.1)) a b) Kbox :=
      fun a b => by
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        exact ((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn.mul
          ((hMA a b).add (hAM a b))
    have hAG := continuousOn_matrix_mul hA_K hGinv_K
    have h2 := continuousOn_matrix_mul (continuousOn_matrix_mul hAG hmid) hGinv_K i j
    exact h1.sub h2
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hF'_K
  -- Pointwise derivative for every t ∈ ball t₀ ε and θ ∈ Icc 0 (π / 2)
  have hpt_deriv : ∀ θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun u => specProjIntegrand c (M u) θ i j)
        (specProjDerivIntegrand c (M t) (M' t) θ i j) t := by
    intro θ hθ t ht
    have hθI : θ ∈ Icc (0 : ℝ) (Real.pi / 2) := by
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
    have hpK : (t, θ) ∈ Kbox := ⟨Metric.ball_subset_closedBall ht, hθI⟩
    have hts : t ∈ s := (hK_sub hpK).1
    have hdet_ne : (specProjDenom c (M t) θ).det ≠ 0 := (hK_sub hpK).2
    have hA_d : ∀ a b, HasDerivAt (fun u => (M u - c • (1 : Matrix (Fin k) (Fin k) ℝ)) a b)
        (M' t a b) t := fun a b => by
      simp only [Matrix.sub_apply]
      exact (hM_deriv t hts a b).sub_const _
    have hA2_d := hasDerivAt_matrix_mul hA_d hA_d
    have hG_d : ∀ a b, HasDerivAt (fun u => specProjDenom c (M u) θ a b)
        (((Real.sin θ ^ 2) • (M' t * (M t - c • 1) + (M t - c • 1) * M' t)) a b) t := fun a b => by
      unfold specProjDenom
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using (hasDerivAt_const t _).add ((hA2_d a b).const_mul (Real.sin θ ^ 2))
    have hGinv_d := hasDerivAt_matrix_inv hG_d hdet_ne
    have hprod := hasDerivAt_matrix_mul hA_d hGinv_d i j
    apply hprod.congr_deriv
    unfold specProjDerivIntegrand
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_neg, Matrix.neg_apply,
      Matrix.mul_assoc]
    ring
  -- Apply Leibniz rule for interval integrals
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hI_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ => specProjIntegrand c (M t) θ i j)
    (F' := fun t θ => specProjDerivIntegrand c (M t) (M' t) θ i j)
    (bound := fun _ => B)
    (Metric.ball_mem_nhds t₀ hε_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds t₀ hε_pos] with t ht
      have hc : ContinuousOn (fun θ => specProjIntegrand c (M t) θ i j) (Icc 0 (Real.pi / 2)) :=
        (hF_K i j).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨Metric.ball_subset_closedBall ht, hθ⟩)
      exact (hc.mono (by rw [Set.uIoc_of_le hpi2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      have hc : ContinuousOn (fun θ => specProjIntegrand c (M t₀) θ i j) (Icc 0 (Real.pi / 2)) :=
        (hF_K i j).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨Metric.mem_closedBall_self hε_pos.le, hθ⟩)
      exact hc.intervalIntegrable_of_Icc hpi2)
    (by
      have hc : ContinuousOn (fun θ => specProjDerivIntegrand c (M t₀) (M' t₀) θ i j)
          (Icc 0 (Real.pi / 2)) :=
        hF'_K.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨Metric.mem_closedBall_self hε_pos.le, hθ⟩)
      exact (hc.mono (by rw [Set.uIoc_of_le hpi2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (Filter.Eventually.of_forall fun θ hθ t ht => by
      rw [Set.uIoc_of_le hpi2] at hθ
      exact hB (t, θ) ⟨Metric.ball_subset_closedBall ht, ⟨hθ.1.le, hθ.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall hpt_deriv)
  unfold specProj specProjDeriv
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simpa using (hasDerivAt_const t₀ _).add (hI_deriv.2.const_mul Real.pi⁻¹)

/-- Continuity of `t ↦ specProjDeriv c (M t) (M' t) i j` on any set `S` where `M, M'` are
continuous and `M t` is Hermitian with no eigenvalue equal to `c`. -/
theorem specProjDeriv_continuousOn {k : ℕ} {c : ℝ} {S : Set ℝ}
    {M M' : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hM_cont : ∀ a b, ContinuousOn (fun t => M t a b) S)
    (hM'_cont : ∀ a b, ContinuousOn (fun t => M' t a b) S)
    (hM_herm : ∀ t ∈ S, (M t).IsHermitian)
    (hgap : ∀ t ∈ S, ∀ l, (hM_herm t ‹_›).eigenvalues l ≠ c) (i j : Fin k) :
    ContinuousOn (fun t => specProjDeriv c (M t) (M' t) i j) S := by
  let f : S → ℝ → ℝ := fun t θ => specProjDerivIntegrand c (M t.1) (M' t.1) θ i j
  have hM_sub : ∀ a b, Continuous (fun p : S × ℝ => M p.1.1 a b) := fun a b =>
    (continuousOn_iff_continuous_restrict.mp (hM_cont a b)).comp continuous_fst
  have hM'_sub : ∀ a b, Continuous (fun p : S × ℝ => M' p.1.1 a b) := fun a b =>
    (continuousOn_iff_continuous_restrict.mp (hM'_cont a b)).comp continuous_fst
  have hA_sub : ∀ a b, Continuous (fun p : S × ℝ => (M p.1.1 - c • (1 : Matrix (Fin k) (Fin k) ℝ)) a b) :=
    fun a b => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (hM_sub a b).sub continuous_const
  have hG_sub : ∀ a b, Continuous (fun p : S × ℝ => specProjDenom c (M p.1.1) p.2 a b) := by
    have hA2 := fun a b => continuousOn_univ.mp (continuousOn_matrix_mul
      (fun r l => (hA_sub r l).continuousOn) (fun r l => (hA_sub r l).continuousOn) a b)
    intro a b
    unfold specProjDenom
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((Real.continuous_cos.comp continuous_snd).pow 2).mul continuous_const).add
      (((Real.continuous_sin.comp continuous_snd).pow 2).mul (hA2 a b))
  have hGinv_sub : ∀ a b, Continuous (fun p : S × ℝ => (specProjDenom c (M p.1.1) p.2)⁻¹ a b) :=
    fun a b => continuousOn_univ.mp (continuousOn_matrix_inv
      (fun r l => (hG_sub r l).continuousOn)
      (fun p _ => (Matrix.isUnit_iff_isUnit_det _).mp
        (specProjDenom_posDef (hM_herm p.1.1 p.1.2) (hgap p.1.1 p.1.2) p.2).isUnit |>.ne_zero) a b)
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous (fun p : S × ℝ => specProjDerivIntegrand c (M p.1.1) (M' p.1.1) p.2 i j)
    unfold specProjDerivIntegrand
    have h1 := continuousOn_univ.mp (continuousOn_matrix_mul
      (fun a b => (hM'_sub a b).continuousOn) (fun a b => (hGinv_sub a b).continuousOn) i j)
    have hMA := fun a b => continuousOn_matrix_mul
      (fun r l => (hM'_sub r l).continuousOn) (fun r l => (hA_sub r l).continuousOn) a b
    have hAM := fun a b => continuousOn_matrix_mul
      (fun r l => (hA_sub r l).continuousOn) (fun r l => (hM'_sub r l).continuousOn) a b
    have hmid : ∀ a b, ContinuousOn (fun p : S × ℝ =>
        ((Real.sin p.2 ^ 2) • (M' p.1.1 * (M p.1.1 - c • 1) + (M p.1.1 - c • 1) * M' p.1.1)) a b)
        univ := fun a b => by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      exact ((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn.mul
        ((hMA a b).add (hAM a b))
    have hAG := fun a b => continuousOn_matrix_mul
      (fun r l => (hA_sub r l).continuousOn) (fun r l => (hGinv_sub r l).continuousOn) a b
    have h2 := continuousOn_univ.mp (continuousOn_matrix_mul
      (continuousOn_matrix_mul hAG hmid) (fun a b => (hGinv_sub a b).continuousOn) i j)
    exact h1.sub h2
  have hint_c : Continuous (fun t : S => ∫ θ in (0 : ℝ)..(Real.pi / 2), f t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont 0 (Real.pi / 2)
  rw [continuousOn_iff_continuous_restrict]
  unfold specProjDeriv
  change Continuous (fun t : S => Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), f t θ)
  exact continuous_const.mul hint_c

end HebbianKatoFrame
