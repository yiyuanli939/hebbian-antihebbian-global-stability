import HebbianLimitTrace
import HebbianEquilibriumCluster

namespace HebbianFlatLimitSelection

open Matrix Filter Set MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

variable {k n : ℕ} {τ μ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Saturation of the inverse-trace bound under an upper spectral cap forces
every feedback eigenvalue to equal the cap. -/
theorem inverse_trace_rigidity {N : Matrix (Fin k) (Fin k) ℝ}
    (hN : N.PosDef) (hc : (μ • 1 - N).PosSemidef) (ht : μ * N⁻¹.trace ≤ k) :
    N = μ • 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hcomm : Commute N⁻¹ (μ • 1 - N) := by
    show _ * _ = _ * _
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd]
  have hpos := (Commute.mul_nonneg hN.inv.posSemidef.nonneg hc.nonneg hcomm).posSemidef
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.nonsing_inv_mul _ hd] at hpos
  have htr : (μ • N⁻¹ - 1).trace ≤ 0 := by simpa using sub_nonpos.mpr ht
  have he := sub_eq_zero.mp (hpos.trace_eq_zero_iff.mp (le_antisymm htr hpos.trace_nonneg))
  have hm := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => N * X) he
  simpa only [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one] using hm.symm

/-- An equilibrium's feedback is bounded by every input spectral cap. -/
theorem equilibrium_feedback_cap (hτ : τ ≠ 0) {B : Fin k → Fin n → ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : N.PosDef) (hcap : (μ • 1-A).PosSemidef)
    (hw : rhsW A (Matrix.of B) N = 0) (hm : rhsM τ A (Matrix.of B) N = 0) :
    (μ • 1-N).PosSemidef := by
  let F := N⁻¹ * Matrix.of B
  have hF : F * Fᵀ = 1 := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ _ _ _ hN hw hm
  have hFA : F * A = N * F := HebbianEquilibriumCluster.equilibrium_intertwines hN hw
  have hNF : F * A * Fᵀ = N := by rw [hFA,Matrix.mul_assoc,hF,Matrix.mul_one]
  have hh := hcap.mul_mul_conjTranspose_same F
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hF,hNF] using hh

/-- Scalar feedback at the upper eigenvalue identifies the entire principal row span. -/
theorem principal_of_scalar_feedback (hτ : τ ≠ 0) (hA : A.PosDef) (hc : c < μ)
    (hk : Module.finrank ℝ (topSpace A c) = k) {B : Fin k → Fin n → ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : N.PosDef) (hn : N = μ • 1)
    (hw : rhsW A (Matrix.of B) N = 0) (hm : rhsM τ A (Matrix.of B) N = 0) :
    Submodule.span ℝ (Set.range fun i => (N⁻¹ * Matrix.of B) i) = topSpace A c := by
  let F := N⁻¹ * Matrix.of B
  have hF : F * Fᵀ = 1 := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ _ _ _ hN hw hm
  have hFA : F * A = N * F := HebbianEquilibriumCluster.equilibrium_intertwines hN hw
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    apply (le_iSup_of_le μ (le_iSup_of_le hc le_rfl) :
      Module.End.eigenspace (Matrix.toLin' A) μ ≤ topSpace A c)
    apply Module.End.mem_eigenspace_iff.mpr
    have htrans := congrArg Matrix.transpose hFA
    rw [hn,Matrix.smul_mul,Matrix.one_mul] at htrans
    simp only [Matrix.transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      Matrix.transpose_smul] at htrans
    exact congrArg (fun D : Matrix (Fin n) (Fin k) ℝ => D.col i) htrans
  · rw [hk,HebbianEquilibriumCluster.rowSpan_finrank hF]

/-- Under a flat leading eigenspace, any positive definite equilibrium point
limit from generic initial data already selects the official principal subspace. -/
theorem ae_flat_principal_limit (hτ : τ ≠ 0) (hA : A.PosDef) (hμ : 0 ≤ μ)
    (hc : c < μ) (hcap : (μ • 1 - A).PosSemidef) (hk : Module.finrank ℝ (topSpace A c) = k)
    {E : Matrix (Fin n) (Fin k) ℝ} (hIso : Eᵀ * E = 1) (hE : A * E = μ • E) :
    ∀ᵐ x : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → ∀ (B : Fin k → Fin n → ℝ) (N : Matrix (Fin k) (Fin k) ℝ),
        N.PosDef → Tendsto W atTop (𝓝 B) → Tendsto (fun t => Matrix.of (M t)) atTop (𝓝 N) →
        rhsW A (Matrix.of B) N = 0 → rhsM τ A (Matrix.of B) N = 0 →
        N = μ • 1 ∧ Submodule.span ℝ (Set.range fun i => (N⁻¹ * Matrix.of B) i) = topSpace A c := by
  filter_upwards [HebbianLimitTrace.ae_limit_trace_le (τ := τ) hIso hμ hE] with x hx
  intro W M sol hW B N hN hlimW hlimM hw hm
  have hn := inverse_trace_rigidity hN (equilibrium_feedback_cap hτ hN hcap hw hm)
    (hx W M sol hW B N hN hlimW hlimM)
  exact ⟨hn,principal_of_scalar_feedback hτ hA hc hk hN hn hw hm⟩

end HebbianFlatLimitSelection
