import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianRaiseSector

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} {W B : Matrix (Fin k) (Fin n) ℝ}
    {M : Matrix (Fin k) (Fin k) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}

noncomputable def outputProjection (μ : ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := (μ ^ 2)⁻¹ • (B * Bᵀ)

/-- The frozen feedback column is also a column of the filter, with reciprocal scaling. -/
theorem inverse_frozen (hM : M.PosDef) (hμ : 0 < μ) (hMB : M * B = μ • B) :
    M⁻¹ * B = μ⁻¹ • B := by
  have hi := M.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  calc M⁻¹ * B = μ⁻¹ • (M⁻¹ * (μ • B)) := by rw [Matrix.mul_smul, inv_smul_smul₀ hμ.ne']
       _ = μ⁻¹ • B := by rw [← hMB, ← Matrix.mul_assoc, hi, Matrix.one_mul]

theorem frozen_filter (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hMB : M * B = μ • B) : (M⁻¹ * W) * P = μ⁻¹ • B := by
  rw [Matrix.mul_assoc, hB, inverse_frozen hM hμ hMB]

/-- The frozen output projector intertwines the input projector with the filter. -/
theorem intertwines (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hP : Pᵀ = P) (hMB : M * B = μ • B)
    (hp : P * (Wᵀ * B) = Wᵀ * B) (hc : (B * Bᵀ) * B = (μ^2) • B) :
    outputProjection μ B * (M⁻¹ * W) = (M⁻¹ * W) * P := by
  have hBT : Bᵀ * M⁻¹ = μ⁻¹ • Bᵀ := by
    have ht := congrArg Matrix.transpose (inverse_frozen hM hμ hMB)
    simpa only [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,
      Matrix.transpose_smul] using ht
  have hBW : Bᵀ * B = Bᵀ * W := by
    have ht := congrArg Matrix.transpose hp
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc, hB] using ht
  rw [frozen_filter hM hμ hB hMB, outputProjection, Matrix.smul_mul,
    Matrix.mul_assoc B Bᵀ, ← Matrix.mul_assoc Bᵀ M⁻¹, hBT, Matrix.smul_mul, ← hBW,
    Matrix.mul_smul, ← Matrix.mul_assoc, hc, smul_smul μ⁻¹ (μ^2), smul_smul]
  congr 1
  field_simp [hμ.ne']

/-- The frozen filtered covariance is precisely the output projector. -/
theorem filtered_projection (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hs : Pᵀ = P) (hi : P * P = P) (hMB : M * B = μ • B) :
    (M⁻¹ * W) * P * (M⁻¹ * W)ᵀ = outputProjection μ B := by
  let F := M⁻¹ * W
  have hp : (F * P) * (F * P)ᵀ = F * P * Fᵀ := by
    rw [Matrix.transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc F P P, hi]
  change F * P * Fᵀ = _
  rw [← hp, show F * P = μ⁻¹ • B from frozen_filter hM hμ hB hMB, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, outputProjection, ← pow_two, inv_pow]

theorem raised_posDef (hM : M.PosDef) (δ : ℝ) (hδ : 0 ≤ δ) :
    (M + δ • outputProjection μ B).PosDef := by
  apply hM.add_posSemidef
  apply Matrix.PosSemidef.smul _ hδ
  apply Matrix.PosSemidef.smul _ (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B

/-- The same filter solves the raised normal equation. -/
theorem raised_filter (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hs : Pᵀ = P) (hMB : M * B = μ • B) (hp : P * (Wᵀ * B) = Wᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) (δ : ℝ) (hδ : 0 ≤ δ) :
    (M + δ • outputProjection μ B)⁻¹ * (W + (δ/μ) • B) = M⁻¹ * W := by
  let N := M + δ • outputProjection μ B
  have hn : N.PosDef := raised_posDef hM δ hδ
  have hnormal : N * (M⁻¹ * W) = W + (δ/μ) • B := by
    change (M + δ • outputProjection μ B) * (M⁻¹ * W) = _
    rw [Matrix.add_mul, ← Matrix.mul_assoc M, M.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.one_mul, Matrix.smul_mul, intertwines hM hμ hB hs hMB hp hc, frozen_filter hM hμ hB hMB,
      smul_smul, div_eq_mul_inv]
  change N⁻¹ * (W + (δ/μ) • B) = M⁻¹ * W
  rw [← hnormal, ← Matrix.mul_assoc, N.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det N).mp hn.isUnit),
    Matrix.one_mul]

private theorem rhsM_filter (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hM : M.PosDef) :
    rhsM τ A W M = τ⁻¹ • ((M⁻¹ * W) * A * (M⁻¹ * W)ᵀ - M) := by
  simp only [rhsM, Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,
    Matrix.mul_assoc]

/-- Raising a completely frozen input sector preserves both components of the official field. -/
theorem raised_fields (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hM : M.PosDef)
    (hμ : 0 < μ) (hB : W * P = B) (hs : Pᵀ = P) (hi : P * P = P)
    (hMB : M * B = μ • B) (hp : P * (Wᵀ * B) = Wᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) (δ : ℝ) (hδ : 0 ≤ δ) :
    rhsW (A + δ • P) (W + (δ/μ) • B) (M + δ • outputProjection μ B) = rhsW A W M ∧
    rhsM τ (A + δ • P) (W + (δ/μ) • B) (M + δ • outputProjection μ B) = rhsM τ A W M := by
  have hf := raised_filter hM hμ hB hs hMB hp hc δ hδ
  constructor
  · unfold rhsW
    rw [hf, Matrix.mul_add, Matrix.mul_smul, frozen_filter hM hμ hB hMB, smul_smul,
      div_eq_mul_inv, add_sub_add_right_eq_sub]
  · rw [rhsM_filter _ _ (raised_posDef hM δ hδ), hf, rhsM_filter A τ hM, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, filtered_projection hM hμ hB hs hi hMB,
      add_sub_add_right_eq_sub]

end HebbianRaiseSector
