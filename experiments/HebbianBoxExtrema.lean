import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianBoxExtrema
open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin k → ℝ} {τ m : ℝ}

private theorem gram_test :
    v ⬝ᵥ ((W * Wᵀ) *ᵥ v) = (Wᵀ *ᵥ v) ⬝ᵥ (Wᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  exact (Matrix.dotProduct_transpose_mulVec W (Wᵀ *ᵥ v) v).symm

/-- At stationary Rayleigh compression, the recurrent equation pins the input energy
in this direction, without requiring the full matrix derivative to vanish. -/
theorem stationary_compression_energy (hτ : 0 < τ) (hM : M.PosDef) (hm : 0 < m)
    (he : M *ᵥ v = m • v) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0) :
    (Wᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ v)) = m ^ 3 * (v ⬝ᵥ v) := by
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hi : M⁻¹ *ᵥ v = m⁻¹ • v := by
    calc M⁻¹ *ᵥ v = m⁻¹ • (M⁻¹ *ᵥ (m • v)) := by
            rw [Matrix.mulVec_smul, inv_smul_smul₀ hm.ne']
         _ = m⁻¹ • v := by rw [← he, Matrix.mulVec_mulVec, M.nonsing_inv_mul hd, Matrix.one_mulVec]
  have hsym : (M⁻¹)ᵀ = M⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq
  have hmove (z : Fin k → ℝ) : v ⬝ᵥ (M⁻¹ *ᵥ z) = (M⁻¹ *ᵥ v) ⬝ᵥ z := by
    rw [← Matrix.dotProduct_transpose_mulVec M⁻¹ z v, hsym, dotProduct_comm]
  simp only [rhsM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    dotProduct_sub, ← Matrix.mulVec_mulVec, hi, Matrix.mulVec_smul, he] at hz
  simp only [smul_eq_mul, hmove, hi, smul_dotProduct] at hz
  have hw := Matrix.dotProduct_transpose_mulVec W (A *ᵥ (Wᵀ *ᵥ v)) v
  rw [← hw, dotProduct_comm (A *ᵥ (Wᵀ *ᵥ v))] at hz
  field_simp [hτ.ne', hm.ne'] at hz
  nlinarith

theorem min_at_stationary_compression {ℓ : ℝ} (hτ : 0 < τ) (hM : M.PosDef)
    (he : M *ᵥ v = m • v) (hv : v ≠ 0) (hℓ : 0 ≤ ℓ)
    (hA : (A - ℓ • 1).PosSemidef) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0)
    (hG : m ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((W * Wᵀ) *ᵥ v)) : ℓ ≤ m := by
  have hnorm : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
  have hm : 0 < m := by
    have hpos := hM.dotProduct_mulVec_pos hv
    simp only [star_trivial, he, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hnorm.le
  have hE := stationary_compression_energy W hτ hM hm he hz
  have hp := hA.dotProduct_mulVec_nonneg (Wᵀ *ᵥ v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hE] at hp
  rw [gram_test] at hG
  have hprod := mul_le_mul_of_nonneg_left hG hℓ
  apply le_of_mul_le_mul_right (a := m ^ 2 * (v ⬝ᵥ v)) (by nlinarith) (by positivity)

theorem max_at_stationary_compression {h : ℝ} (hτ : 0 < τ) (hM : M.PosDef)
    (he : M *ᵥ v = m • v) (hv : v ≠ 0) (hh : 0 ≤ h)
    (hA : (h • 1 - A).PosSemidef) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0)
    (hG : v ⬝ᵥ ((W * Wᵀ) *ᵥ v) ≤ m ^ 2 * (v ⬝ᵥ v)) : m ≤ h := by
  have hnorm : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
  have hm : 0 < m := by
    have hpos := hM.dotProduct_mulVec_pos hv
    simp only [star_trivial, he, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hnorm.le
  have hE := stationary_compression_energy W hτ hM hm he hz
  have hp := hA.dotProduct_mulVec_nonneg (Wᵀ *ᵥ v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hE] at hp
  rw [gram_test] at hG
  have hprod := mul_le_mul_of_nonneg_left hG hh
  apply le_of_mul_le_mul_right (a := m ^ 2 * (v ⬝ᵥ v)) (by nlinarith) (by positivity)

end HebbianBoxExtrema
