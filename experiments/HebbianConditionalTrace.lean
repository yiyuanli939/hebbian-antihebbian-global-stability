import HebbianConditionalEnergy

namespace HebbianConditionalTrace
open Matrix HebbianConditionalEnergy
open HebbianEndpointSecant (Mat)
open scoped MatrixOrder

/-- A vector of Gram length at most one gives a rank-one lower bound on the
inverse Gram matrix. Proved by completing a square, with no spectral choice. -/
theorem inverse_dominates_rank_one {k : ℕ} {G : Mat k k} (hg : G.PosDef)
    {x : Fin k → ℝ} (hx : x ⬝ᵥ (G *ᵥ x) ≤ 1) :
    (G⁻¹-vecMulVec x x).PosSemidef := by
  have hgi := (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit
  have hs := Matrix.isHermitian_iff_isSymm.mp hg.isHermitian
  have his := Matrix.isHermitian_iff_isSymm.mp hg.inv.isHermitian
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    simp only [Matrix.IsSymm,Matrix.transpose_sub,his.eq,transpose_vecMulVec]
  · intro y
    let a := x ⬝ᵥ y
    let v := y - a • (G *ᵥ x)
    have hp := hg.inv.posSemidef.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hp ⊢
    have h1 : G⁻¹ *ᵥ v = G⁻¹ *ᵥ y - a • x := by
      simp only [v,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hgi,Matrix.one_mulVec]
    have h2 : (G *ᵥ x) ⬝ᵥ (G⁻¹ *ᵥ y) = a := by
      rw [dotProduct_comm,Matrix.dotProduct_mulVec,← hs.eq,Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec,hs.eq,Matrix.mul_nonsing_inv _ hgi,Matrix.one_mulVec,dotProduct_comm]
    rw [h1] at hp
    simp only [v,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hp
    simp only [Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,dotProduct_sub,dotProduct_smul]
    rw [h2,dotProduct_comm y x,dotProduct_comm (G *ᵥ x) x] at hp
    rw [dotProduct_comm y x]
    change 0 ≤ _-a*a
    change 0 ≤ _-a*a-a*(a-a*(x ⬝ᵥ (G *ᵥ x))) at hp
    nlinarith only [hp,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hx)]

/-- The trace of G⁻¹H bounds the rate seen on any one test vector of
Gram length at most one when the rate matrix is positive semidefinite. -/
theorem trace_lower_of_test {k : ℕ} {G H : Mat k k} (hg : G.PosDef) (hh : H.PosSemidef)
    {x : Fin k → ℝ} (hx : x ⬝ᵥ (G *ᵥ x) ≤ 1) :
    x ⬝ᵥ (H *ᵥ x) ≤ (G⁻¹*H).trace := by
  have hp := inverse_dominates_rank_one hg hx
  have h := drive_nonneg hh hp (1 : Mat k k)
  simp only [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,Matrix.sub_mul,
    Matrix.trace_sub,Matrix.trace_mul_comm (vecMulVec x x) H,Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec] at h
  simpa only [dotProduct_comm (H *ᵥ x) x,sub_nonneg] using h

end HebbianConditionalTrace
