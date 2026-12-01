import HebbianConditionalTrace

namespace HebbianConditionalGain
open Matrix HebbianConditionalEnergy HebbianConditionalTrace
open HebbianEndpointSecant (Mat)
open scoped MatrixOrder
variable {k n m : ℕ}

theorem input_rank_one_floor {A : Mat n n} {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (ha : (A-ℓ • 1).PosSemidef) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    (A-ℓ • vecMulVec v v).PosSemidef := by
  have h := inverse_dominates_rank_one (G:= (1 : Mat n n)) Matrix.PosDef.one
    (x:=v) (by simpa only [Matrix.one_mulVec,hv] using (le_refl (1:ℝ)))
  have h1 : ((1 : Mat n n)-vecMulVec v v).PosSemidef := by simpa using h
  have he : A-ℓ • vecMulVec v v = (A-ℓ • 1)+ℓ • (1-vecMulVec v v) := by
    rw [smul_sub]
    abel
  rw [he]
  exact ha.add (h1.smul hl)

/-- A single current input direction in the kernel detects any chosen output
variation in the dissipation, independently of the feedback variation. -/
theorem single_drive_gain {A : Mat n n} {M : Mat k k} {D : Mat k n} {ℓ : ℝ}
    (hl : 0 ≤ ℓ) (ha : (A-ℓ • 1).PosSemidef) (hm : M.PosDef)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) {u : Fin k → ℝ} (hd : D *ᵥ v = M⁻¹ *ᵥ u) :
    ℓ*(u ⬝ᵥ (M⁻¹ *ᵥ u)) ≤ (M*(D*A*Dᵀ)).trace := by
  have h := drive_nonneg (input_rank_one_floor hl ha hv) hm.posSemidef D
  have htr : (M*(D*(vecMulVec v v)*Dᵀ)).trace = u ⬝ᵥ (M⁻¹ *ᵥ u) := by
    rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose,mul_vecMulVec,trace_vecMulVec,hd,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit),
      one_mulVec]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,htr] at h
  linarith

/-- Apply the signed-energy trace test on one missed input column. G and H
are the conditional Gram matrix and its shifted derivative. The two linear
maps encode physical rectangular and symmetric variations in fixed initial coordinates. -/
theorem trace_gain_of_kernel {A : Mat n n} {M : Mat k k} {F : Mat k n}
    {G H : Mat m m} (hG : G.PosDef) (hH : H.PosSemidef)
    (X : (Fin m → ℝ) → Mat k n) (Y : (Fin m → ℝ) → Mat k k)
    (hsur : Function.Surjective X)
    {ℓ : ℝ} (hl : 0 ≤ ℓ) (ha : (A-ℓ • 1).PosSemidef) (hm : M.PosDef)
    (hcap : ∀ a, a ⬝ᵥ (G *ᵥ a) ≤ pair (X a) (X a))
    (hrate : ∀ a, let D := M⁻¹*(X a-Y a*F)
      4*(M*(D*A*Dᵀ)).trace ≤ a ⬝ᵥ (H *ᵥ a))
    {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (hker : F *ᵥ v = 0)
    (u : Fin k → ℝ) (hu : u ⬝ᵥ u = 1) :
    4*ℓ*(u ⬝ᵥ (M⁻¹ *ᵥ u)) ≤ (G⁻¹*H).trace := by
  obtain ⟨a,hx⟩ := hsur (vecMulVec u v)
  have hnorm : pair (X a) (X a) = 1 := by
    rw [hx,pair,transpose_vecMulVec,vecMulVec_mul_vecMulVec,hv,one_smul,trace_vecMulVec,hu]
  let D := M⁻¹*(X a-Y a*F)
  have hdir : D *ᵥ v = M⁻¹ *ᵥ u := by
    simp only [D,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,hker,Matrix.mulVec_zero,sub_zero,hx,
      vecMulVec_mulVec,hv,MulOpposite.op_one,one_smul]
  have h1 := single_drive_gain hl ha hm hv hdir
  have h2 := hrate a
  change 4*(M*(D*A*Dᵀ)).trace ≤ _ at h2
  have h3 := trace_lower_of_test hG hH ((hcap a).trans hnorm.le)
  linarith

end HebbianConditionalGain
