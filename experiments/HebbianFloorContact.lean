import HebbianSpectralPeeling

namespace HebbianFloorContact

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- The fixed Rayleigh quadratic has zero derivative when the feedback
matrix attains its forward-time floor at a strictly positive time. -/
theorem rayleigh_contact (sol : IsSolution τ A W M)
    (hfloor : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t) {v : Fin k → ℝ} (hv : Matrix.of (M t) *ᵥ v = μ • v) :
    v ⬝ᵥ (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) = 0 := by
  let f (s : ℝ) := v ⬝ᵥ (Matrix.of (M s) *ᵥ v)
  have hn : Ici (0 : ℝ) ∈ nhds t := Ici_mem_nhds ht
  have hmin : IsLocalMin f t := by
    filter_upwards [hn] with s hs
    have hq := (hfloor s hs).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    dsimp only [f]
    rw [hv, dotProduct_smul, smul_eq_mul]
    linarith
  apply hmin.hasDerivAt_eq_zero
  apply HasDerivWithinAt.hasDerivAt (s := Ici 0) _ hn
  unfold f Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht.le).2.2 i) j).mul_const (v j)

private theorem quadratic_congruence (B : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ ((B * A * Bᵀ) *ᵥ v) = (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) := by
  simp only [← Matrix.mulVec_mulVec]
  rw [← Matrix.dotProduct_transpose_mulVec B]
  exact dotProduct_comm _ _

/-- On the official ODE a contact direction for the feedback floor pins
the input response and the output Gram direction whenever both floors hold. -/
theorem pinning_of_solution_contact (sol : IsSolution τ A W M)
    (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef)
    (hfloor : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t) (v : Fin k → ℝ) (hv : Matrix.of (M t) *ᵥ v = μ • v)
    (hG : (Matrix.of (W t) * (Matrix.of (W t))ᵀ - (μ^2) • 1).PosSemidef) :
    A *ᵥ ((Matrix.of (W t))ᵀ *ᵥ v) = μ • ((Matrix.of (W t))ᵀ *ᵥ v) ∧
    (Matrix.of (W t) * (Matrix.of (W t))ᵀ) *ᵥ v = (μ^2) • v := by
  apply HebbianSpectralPeeling.pinning_at_floor _ v hμ hA hG
  let B := Matrix.of (W t)
  let Y := Matrix.of (M t)
  have hpd : Y.PosDef := (sol t ht.le).1
  have hi := (Matrix.isUnit_iff_isUnit_det Y).mp hpd.isUnit
  have hyt : (Y⁻¹)ᵀ = Y⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hpd.inv.isHermitian).eq
  have hinv : Y⁻¹ *ᵥ v = μ⁻¹ • v := by
    calc Y⁻¹ *ᵥ v = μ⁻¹ • (Y⁻¹ *ᵥ (μ • v)) := by
           rw [Matrix.mulVec_smul, inv_smul_smul₀ hμ.ne']
         _ = μ⁻¹ • v := by
           rw [← hv, Matrix.mulVec_mulVec]
           change μ⁻¹ • ((Y⁻¹ * Y) *ᵥ v) = _
           rw [Matrix.nonsing_inv_mul Y hi, Matrix.one_mulVec]
  have hF : Y⁻¹ * B * A * Bᵀ * Y⁻¹ = (Y⁻¹ * B) * A * (Y⁻¹ * B)ᵀ := by
    simp only [Matrix.transpose_mul, hyt, Matrix.mul_assoc]
  have hz := rayleigh_contact sol hfloor ht hv
  change v ⬝ᵥ (rhsM τ A B Y *ᵥ v) = 0 at hz
  simp only [rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul] at hz
  have hsub := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hτ)
  rw [hF, quadratic_congruence, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hyt, hinv,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hsub
  change Y *ᵥ v = μ • v at hv
  rw [hv, dotProduct_smul] at hsub
  simp only [smul_eq_mul] at hsub
  change (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) = μ ^ 3 * (v ⬝ᵥ v)
  field_simp [hμ.ne'] at hsub
  linarith

#print axioms rayleigh_contact
#print axioms pinning_of_solution_contact

end HebbianFloorContact
