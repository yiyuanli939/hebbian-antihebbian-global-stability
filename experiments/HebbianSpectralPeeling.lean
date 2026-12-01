import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianSpectralPeeling

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped MatrixOrder

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {μ : ℝ}

/-- The response along an input eigenvector evolves by the feedback inverse. -/
theorem rhsW_eigenvector (hx : A *ᵥ x = μ • x) (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    rhsW A W M *ᵥ x = (-2 : ℝ) • ((1 - μ • M⁻¹) *ᵥ (W *ᵥ x)) := by
  simp only [rhsW, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_smul, Matrix.one_mulVec, neg_smul, ← smul_neg, neg_sub]

/-- Lower-bounding M by μ times the identity gives the required sign matrix. -/
theorem inverse_gap_posSemidef {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef) : (1 - μ • M⁻¹).PosSemidef := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcomm : Commute M⁻¹ (M - μ • 1) := by
    show M⁻¹ * (M - μ • 1) = (M - μ • 1) * M⁻¹
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet]
  have hprod := Commute.mul_nonneg hM.inv.posSemidef.nonneg hgap.nonneg hcomm
  simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul M hdet]
    using hprod.posSemidef

variable {τ : ℝ} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

theorem response_deriv (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    HasDerivWithinAt (fun u => (Matrix.of (W u) *ᵥ x) i)
      (((-2 : ℝ) • ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x))) i)
      (Set.Ici 0) t := by
  rw [← rhsW_eigenvector hx]
  unfold Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht).2.1 i) j).mul_const (x j)

/-- Exact derivative of the sum of squared response coordinates, including at time zero. -/
theorem response_energy_deriv (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∑ i, (Matrix.of (W u) *ᵥ x) i ^ 2)
      (-4 * ((Matrix.of (W t) *ᵥ x) ⬝ᵥ
        ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x))))
      (Set.Ici 0) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (response_deriv sol hx ht i).pow 2)
  apply h.congr_deriv
  simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On a trajectory with the feedback spectral floor, the lowest mode energy cannot grow. -/
theorem response_energy_antitone (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    (hfloor : ∀ t, 0 ≤ t → (Matrix.of (M t) - μ • 1).PosSemidef) :
    AntitoneOn (fun u => ∑ i, (Matrix.of (W u) *ᵥ x) i ^ 2) (Set.Ici 0) := by
  let g (t : ℝ) := -4 * ((Matrix.of (W t) *ᵥ x) ⬝ᵥ
    ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x)))
  have hd (t : ℝ) (ht : 0 ≤ t) := response_energy_deriv sol hx ht
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  have h0 : 0 ≤ t := interior_subset ht
  have hpsd := inverse_gap_posSemidef (sol t h0).1 (hfloor t h0)
  have hq := hpsd.dotProduct_mulVec_nonneg (Matrix.of (W t) *ᵥ x)
  simpa [g, star_trivial] using (mul_nonpos_of_nonpos_of_nonneg (show (-4 : ℝ) ≤ 0 by norm_num) hq)

/-- Vanishing dissipation is equivalent to the response lying in the μ-eigenspace of M. -/
theorem zero_dissipation_iff {M : Matrix (Fin k) (Fin k) ℝ} (y : Fin k → ℝ)
    (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef) :
    -4 * (y ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ y)) = 0 ↔ M *ᵥ y = μ • y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hpsd := inverse_gap_posSemidef hM hgap
  rw [mul_eq_zero, or_iff_right (by norm_num : (-4 : ℝ) ≠ 0)]
  have hz : y ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ y) = 0 ↔ (1 - μ • M⁻¹) *ᵥ y = 0 := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_zero_iff y
  rw [hz]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro hy
    calc M *ᵥ y = M *ᵥ (μ • (M⁻¹ *ᵥ y)) := congrArg (M *ᵥ ·) hy
      _ = μ • y := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · intro hy
    calc y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
        Matrix.one_mulVec]
      _ = μ • (M⁻¹ *ᵥ y) := by rw [hy, Matrix.mulVec_smul]

/-- Equality in the two spectral floors pins both the input vector and its output Gram direction. -/
theorem pinning_at_floor (B : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ)
    (hμ : 0 < μ) (hA : (A - μ • 1).PosSemidef)
    (hG : (B * Bᵀ - (μ^2) • 1).PosSemidef)
    (hb : (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) = μ^3 * (v ⬝ᵥ v)) :
    A *ᵥ (Bᵀ *ᵥ v) = μ • (Bᵀ *ᵥ v) ∧
    (B * Bᵀ) *ᵥ v = (μ^2) • v := by
  let u := Bᵀ *ᵥ v
  have hgram : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = u ⬝ᵥ u := by
    rw [← Matrix.mulVec_mulVec]
    exact (Matrix.dotProduct_transpose_mulVec B u v).symm
  have ha := hA.dotProduct_mulVec_nonneg u
  have hg := hG.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram] at ha hg
  change u ⬝ᵥ (A *ᵥ u) = μ^3 * (v ⬝ᵥ v) at hb
  have hsplit : (u ⬝ᵥ (A *ᵥ u) - μ * (u ⬝ᵥ u)) +
      μ * ((u ⬝ᵥ u) - μ^2 * (v ⬝ᵥ v)) = 0 := by rw [hb]; ring
  have hparts := (add_eq_zero_iff_of_nonneg ha (mul_nonneg hμ.le hg)).mp hsplit
  have hzA : star u ⬝ᵥ ((A - μ • 1) *ᵥ u) = 0 := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] using hparts.1
  have hzG : star v ⬝ᵥ ((B * Bᵀ - (μ^2) • 1) *ᵥ v) = 0 := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram] using (mul_eq_zero.mp hparts.2).resolve_left hμ.ne'
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, u]
    using And.intro ((hA.dotProduct_mulVec_zero_iff u).mp hzA) ((hG.dotProduct_mulVec_zero_iff v).mp hzG)

end HebbianSpectralPeeling
