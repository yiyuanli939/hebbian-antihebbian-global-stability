import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianEigenvolume

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ}

private def rowDet : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := (continuous_id : Continuous (id : Matrix (Fin k) (Fin k) ℝ → _)).matrix_det

/-- Liouville's identity for matrix paths. It also holds at singular matrices. -/
theorem det_deriv_of_left_mul {B : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {L : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (hB : ∀ i j, HasDerivWithinAt (fun u => B u i j) ((L * B t) i j) s t) :
    HasDerivWithinAt (fun u => (B u).det) (L.trace * (B t).det) s t := by
  have hpath : HasDerivWithinAt (fun u => Matrix.of.symm (B u))
      (Matrix.of.symm (L * B t)) s t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hB i)
  have hd := (rowDet.hasFDerivAt (Matrix.of.symm (B t))).comp_hasDerivWithinAt t hpath
  apply hd.congr_deriv
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, ((B t).updateRow i ((L * B t) i)).det) = L.trace * (B t).det
  rw [Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : (L * B t) i = ∑ j, (L i j) • (B t) j := by
    ext a
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow, Matrix.det_updateRow_sum]
  rfl

variable {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

noncomputable def vol (W : ℝ → Fin k → Fin n → ℝ) (E : Matrix (Fin n) (Fin k) ℝ)
    (t : ℝ) : ℝ := (Matrix.of (W t) * E).det

/-- The signed output volume of k columns from one input eigenspace has a scalar ODE. -/
theorem vol_deriv (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hE : A * E = μ • E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (vol W E)
      ((2 * (μ * (Matrix.of (M t))⁻¹.trace - k)) * vol W E t) (Ici 0) t := by
  let L : Matrix (Fin k) (Fin k) ℝ := (2 : ℝ) • (μ • (Matrix.of (M t))⁻¹ - 1)
  have hprod : rhsW A (Matrix.of (W t)) (Matrix.of (M t)) * E =
      L * (Matrix.of (W t) * E) := by
    simp only [L, rhsW, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hE, Matrix.mul_smul]
  have htr : L.trace = 2 * (μ * (Matrix.of (M t))⁻¹.trace - k) := by
    simp [L]
  rw [← htr]
  apply det_deriv_of_left_mul (B := fun u => Matrix.of (W u) * E)
  intro i j
  rw [← hprod]
  simp only [Matrix.mul_apply]
  apply HasDerivWithinAt.fun_sum
  intro l _
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht).2.1 i) l).mul_const (E l j)


/-- Positivity of the feedback inverse prevents finite-time loss of an initially nonzero minor. -/
theorem weighted_vol_sq_monotone (sol : IsSolution τ A W M) (hμ : 0 ≤ μ)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A * E = μ • E) :
    MonotoneOn (fun t => Real.exp (4 * (k : ℝ) * t) * vol W E t ^ 2) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun u => Real.exp (4 * (k : ℝ) * u) * vol W E u ^ 2)
        (4 * μ * (Matrix.of (M t))⁻¹.trace * Real.exp (4 * (k : ℝ) * t) *
          vol W E t ^ 2) (Ici 0) t := by
    have he := (((hasDerivWithinAt_id t (Ici 0)).const_mul (4 * (k : ℝ))).exp)
    apply (he.mul ((vol_deriv sol hE ht).pow 2)).congr_deriv
    simp only [id_eq, Pi.pow_apply]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  have hp := (sol t (interior_subset ht)).1.inv.posSemidef.trace_nonneg
  positivity

theorem vol_ne_zero (sol : IsSolution τ A W M) (hμ : 0 ≤ μ)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A * E = μ • E)
    (h0 : vol W E 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) : vol W E t ≠ 0 := by
  have h := weighted_vol_sq_monotone sol hμ hE (a := 0) (b := t) (by simp) ht ht
  intro hz
  simp [hz] at h
  exact h0 h

/-- Arbitrarily late times have controlled inverse trace whenever the observed volume is bounded. -/
theorem recurrent_inverse_trace (sol : IsSolution τ A W M) (hμ : 0 ≤ μ)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    {C : ℝ} (hcap : ∀ t, 0 ≤ t → vol W E t ^ 2 ≤ C)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ t ≥ T, μ * (Matrix.of (M t))⁻¹.trace ≤ (k : ℝ) + ε := by
  by_contra! hbad
  let j (t : ℝ) := Real.log (vol W E t ^ 2)
  let g (t : ℝ) := 4 * (μ * (Matrix.of (M t))⁻¹.trace - k)
  have hj (t : ℝ) (ht : T ≤ t) : HasDerivWithinAt j (g t) (Ici T) t := by
    have ht0 := hT.trans ht
    have hn := vol_ne_zero sol hμ hE h0 ht0
    have hv := (((vol_deriv sol hE ht0).pow 2).log (pow_ne_zero 2 hn)).mono
      (Ici_subset_Ici.mpr hT)
    apply hv.congr_deriv
    dsimp [g]
    field_simp
    ring
  have hm : MonotoneOn (fun t => j t - 4 * ε * t) (Ici T) := by
    have hd (t : ℝ) (ht : T ≤ t) : HasDerivWithinAt (fun s => j s - 4 * ε * s)
        (g t - 4 * ε) (Ici T) t := by
      simpa only [Pi.sub_def, id_eq, mul_one] using (hj t ht).sub ((hasDerivWithinAt_id t (Ici T)).const_mul (4 * ε))
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h := hbad t (interior_subset ht)
    dsimp [g]
    linarith
  let t := T + (|C - j T| + 1) / (4 * ε)
  have ht : T ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  have hlow := hm (a := T) (b := t) (by simp) ht ht
  have hpos := sq_pos_of_ne_zero (vol_ne_zero sol hμ hE h0 (hT.trans ht))
  have hup : j t ≤ C := (Real.log_le_sub_one_of_pos hpos).trans
    (by linarith [hcap t (hT.trans ht)])
  have hstep : 4 * ε * t = 4 * ε * T + |C - j T| + 1 := by
    dsimp [t]
    field_simp
    ring
  linarith [le_abs_self (C - j T)]

end HebbianEigenvolume
