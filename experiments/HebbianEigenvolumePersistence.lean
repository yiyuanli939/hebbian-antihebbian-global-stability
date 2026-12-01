import HebbianEigenvolume
import CodexHebbianUniformBounds

namespace HebbianEigenvolumePersistence

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianEigenvolume
open scoped MatrixOrder

variable {k n : ℕ}

private theorem trace_cap {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosSemidef)
    {c : ℝ} (hc : X.trace ≤ c) : (c • 1 - X).PosSemidef := by
  let h := hX.isHermitian
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have heq : X = U D := h.spectral_theorem
  have hdiag : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - D).PosSemidef := by
    have hd : c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ => c) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    rw [hd, show D = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    have hi : h.eigenvalues i ≤ ∑ j, h.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    have ht := h.trace_eq_sum_eigenvalues
    simpa using sub_nonneg.mpr (hi.trans (by simpa using ht ▸ hc))
  have he : U (c • 1 - D) = c • 1 - X := by
    rw [map_sub, map_smul, map_one, ← heq]
  rw [← he]
  exact hdiag.mul_mul_conjTranspose_same _

private theorem floor_from_inverse {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosDef)
    {b : ℝ} (hb : 0 < b) (htr : X⁻¹.trace ≤ b⁻¹) (v : Fin k → ℝ) :
    b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  have hd := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hcap := trace_cap hX.inv.posSemidef htr
  have hcomm : Commute X (b⁻¹ • 1 - X⁻¹) := by
    show X * _ = _ * X
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul X hd, Matrix.mul_nonsing_inv X hd]
  have hp := (Commute.mul_nonneg hX.posSemidef.nonneg hcap.nonneg hcomm).posSemidef
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_nonsing_inv X hd] at hp
  have hq := hp.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hb.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] using hh

/-- Every positive definite real matrix dominates a positive scalar matrix. -/
theorem exists_positive_floor {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosDef) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  have ht := hX.inv.posSemidef.trace_nonneg
  have hb : 0 < (X⁻¹.trace+1)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨_, hb, floor_from_inverse hX hb ?_⟩
  rw [inv_inv]
  linarith

private theorem vol_bound {W : ℝ → Fin k → Fin n → ℝ} (E : Matrix (Fin n) (Fin k) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ t, 0 ≤ t → (Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace ≤ C) :
    ∃ D : ℝ, ∀ t, 0 ≤ t → vol W E t ^ 2 ≤ D := by
  let a : Fin k → Fin n → ℝ := fun _ _ => -(1+C)
  let b : Fin k → Fin n → ℝ := fun _ _ => 1+C
  let f (x : Fin k → Fin n → ℝ) := (Matrix.of x * E).det ^ 2
  have hf : Continuous f := by
    change Continuous (fun x : Matrix (Fin k) (Fin n) ℝ => (x * E).det ^ 2)
    fun_prop
  obtain ⟨D,hD⟩ := (isCompact_Icc (α := Fin k → Fin n → ℝ) (a := a) (b := b)).bddAbove_image hf.continuousOn
  refine ⟨D, fun t ht => hD ⟨W t, ?_, rfl⟩⟩
  have hh := hW t ht
  change (∑ i, ∑ j, W t i j * W t i j) ≤ C at hh
  have hentry (i : Fin k) (j : Fin n) : W t i j * W t i j ≤ C := by
    have hr : ∑ j, W t i j * W t i j ≤ ∑ i, ∑ j, W t i j * W t i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (W t i j)))
        (Finset.mem_univ i)
    exact (Finset.single_le_sum (fun l _ => mul_self_nonneg (W t i l))
      (Finset.mem_univ j)).trans (hr.trans hh)
  constructor <;> intro i j
  · dsimp [a]; nlinarith [hentry i j, sq_nonneg (W t i j + 1)]
  · dsimp [b]; nlinarith [hentry i j, sq_nonneg (W t i j - 1)]

variable {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- Arbitrarily late feedback matrices have a common positive lower bound. -/
theorem recurrent_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 < μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ t ≥ T, ∀ v : Fin k → ℝ, (μ / ((k:ℝ)+1)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  obtain ⟨C,hC,hW⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  obtain ⟨D,hD⟩ := vol_bound E hC (fun t ht => (hW t ht).1)
  obtain ⟨t,ht,htr⟩ := recurrent_inverse_trace sol hμ.le hE h0 hD (ε := 1) (by norm_num) hT
  refine ⟨t,ht,floor_from_inverse (sol t (hT.trans ht)).1 (by positivity) ?_⟩
  rw [inv_div]
  exact (le_div_iff₀ hμ).mpr (by linarith)


/-- Restart the official solution at any nonnegative time. -/
theorem shifted_solution (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)) := by
  intro u hu
  obtain ⟨hp,hW,hM⟩ := sol (t+u) (add_nonneg ht hu)
  have maps : MapsTo (fun s : ℝ => t+s) (Ici 0) (Ici 0) :=
    fun _ h => add_nonneg ht h
  have hd : HasDerivWithinAt (fun s : ℝ => t+s) 1 (Ici 0) u :=
    (hasDerivWithinAt_id u (Ici 0)).const_add t
  refine ⟨hp, ?_, ?_⟩
  · simpa only [Function.comp_def, one_smul] using hW.scomp u hd maps
  · simpa only [Function.comp_def, one_smul] using hM.scomp u hd maps

/-- The initial Gram defect has a finite one-sided spectral bound. -/
theorem defect_initial_lower (sol : IsSolution τ A W M) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Fin k → ℝ, -K * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) := by
  let X := Matrix.of (W 0)
  let Y := Matrix.of (M 0)
  have hY : Yᴴ = Y := (sol 0 le_rfl).1.isHermitian.eq
  have hs := Matrix.posSemidef_conjTranspose_mul_self Y
  rw [hY] at hs
  have hg := Matrix.posSemidef_self_mul_conjTranspose X
  have hcap := trace_cap hs (le_refl _)
  refine ⟨2*τ*(Y*Y).trace, mul_nonneg (by positivity) hs.trace_nonneg, ?_⟩
  intro v
  have hc := hcap.dotProduct_mulVec_nonneg v
  have hn := hg.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hc hn
  change -(2*τ*(Y*Y).trace) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X*Xᵀ - (2*τ) • (Y*Y)) *ᵥ v)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change 0 ≤ v ⬝ᵥ ((X*Xᵀ) *ᵥ v) at hn
  nlinarith [mul_nonneg hτ.le hc]

/-- A full observed minor at time zero forces eventual entry into the defect cone,
for every strictly subcritical timescale, independently of the initial defect. -/
theorem eventually_in_cone (hτ : 0 < τ) (hhalf : τ < 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 < μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ s ≥ T,
      (defect τ (Matrix.of (W s)) (Matrix.of (M s))).PosSemidef := by
  let b := μ / ((k:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  let q := τ * b^2
  have hq : 0 < q := mul_pos hτ (sq_pos_of_pos hb)
  obtain ⟨K,hK,hinit⟩ := defect_initial_lower sol hτ
  let start := max 0 (Real.log (K/q+1)/4)
  have hstart : 0 ≤ start := le_max_left _ _
  obtain ⟨t,ht,hfloor⟩ := recurrent_floor hτ hhalf.le hA sol hμ hE h0 hstart
  have ht0 := hstart.trans ht
  have hsmall : Real.exp (-4*t)*K ≤ q := by
    have hlog : Real.log (K/q+1) ≤ 4*t := by
      linarith [show Real.log (K/q+1)/4 ≤ start from le_max_right _ _]
    have hpos : 0 < K/q+1 := by positivity
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos] at hexp
    rw [show -4*t = -(4*t) by ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hexp hq.le, div_mul_cancel₀ K hq.ne']
  have hz (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdef (v : Fin k → ℝ) : -q*(v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
    have hx := cone_finite_time_lower_bound hτ hhalf hA sol (m₀ := 0) (δ := -K)
      le_rfl (fun v => by simpa only [zero_mul, star_trivial] using
        (sol 0 le_rfl).1.posSemidef.dotProduct_mulVec_nonneg v)
      (fun v => by simpa using hinit v) v ht0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, mul_neg] at hx
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hsmall) (hz v)).trans hx
  let delay := max 0 (Real.log (2*τ*b^2/q)/(2/τ-4))
  have hd0 : 0 ≤ delay := le_max_left _ _
  refine ⟨t+delay, add_nonneg ht0 hd0, ?_⟩
  intro s hs
  have hδ (v : Fin k → ℝ) : q*(v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) +
        2*τ*b^2*(v ⬝ᵥ v) := by
    dsimp only [q] at *
    linarith [hdef v]
  have hh := cone_finite_time_entry hτ hhalf hA (shifted_solution sol ht0)
    (m₀ := b) (δ := q) hb hq (by simpa using hfloor) (by simpa using hδ)
    (t := s-t) (by linarith) (by linarith [show Real.log (2*τ*b^2/q)/(2/τ-4) ≤ delay from le_max_right _ _])
  have htst : t + (s-t) = s := by ring
  simpa only [htst] using hh

/-- From a nonzero observed minor, the lower bound tends to twice the timescale
times any positive spectral floor of the input. -/
theorem tail_lower_bound (hτ : 0 < τ) (hhalf : τ < 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 < μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfloor : ∀ x : Fin n → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
      2*τ*ℓ*(1 - Real.exp (-(t-T)/τ))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  obtain ⟨T,hT,hcone⟩ := eventually_in_cone hτ hhalf hA sol hμ hE h0
  refine ⟨T,hT,?_⟩
  intro t ht v
  have hh := M_cone_lower_floor hτ hℓ.le hfloor sol hT hcone v ht
  have hpos := (sol T hT).1.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hpos
  linarith [mul_nonneg (Real.exp_pos (-(t-T)/τ)).le hpos]


open MeasureTheory

/-- The exceptional minor has zero measure in the official space of initial pairs.
On each line shifted in the direction Eᵀ its determinant is a monic polynomial. -/
theorem ae_initial_minor {E : Matrix (Fin n) (Fin k) ℝ} (hIso : Eᵀ * E = 1) :
    ∀ᵐ p : (Fin k → Fin n → ℝ) × (UT k → ℝ), (Matrix.of p.1 * E).det ≠ 0 := by
  classical
  let V := (Fin k → Fin n → ℝ) × (UT k → ℝ)
  have hx : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin n)
  have hu : Measure.IsAddHaarMeasure (volume : Measure (UT k → ℝ)) :=
    isAddHaarMeasure_volume_pi (UT k)
  have hw : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure (Fin n → ℝ)))
  have hv : Measure.IsAddHaarMeasure (volume : Measure V) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ))
      (volume : Measure (UT k → ℝ))
  let good : Set V := {p | (Matrix.of p.1 * E).det ≠ 0}
  let L : ℝ →ₗ[ℝ] V := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Matrix.of.symm Eᵀ, 0)
  have hm : MeasurableSet good := by
    have hc : Continuous (fun p : V => (Matrix.of p.1 * E).det) := by
      change Continuous (fun p : (Matrix (Fin k) (Fin n) ℝ) × (UT k → ℝ) => (p.1 * E).det)
      fun_prop
    exact (isClosed_eq hc continuous_const).isOpen_compl.measurableSet
  apply ae_mem_of_ae_add_linearMap_mem L volume volume hm
  intro p
  let B := Matrix.of p.1 * E
  have hfinite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-B)).ne_zero
  have hroot : ∀ᵐ t : ℝ, ¬(-B).charpoly.IsRoot t := by
    rw [ae_iff]
    simpa using hfinite.measure_zero (μ := volume)
  filter_upwards [hroot] with t ht
  change ((Matrix.of p.1 + t • Eᵀ) * E).det ≠ 0
  rw [Matrix.add_mul, Matrix.smul_mul, hIso]
  change (-B).charpoly.eval t ≠ 0 at ht
  simpa only [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal, add_comm, B] using ht

/-- A common full-measure set of initial pairs works for every solution with those weights. -/
theorem ae_tail_lower_bound (hτ : 0 < τ) (hhalf : τ < 1/2) (hA : A.PosDef)
    {E : Matrix (Fin n) (Fin k) ℝ} (hμ : 0 < μ) (hE : A * E = μ • E)
    (hIso : Eᵀ * E = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfloor : ∀ x : Fin n → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∀ᵐ p : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
      IsSolution τ A W M → W 0 = p.1 →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
        2*τ*ℓ*(1 - Real.exp (-(t-T)/τ))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  filter_upwards [ae_initial_minor hIso] with p hp
  intro W M sol hW
  exact tail_lower_bound hτ hhalf hA sol hμ hE (by simpa [vol, hW] using hp) hℓ hfloor

end HebbianEigenvolumePersistence
