import HebbianClosedPersistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace HebbianFixedCollapseDirection

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianClosedPersistence

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem tail_from_cone_visit (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    {s : ℝ} (hs : 0 ≤ s) (hC : (defect τ (Matrix.of (W s)) (Matrix.of (M s))).PosSemidef) :
    TailFloor τ ℓ M := by
  obtain ⟨b,hb,hfloor⟩ := HebbianEigenvolumePersistence.exists_positive_floor (sol s hs).1
  have hnon (v : Fin k → ℝ) := hC.dotProduct_mulVec_nonneg v
  obtain ⟨T,hT,htail⟩ := tail_from_initial_margin hτ hhalf hA
    (HebbianEigenvolumePersistence.shifted_solution sol hs) hℓ hAlo hb (q := 0) le_rfl
    (by positivity) (by simpa using hfloor) (by simpa only [add_zero, neg_zero, zero_mul, star_trivial] using hnon)
  refine ⟨s+T,add_nonneg hs hT,?_⟩
  intro u hu v
  simpa only [show s+(u-s)=u by ring, show u-s-T=u-(s+T) by ring] using htail (u-s) (by linarith) v

/-- When the sharp tail estimate fails, a single output direction has nonpositive
Gram defect at every nonnegative time. The direction does not move with t. -/
theorem fixed_direction_of_collapse (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hn : ¬ TailFloor τ ℓ M) :
    ∃ v : Fin k → ℝ, ‖v‖ = 1 ∧ ∀ t ≥ 0,
      v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) ≤ 0 := by
  classical
  let C (t : ℝ) := defect τ (Matrix.of (W t)) (Matrix.of (M t))
  let S (t : Ici (0:ℝ)) : Set (Fin k → ℝ) := Metric.sphere 0 1 ∩ {v | v ⬝ᵥ (C t *ᵥ v) ≤ 0}
  have hne (t : Ici (0:ℝ)) : (S t).Nonempty := by
    have hns : ¬ (C t).PosSemidef := fun h => hn (tail_from_cone_visit hτ hhalf hA sol hℓ hAlo t.2 h)
    have hY := (sol t t.2).1.isHermitian
    have hsym : (C t).IsHermitian := by
      have h1 := (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of (W t))).isHermitian
      have h2 := (Matrix.posSemidef_conjTranspose_mul_self (Matrix.of (M t))).isHermitian
      rw [hY.eq] at h2
      exact h1.sub (h2.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (2*τ)))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hns
    have hneg : ¬ ∀ x, 0 ≤ star x ⬝ᵥ (C t *ᵥ x) := fun h => hns ⟨hsym,h⟩
    push Not at hneg
    obtain ⟨x,hx⟩ := hneg
    simp only [star_trivial] at hx
    have hnz : x ≠ 0 := by intro he; simp [he] at hx
    have hp := norm_pos_iff.mpr hnz
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · simp [norm_smul, hp.ne']
    · change (‖x‖⁻¹ • x) ⬝ᵥ (C t *ᵥ (‖x‖⁻¹ • x)) ≤ 0
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le)
  have hc (s : Ici (0:ℝ)) : IsClosed {v | v ⬝ᵥ (C s *ᵥ v) ≤ 0} := by
    apply isClosed_le _ continuous_const
    fun_prop
  have hdir : Directed (· ⊇ ·) S := by
    have hsub {t u : Ici (0:ℝ)} (htu : t ≤ u) : S u ⊆ S t := by
      intro v hv
      refine ⟨hv.1, ?_⟩
      have hh := HebbianCone.weighted_defect_monotone hτ hhalf hA sol v t.2 u.2 htu
      simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hh
      exact nonpos_of_mul_nonpos_right (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.2)) (Real.exp_pos _)
    intro i j
    exact ⟨max i j,hsub (le_max_left _ _),hsub (le_max_right _ _)⟩
  have hcompact (s : Ici (0:ℝ)) : IsCompact (S s) := (isCompact_sphere _ _).inter_right (hc s)
  have hclosed (s : Ici (0:ℝ)) : IsClosed (S s) := Metric.isClosed_sphere.inter (hc s)
  let _ : Nonempty (Ici (0:ℝ)) := ⟨⟨0,by simp⟩⟩
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne hcompact hclosed
  have hall := mem_iInter.mp hv
  exact ⟨v, by simpa [Metric.mem_sphere] using (hall ⟨0,by simp⟩).1, fun t ht => (hall ⟨t,ht⟩).2⟩

/-- The exact accumulated weighted square of the feedback in one fixed direction. -/
theorem defect_integral_balance (hτ : 0 < τ) (hA : A.PosDef) (sol : IsSolution τ A W M)
    (v : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, 4*(1-2*τ)*Real.exp (4*s)*
      (v ⬝ᵥ ((Matrix.of (M s)*Matrix.of (M s)) *ᵥ v))) =
      Real.exp (4*t)*(v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v)) -
      v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) := by
  let f (s : ℝ) := Real.exp (4*s)*(v ⬝ᵥ (defect τ (Matrix.of (W s)) (Matrix.of (M s)) *ᵥ v))
  let g (s : ℝ) := 4*(1-2*τ)*Real.exp (4*s)*(v ⬝ᵥ ((Matrix.of (M s)*Matrix.of (M s)) *ᵥ v))
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f (g u) (Ici 0) u := by
    let D (s : ℝ) := Real.exp (4*s) • HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s))
    let B : Matrix (Fin k) (Fin k) ℝ := (4*(1-2*τ)*Real.exp (4*u)) • (Matrix.of (M u)*Matrix.of (M u))
    have hh : HasDerivWithinAt (fun s => v ⬝ᵥ (D s *ᵥ v)) (v ⬝ᵥ (B *ᵥ v)) (Ici 0) u := by
      unfold Matrix.mulVec dotProduct
      apply HasDerivWithinAt.fun_sum
      intro i _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum
      intro j _
      exact (HebbianCone.weighted_defect_deriv hτ hA sol hu i j).mul_const (v j)
    simpa only [f,g,D,B,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      HebbianCone.defect,defect] using hh
  have hM : ContinuousOn M (Ici 0) := fun s hs => (sol s hs).2.2.continuousWithinAt
  have hfun : Continuous (fun m : Fin k → Fin k → ℝ => v ⬝ᵥ ((Matrix.of m*Matrix.of m) *ᵥ v)) := by
    change Continuous (fun m : Matrix (Fin k) (Fin k) ℝ => v ⬝ᵥ ((m*m) *ᵥ v))
    fun_prop
  have hc : ContinuousOn g (Icc 0 t) := by
    exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
      (hfun.comp_continuousOn (hM.mono fun _ hx => hx.1)))
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun u hu => (hd u hu.1).continuousWithinAt.mono fun _ hx => hx.1)
    (fun u hu => (hd u hu.1.le).mono fun _ hx => hu.1.le.trans hx.le)
    (hc.intervalIntegrable_of_Icc ht)
  simpa only [f,g,mul_zero,Real.exp_zero,one_mul] using h

/-- On a collapsing trajectory one constant nonzero direction has a finite budget
for the exponentially weighted squared feedback, uniformly over all finite time horizons. -/
theorem fixed_direction_energy_bound (hτ : 0 < τ) (hlt : τ < 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hn : ¬ TailFloor τ ℓ M) :
    ∃ v : Fin k → ℝ, ‖v‖ = 1 ∧ ∀ t ≥ 0,
      (∫ s in (0:ℝ)..t, 4*(1-2*τ)*Real.exp (4*s)*
        (v ⬝ᵥ ((Matrix.of (M s)*Matrix.of (M s)) *ᵥ v))) ≤
        -(v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) := by
  obtain ⟨v,hv,hdir⟩ := fixed_direction_of_collapse hτ hlt.le hA sol hℓ hAlo hn
  refine ⟨v,hv,?_⟩
  intro t ht
  rw [defect_integral_balance hτ hA sol v ht]
  linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (4*t)).le (hdir t ht)]

end HebbianFixedCollapseDirection
