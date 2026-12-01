import HebbianEigenvolumePersistence
import HebbianEndpointComparison

namespace HebbianClosedPersistence

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianEigenvolume HebbianEigenvolumePersistence

variable {k n : ℕ} {τ μ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- Eventual quantitative separation of the feedback matrix from the singular boundary. -/
def TailFloor (τ ℓ : ℝ) (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
    2*τ*ℓ*(1-Real.exp (-(t-T)/τ))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)

/-- A strict lower margin on the Gram defect at initialization suffices for all
admissible timescales and all positive definite input spectra. -/
theorem tail_from_initial_margin (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {b q : ℝ}
    (hb : 0 < b) (hq : 0 ≤ q) (hmargin : q < 2*τ*b^2)
    (hM0 : ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hC0 : ∀ v, -q*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    TailFloor τ ℓ M := by
  rcases hhalf.lt_or_eq with hlt | heq
  · let δ := 2*τ*b^2-q
    let T := max 0 (Real.log (2*τ*b^2/δ)/(2/τ-4))
    have hT : 0 ≤ T := le_max_left _ _
    have hd : 0 < δ := sub_pos.mpr hmargin
    have hc (v : Fin k → ℝ) : δ*(v ⬝ᵥ v) ≤ v ⬝ᵥ
        (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) + 2*τ*b^2*(v ⬝ᵥ v) := by
      dsimp only [δ]
      linarith [hC0 v]
    have hcone (u : ℝ) (hu : T ≤ u) :=
      cone_finite_time_entry hτ hlt hA sol hb hd hM0 hc (hT.trans hu) ((le_max_right _ _).trans hu)
    refine ⟨T,hT,?_⟩
    intro t ht v
    have h := M_cone_lower_floor hτ hℓ.le hAlo sol hT hcone v ht
    have hp := (sol T hT).1.posSemidef.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hp
    linarith [mul_nonneg (Real.exp_pos (-(t-T)/τ)).le hp]
  · subst τ
    obtain ⟨T,hT,hh⟩ := HebbianEndpointComparison.endpoint_after_return sol hA hℓ hb hq
      (by norm_num at hmargin; exact hmargin) hAlo hM0 hC0
    refine ⟨T,hT,?_⟩
    intro t ht v
    norm_num
    rw [show (T-t)/(1/2:ℝ) = -2*(t-T) by ring]
    exact hh t ht v

/-- A positive scalar feedback initialization works for any full-row-rank weights,
with no eigenvalue multiplicity condition on A. -/
theorem isotropic_tail (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {m : ℝ} (hm : 0 < m)
    (hM0 : Matrix.of (M 0) = m • (1 : Matrix (Fin k) (Fin k) ℝ))
    (hG : (Matrix.of (W 0)*(Matrix.of (W 0))ᵀ).PosDef) : TailFloor τ ℓ M := by
  obtain ⟨g,hg,hgram⟩ := exists_positive_floor hG
  let c := 2*τ*m^2
  let q := max 0 (c-g)
  have hq : 0 ≤ q := le_max_left _ _
  have hc : 0 < c := by dsimp [c]; positivity
  have hq' : q < c := max_lt hc (by linarith)
  apply tail_from_initial_margin hτ hhalf hA sol hℓ hAlo hm hq hq'
  · intro v
    simp [hM0, Matrix.smul_mulVec, dotProduct_smul]
  · intro v
    have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hx := mul_le_mul_of_nonneg_right (show c-g ≤ q from le_max_right _ _) hn
    simp only [defect, hM0, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    dsimp only [c] at hx
    linarith [hgram v]

/-- A uniform one-sided bound on the initial defect propagates with rate four. -/
theorem defect_decay_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {K : ℝ} (hinit : ∀ v, -K*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    -(Real.exp (-4*t)*K)*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
  have hx := HebbianCone.weighted_defect_monotone hτ hhalf hA sol v (a := 0) (b := t) (by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_smul, star_trivial, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at hx
  change _ ≤ Real.exp (4*t)*(v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v)) at hx
  rw [show -4*t= -(4*t) by ring, Real.exp_neg,
    show -((Real.exp (4*t))⁻¹*K) * (v ⬝ᵥ v) = (Real.exp (4*t))⁻¹*(-K*(v ⬝ᵥ v)) by ring,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (hinit v).trans hx

/-- For arbitrary spectra and arbitrary initial feedback, failure of the tail
estimate forces every positive spectral lower bound at every time to decay at
least as fast as exp(-2t). The constant is any initial one-sided defect bound. -/
theorem persistence_or_decay (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {K : ℝ} (hK : 0 ≤ K)
    (hinit : ∀ v, -K*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    TailFloor τ ℓ M ∨ ∀ t ≥ 0, ∀ b : ℝ, 0 < b →
      (∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)) → 2*τ*b^2 ≤ Real.exp (-4*t)*K := by
  by_cases h : TailFloor τ ℓ M
  · exact Or.inl h
  right
  intro t ht b hb hM
  by_contra! hlt
  have hq := mul_nonneg (Real.exp_pos (-4*t)).le hK
  have hh := tail_from_initial_margin hτ hhalf hA (shifted_solution sol ht) hℓ hAlo
    hb hq hlt (by simpa using hM) (by simpa using defect_decay_floor hτ hhalf hA sol hinit ht)
  obtain ⟨T,hT,hfloor⟩ := hh
  apply h
  refine ⟨t+T,add_nonneg ht hT,?_⟩
  intro u hu v
  simpa only [show t+(u-t)=u by ring, show u-t-T=u-(t+T) by ring] using hfloor (u-t) (by linarith) v

/-- Any fixed positive spectral floor attained arbitrarily late implies the full sharp envelope. -/
theorem tail_from_recurrent_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {b : ℝ} (hb : 0 < b)
    (hreturn : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)) :
    TailFloor τ ℓ M := by
  let q := τ*b^2
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨K,hK,hinit⟩ := defect_initial_lower sol hτ
  let start := max 0 (Real.log (K/q+1)/4)
  have hstart : 0 ≤ start := le_max_left _ _
  obtain ⟨t,ht,hfloor⟩ := hreturn start hstart
  have ht0 := hstart.trans ht
  have hsmall : Real.exp (-4*t)*K ≤ q := by
    have hlog : Real.log (K/q+1) ≤ 4*t := by
      linarith [show Real.log (K/q+1)/4 ≤ start from le_max_right _ _]
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (show 0 < K/q+1 by positivity)] at hexp
    rw [show -4*t = -(4*t) by ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hexp hq.le, div_mul_cancel₀ K hq.ne']
  rcases persistence_or_decay hτ hhalf hA sol hℓ hAlo hK hinit with h | h
  · exact h
  · have hx := (h t ht0 b hb hfloor).trans hsmall
    dsimp only [q] at hx hq
    linarith


/-- On a repeated eigenspace a nonzero projected volume gives the tail estimate
also at the critical timescale, for arbitrary positive definite initial feedback. -/
theorem eigenvolume_tail (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 < μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : TailFloor τ ℓ M := by
  apply tail_from_recurrent_floor hτ hhalf hA sol hℓ hAlo (b := μ/((k:ℝ)+1)) (by positivity)
  exact fun _ hT => recurrent_floor hτ hhalf hA sol hμ hE h0 hT

open MeasureTheory

/-- Almost every official initial pair satisfies persistence on the entire closed
upper timescale range when the input has an orthonormal k-frame of one eigenvalue. -/
theorem ae_eigenvolume_tail (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {E : Matrix (Fin n) (Fin k) ℝ} (hμ : 0 < μ) (hE : A * E = μ • E)
    (hIso : Eᵀ * E = 1) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∀ᵐ p : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = p.1 → TailFloor τ ℓ M := by
  filter_upwards [ae_initial_minor hIso] with p hp
  intro W M sol hW
  exact eigenvolume_tail hτ hhalf hA sol hμ hE (by simpa [vol,hW] using hp) hℓ hAlo

end HebbianClosedPersistence
