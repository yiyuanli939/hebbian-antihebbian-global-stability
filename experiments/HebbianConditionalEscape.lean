import HebbianSpectralPersistence
import ClaudeHebbianEndgame

/-! Trajectory-level escape estimates for the conditional rectangular Jacobian. -/
namespace HebbianConditionalEscape

open Matrix Set Filter MeasureTheory ClaudeHebbianEndgame
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem hasFloor_of_tail {ℓ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (sol : IsSolution τ A W M) (hf : HebbianClosedPersistence.TailFloor τ ℓ M) : HasFloor M := by
  obtain ⟨T,hT,hr⟩ := hf
  let b := 2*τ*ℓ*(1-Real.exp (-1))
  have hb : 0 < b := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨b,hb,T+τ,by linarith,?_⟩
  intro t ht
  have ht' : T ≤ t := by linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((sol t (hT.trans ht')).1.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
  intro v
  have he : Real.exp (-(t-T)/τ) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hτ).mpr (by linarith))
  have hb' : b ≤ 2*τ*ℓ*(1-Real.exp (-(t-T)/τ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
    (mul_le_mul_of_nonneg_right hb' hn).trans (hr t ht' v)

private theorem inverse_eigenvalue_le_trace {N : Matrix (Fin k) (Fin k) ℝ} (hp : N.PosDef)
    (i : Fin k) : (hp.isHermitian.eigenvalues i)⁻¹ ≤ N⁻¹.trace := by
  let v : Fin k → ℝ := hp.isHermitian.eigenvectorBasis i
  let μ := hp.isHermitian.eigenvalues i
  have hv : v ≠ 0 := by simpa [v] using hp.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  have he : N *ᵥ v = μ • v := hp.isHermitian.mulVec_eigenvectorBasis i
  have hμ : 0 < μ := hp.eigenvalues_pos i
  have hinv : N⁻¹ *ᵥ v = μ⁻¹ • v := by
    calc
      N⁻¹ *ᵥ v = μ⁻¹ • (N⁻¹ *ᵥ (μ • v)) := by rw [Matrix.mulVec_smul,inv_smul_smul₀ hμ.ne']
      _ = μ⁻¹ • v := by rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), Matrix.one_mulVec]
  have hev : Module.End.HasEigenvector (Matrix.toLin' N⁻¹) μ⁻¹ v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hinv,hv⟩
  have hmem := (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
  change _ ∈ spectrum ℝ (Matrix.toLinAlgEquiv' N⁻¹) at hmem
  rw [AlgEquiv.spectrum_eq,hp.inv.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨j,hj⟩ := hmem
  rw [hp.inv.isHermitian.trace_eq_sum_eigenvalues]
  change μ⁻¹ ≤ _
  rw [← hj]
  exact Finset.single_le_sum (fun l _ => (hp.inv.eigenvalues_pos l).le) (Finset.mem_univ j)

/-- Without a physical feedback floor the inverse trace grows at least
exponentially throughout the forward ray, including when the initial weights vanish. -/
theorem inverse_trace_exponential (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M) :
    ∃ c > 0, ∀ t ≥ 0, c*Real.exp (2*t) ≤ (Matrix.of (M t))⁻¹.trace := by
  obtain ⟨ℓ,hℓ,hAlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  rcases HebbianSpectralPersistence.spectral_dichotomy hk hτ hhalf hA sol hℓ hAlo with hf | ⟨D,hD,hd⟩
  · exact (hbad (hasFloor_of_tail hτ hℓ sol hf)).elim
  have hD' : 0 < D+1 := by linarith
  refine ⟨(D+1)⁻¹,inv_pos.mpr hD',fun t ht => ?_⟩
  obtain ⟨i,_,hi⟩ := hd t ht
  have hp := (sol t ht).1
  have hl : hp.isHermitian.eigenvalues i ≤ (D+1)*Real.exp (-2*t) := by
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hbase := inv_anti₀ (hp.eigenvalues_pos i) hl
  apply le_trans _ ((inverse_eigenvalue_le_trace hp i))
  rw [_root_.mul_inv_rev, ← Real.exp_neg, show -(-2*t)=2*t by ring, mul_comm] at hbase
  exact hbase

/-- The inverse trace itself tends to infinity, enough for a direct finite-window
mean-value lower bound on the conditional log determinant. -/
theorem inverse_trace_tendsto_atTop (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M) :
    Tendsto (fun t => (Matrix.of (M t))⁻¹.trace) atTop atTop := by
  obtain ⟨c,hc,hlo⟩ := inverse_trace_exponential hk hτ hhalf hA sol hbad
  apply tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0,hlo⟩)
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul_atTop hc

/-- The physical inverse trace is continuous on the positive time ray. -/
theorem continuousOn_inverse_trace (sol : IsSolution τ A W M) :
    ContinuousOn (fun t => (Matrix.of (M t))⁻¹.trace) (Ici 0) := by
  intro t ht
  have hm : ContinuousWithinAt (fun s => Matrix.of (M s)) (Ici 0) t := (sol t ht).2.2.continuousWithinAt
  have hi : ContinuousAt (fun X : Matrix (Fin k) (Fin k) ℝ => X⁻¹) (Matrix.of (M t)) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (sol t ht).1.det_pos.ne')
  have hh : ContinuousWithinAt (fun u => (Matrix.of (M u))⁻¹) (Ici 0) t :=
    hi.comp_continuousWithinAt (f := fun u => Matrix.of (M u)) hm
  exact (show Continuous (fun D : Matrix (Fin k) (Fin k) ℝ => D.trace) from
    continuous_id.matrix_trace).continuousAt.comp_continuousWithinAt (f := fun u => (Matrix.of (M u))⁻¹) hh

/-- The time average entering the log Jacobian diverges on every failing trajectory. -/
theorem inverse_trace_average (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M) :
    Tendsto (fun t : ℝ => (∫ u in 0..t, (Matrix.of (M u))⁻¹.trace)/t) atTop atTop := by
  obtain ⟨c,hc,hlo⟩ := inverse_trace_exponential hk hτ hhalf hA sol hbad
  apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  apply (le_div_iff₀ ht).mpr
  have hl (u : ℝ) (hu : u ∈ Icc 0 t) : (2*c)*u ≤ (Matrix.of (M u))⁻¹.trace := by
    apply le_trans _ (hlo u hu.1)
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) hc.le]
  have hi := intervalIntegral.integral_mono_on ht.le
    ((continuous_const.mul continuous_id).intervalIntegrable (μ:=volume) 0 t)
    ((continuousOn_inverse_trace sol).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht.le) hl
  change (∫ u in 0..t, (2*c)*u) ≤ _ at hi
  change c*t*t ≤ _
  rw [intervalIntegral.integral_const_mul,integral_id] at hi
  norm_num at hi
  linarith

/-- For any positive gain the conditional determinant lower bound grows
without bound, and in particular it does so on the integer sampling times. -/
theorem exp_integral_escape (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M)
    {g : ℝ} (hg : 0 < g) (d : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-d*t+g*(∫ u in 0..t, (Matrix.of (M u))⁻¹.trace))) atTop atTop := by
  have h := (inverse_trace_average hk hτ hhalf hA sol hbad).const_mul_atTop hg
  apply Real.tendsto_exp_atTop.comp
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [h.eventually_ge_atTop (d+1),eventually_gt_atTop (0:ℝ)] with t ht ht0
  change d+1 ≤ g*((∫ u in 0..t, (Matrix.of (M u))⁻¹.trace)/t) at ht
  rw [← mul_div_assoc,le_div_iff₀ ht0] at ht
  change t ≤ _
  linarith

#print axioms inverse_trace_exponential
#print axioms inverse_trace_tendsto_atTop
#print axioms inverse_trace_average
#print axioms exp_integral_escape

end HebbianConditionalEscape
