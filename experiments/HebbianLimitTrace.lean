import HebbianEigenvolumePersistence

namespace HebbianLimitTrace

open Matrix Filter Set MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEigenvolume HebbianEigenvolumePersistence
open scoped Topology

variable {k n : ℕ} {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- If an observed eigenspace minor is nonzero initially, the inverse trace
of every positive definite point limit is at most k divided by its eigenvalue. -/
theorem limit_trace_le (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 ≤ μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    {B : Fin k → Fin n → ℝ} {N : Matrix (Fin k) (Fin k) ℝ} (hN : N.PosDef)
    (hW : Tendsto W atTop (𝓝 B)) (hM : Tendsto (fun t => Matrix.of (M t)) atTop (𝓝 N)) :
    μ * N⁻¹.trace ≤ k := by
  have hv : Tendsto (fun t => vol W E t ^ 2) atTop (𝓝 ((Matrix.of B * E).det ^ 2)) := by
    have hc : Continuous (fun X : Matrix (Fin k) (Fin n) ℝ => (X * E).det ^ 2) := by fun_prop
    exact hc.continuousAt.tendsto.comp hW
  have hi : ContinuousAt (fun X : Matrix (Fin k) (Fin k) ℝ => X⁻¹) N :=
    continuousAt_matrix_inv N (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hN.det_pos.ne')
  have htr : Tendsto (fun t => μ * (Matrix.of (M t))⁻¹.trace) atTop (𝓝 (μ * N⁻¹.trace)) := by
    have hc : Continuous (fun X : Matrix (Fin k) (Fin k) ℝ => μ * X.trace) := by fun_prop
    exact hc.continuousAt.tendsto.comp (hi.tendsto.comp hM)
  by_contra! hbad
  let ε := (μ * N⁻¹.trace - (k:ℝ))/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : (k:ℝ)+ε < μ * N⁻¹.trace := by dsimp [ε]; linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hv.eventually_lt_const
    (show (Matrix.of B * E).det ^ 2 < (Matrix.of B * E).det ^ 2 + 1 by linarith)).and
    (htr.eventually_const_lt he'))
  let s := max T 0
  have hs : 0 ≤ s := le_max_right _ _
  let Ws (u : ℝ) := W (s+u)
  let Ms (u : ℝ) := M (s+u)
  have hsSol : IsSolution τ A Ws Ms := shifted_solution sol hs
  have hvol : vol Ws E 0 ≠ 0 := by simpa [Ws,vol] using vol_ne_zero sol hμ hE h0 hs
  have hcap (u : ℝ) (hu : 0 ≤ u) : vol Ws E u ^ 2 ≤ (Matrix.of B * E).det ^ 2 + 1 :=
    (hT (s+u) (le_trans (le_max_left _ _) (le_add_of_nonneg_right hu))).1.le
  obtain ⟨u,hu,h⟩ := recurrent_inverse_trace hsSol hμ hE hvol hcap he (le_refl 0)
  exact (not_lt_of_ge h) (hT (s+u) (le_trans (le_max_left _ _) (le_add_of_nonneg_right hu))).2

/-- One initial exceptional set excludes every convergent solution violating
this spectral test, without restrictions on the timescale. -/
theorem ae_limit_trace_le {E : Matrix (Fin n) (Fin k) ℝ} (hIso : Eᵀ * E = 1)
    (hμ : 0 ≤ μ) (hE : A * E = μ • E) :
    ∀ᵐ x : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → ∀ (B : Fin k → Fin n → ℝ) (N : Matrix (Fin k) (Fin k) ℝ),
        N.PosDef → Tendsto W atTop (𝓝 B) → Tendsto (fun t => Matrix.of (M t)) atTop (𝓝 N) →
        μ * N⁻¹.trace ≤ k := by
  filter_upwards [ae_initial_minor hIso] with x hx
  intro W M sol hW B N hN hlimW hlimM
  exact limit_trace_le sol hμ hE (by simpa [vol,hW] using hx) hN hlimW hlimM

end HebbianLimitTrace
