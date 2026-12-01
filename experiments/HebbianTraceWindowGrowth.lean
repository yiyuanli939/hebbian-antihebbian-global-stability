import HebbianPolynomialVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HebbianTraceWindowGrowth

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Correcting L=log J by H(B-U s) eliminates the derivative of the active
trace, even when that derivative oscillates. The cap is needed only on a tail. -/
theorem corrected_log_growth {L H B h b : ℝ → ℝ} {a U T p : ℝ}
    (hT : 0 < T)
    (hL : ∀ s ≥ T, HasDerivWithinAt L (H s*(a-b s)) (Ici T) s)
    (hH : ∀ s ≥ T, HasDerivWithinAt H (h s) (Ici T) s)
    (hB : ∀ s ≥ T, HasDerivWithinAt B (b s) (Ici T) s)
    (hh : ∀ s ≥ T, h s ≤ 0) (hcap : ∀ s ≥ T, B s ≤ U*s)
    (hrate : ∀ s ≥ T, p ≤ (a-U)*(s*H s)) :
    MonotoneOn (fun s => L s + H s*(B s-U*s) - p*Real.log s) (Ici T) := by
  let g (s : ℝ) := (a-U)*H s + h s*(B s-U*s) - p*s⁻¹
  have hd (s : ℝ) (hs : T ≤ s) : HasDerivWithinAt
      (fun t => L t+H t*(B t-U*t)-p*Real.log t) (g s) (Ici T) s := by
    have h := ((hL s hs).add ((hH s hs).mul ((hB s hs).sub
      ((hasDerivWithinAt_id s (Ici T)).const_mul U)))).sub
      ((Real.hasDerivAt_log (hT.trans_le hs).ne').hasDerivWithinAt.const_mul p)
    apply h.congr_deriv
    dsimp [g]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
  intro s hs
  have hs' : T ≤ s := interior_subset hs
  have hp : p*s⁻¹ ≤ (a-U)*H s := by
    rw [← div_eq_mul_inv,div_le_iff₀ (hT.trans_le hs')]
    linarith only [hrate s hs']
  dsimp [g]
  linarith [mul_nonneg_of_nonpos_of_nonpos (hh s hs') (sub_nonpos.mpr (hcap s hs'))]

/-- A strict trace margin and divergent physical inverse trace force growth
faster than each polynomial, with no uniform rate across initial conditions. -/
theorem normalized_jacobian_tendsto {L H B h b : ℝ → ℝ} {a U : ℝ} (hU : U < a)
    (hL : ∀ s ≥ 1, HasDerivWithinAt L (H s*(a-b s)) (Ici 1) s)
    (hH : ∀ s ≥ 1, HasDerivWithinAt H (h s) (Ici 1) s)
    (hB : ∀ s ≥ 1, HasDerivWithinAt B (b s) (Ici 1) s)
    (hh : ∀ s ≥ 1, h s ≤ 0) (hpos : ∀ s ≥ 1, 0 ≤ H s)
    (hcap : ∀ᶠ s in atTop, B s ≤ U*s) (hlim : Tendsto (fun s => s*H s) atTop atTop)
    (d : ℕ) : Tendsto (fun s : ℝ => Real.exp (L s) / s^d) atTop atTop := by
  let p : ℝ := d+1
  have hrate : ∀ᶠ s in atTop, p ≤ (a-U)*(s*H s) := by
    filter_upwards [hlim.eventually_ge_atTop (p/(a-U))] with s hs
    exact (div_le_iff₀' (sub_pos.mpr hU)).mp hs
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hcap.and (hrate.and (eventually_ge_atTop (1:ℝ))))
  have h1 := (hT T le_rfl).2.2
  have hsub := Ici_subset_Ici.mpr h1
  have hmon := corrected_log_growth (zero_lt_one.trans_le h1)
    (fun s hs => (hL s (h1.trans hs)).mono hsub) (fun s hs => (hH s (h1.trans hs)).mono hsub)
    (fun s hs => (hB s (h1.trans hs)).mono hsub) (fun s hs => hh s (h1.trans hs))
    (fun s hs => (hT s hs).1) (fun s hs => (hT s hs).2.1)
  let C := L T+H T*(B T-U*T)-p*Real.log T
  have hlow (s : ℝ) (hs : T ≤ s) : C+Real.log s ≤ L s - d*Real.log s := by
    have he := hmon (a := T) (b := s) (by simp) hs hs
    have hneg := mul_nonpos_of_nonneg_of_nonpos (hpos s (h1.trans hs)) (sub_nonpos.mpr (hT s hs).1)
    dsimp [p,C] at he ⊢
    linarith
  have hl : Tendsto (fun s : ℝ => L s - d*Real.log s) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨T,hlow⟩) (tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)
  apply (Real.tendsto_exp_atTop.comp hl).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Function.comp_def,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hs]

/-- The common scaling contributes a nonnegative polynomial prefactor. -/
theorem normalized_jacobian_of_drift {L H B h b : ℝ → ℝ} {a U c : ℝ} (hU : U < a)
    (hc : 0 ≤ c)
    (hL : ∀ s ≥ 1, HasDerivWithinAt L (c/s+H s*(a-b s)) (Ici 1) s)
    (hH : ∀ s ≥ 1, HasDerivWithinAt H (h s) (Ici 1) s)
    (hB : ∀ s ≥ 1, HasDerivWithinAt B (b s) (Ici 1) s)
    (hh : ∀ s ≥ 1, h s ≤ 0) (hpos : ∀ s ≥ 1, 0 ≤ H s)
    (hcap : ∀ᶠ s in atTop, B s ≤ U*s) (hlim : Tendsto (fun s => s*H s) atTop atTop)
    (d : ℕ) : Tendsto (fun s : ℝ => Real.exp (L s) / s^d) atTop atTop := by
  let L₀ (s : ℝ) := L s-c*Real.log s
  have hd (s : ℝ) (hs : 1 ≤ s) : HasDerivWithinAt L₀ (H s*(a-b s)) (Ici 1) s := by
    apply ((hL s hs).sub ((Real.hasDerivAt_log (zero_lt_one.trans_le hs).ne').hasDerivWithinAt.const_mul c)).congr_deriv
    simp [div_eq_mul_inv]
  apply tendsto_atTop_mono' atTop _ (normalized_jacobian_tendsto hU hd hH hB hh hpos hcap hlim d)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hs) _)
  exact Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hc (Real.log_nonneg hs)))

/-- The entire trace-window collapse subset is null under a polynomial
initial-volume bound on the actual weighted Jacobian at integer times. -/
theorem window_exception_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K Z : Set X} (hK : MeasurableSet K) (J : ℕ → X → ℝ)
    (hJ : ∀ n, Measurable (J n)) {C : ℝ≥0∞} (hC : C ≠ ∞) (d : ℕ)
    (hvol : ∀ n, ∫⁻ x in K, ENNReal.ofReal (J n x) ∂μ ≤ C*((n:ℝ≥0∞)+1)^d)
    (hpath : ∀ x ∈ Z, ∃ (L H B h b : ℝ → ℝ) (a U c : ℝ), U < a ∧ 0 ≤ c ∧
      (∀ n : ℕ, J n x = Real.exp (L ((n:ℝ)+1))) ∧
      (∀ s ≥ 1, HasDerivWithinAt L (c/s+H s*(a-b s)) (Ici 1) s) ∧
      (∀ s ≥ 1, HasDerivWithinAt H (h s) (Ici 1) s) ∧
      (∀ s ≥ 1, HasDerivWithinAt B (b s) (Ici 1) s) ∧
      (∀ s ≥ 1, h s ≤ 0) ∧ (∀ s ≥ 1, 0 ≤ H s) ∧
      (∀ᶠ s in atTop, B s ≤ U*s) ∧ Tendsto (fun s => s*H s) atTop atTop) : μ (Z ∩ K) = 0 := by
  apply HebbianPolynomialVolume.real_growth_subset_null hK hJ hC d hvol
  intro x hx
  obtain ⟨L,H,B,h,b,a,U,c,hU,hc,hj,hL,hH,hB,hh,hpos,hcap,hl⟩ := hpath x hx
  have hs : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,hj] using (normalized_jacobian_of_drift hU hc hL hH hB hh hpos hcap hl d).comp hs

end HebbianTraceWindowGrowth
