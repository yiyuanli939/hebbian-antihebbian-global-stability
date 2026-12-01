import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-! # The measure step in the endpoint fiber-volume argument

A polynomial bound on the integral of the flow Jacobian on any measurable
initial set rules out positive measure for trajectories with superpolynomial
lower growth. The lower growth rates may vary with the trajectory. -/

namespace HebbianPolynomialVolume

open Filter Set MeasureTheory
open scoped ENNReal Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Fatou's lemma bounds the pointwise normalized liminf almost everywhere,
for any finite positive normalizing sequence. No finite-measure hypothesis. -/
theorem ae_liminf_div_lt_top {J : ℕ → X → ℝ≥0∞} {b : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hJ : ∀ n, Measurable (J n)) (hC : C ≠ ∞)
    (hb0 : ∀ n, b n ≠ 0) (hbT : ∀ n, b n ≠ ∞)
    (hbound : ∀ n, ∫⁻ x, J n x ∂μ ≤ C * b n) :
    ∀ᵐ x ∂μ, liminf (fun n => J n x / b n) atTop < ∞ := by
  let f := fun n x => J n x / b n
  have hm (n) : Measurable (f n) := (hJ n).div_const _
  have hnorm (n) : ∫⁻ x, f n x ∂μ ≤ C := by
    simp only [f, div_eq_mul_inv, lintegral_mul_const _ (hJ n)]
    exact (ENNReal.div_le_iff (hb0 n) (hbT n)).2 (hbound n)
  apply ae_lt_top (Measurable.liminf hm)
  apply ne_top_of_le_ne_top hC
  exact (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (.of_forall hnorm))

/-- Under the polynomial integral bound, the entire infinite-liminf set within
a measurable initial set has measure zero in the original measure. -/
theorem polynomial_exception_null {K : Set X} (hK : MeasurableSet K)
    {J : ℕ → X → ℝ≥0∞} (hJ : ∀ n, Measurable (J n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (d : ℕ)
    (hbound : ∀ n, ∫⁻ x in K, J n x ∂μ ≤ C * ((n:ℝ≥0∞)+1)^d) :
    μ {x | x ∈ K ∧ liminf (fun n => J n x / ((n:ℝ≥0∞)+1)^d) atTop = ∞} = 0 := by
  have h := ae_liminf_div_lt_top (μ := μ.restrict K) hJ hC
    (b := fun n => ((n:ℝ≥0∞)+1)^d) (fun n => by positivity) (fun n => by finiteness) hbound
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(ae_restrict_iff' hK).mp h] with x hx
  exact fun ⟨hmem, htop⟩ => (hx hmem).ne htop

/-- Real-valued Jacobian version. Even the specified exceptional subset need
not be measurable; the measure-zero conclusion is an outer measure statement. -/
theorem real_growth_subset_null {K B : Set X} (hK : MeasurableSet K)
    {J : ℕ → X → ℝ} (hJ : ∀ n, Measurable (J n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (d : ℕ)
    (hbound : ∀ n, ∫⁻ x in K, ENNReal.ofReal (J n x) ∂μ ≤ C * ((n:ℝ≥0∞)+1)^d)
    (hgrowth : ∀ x ∈ B, Tendsto (fun n : ℕ => J n x / ((n:ℝ)+1)^d) atTop atTop) :
    μ (B ∩ K) = 0 := by
  apply measure_mono_null _ (polynomial_exception_null hK
    (fun n => ENNReal.measurable_ofReal.comp (hJ n)) hC d hbound)
  rintro x ⟨hx, hmem⟩
  refine ⟨hmem, ?_⟩
  have h := (ENNReal.tendsto_ofReal_atTop.comp (hgrowth x hx)).liminf_eq
  have heq (n : ℕ) : ENNReal.ofReal (J n x / ((n:ℝ)+1)^d) =
      ENNReal.ofReal (J n x) / ((n:ℝ≥0∞)+1)^d := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  simpa only [Function.comp_def, heq] using h

/-- In particular, point-dependent positive exponential rates and prefactors
suffice. This is the version used after integrating the fiber divergence. -/
theorem exponential_growth_subset_null {K B : Set X} (hK : MeasurableSet K)
    {J : ℕ → X → ℝ} (hJ : ∀ n, Measurable (J n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (d : ℕ)
    (hbound : ∀ n, ∫⁻ x in K, ENNReal.ofReal (J n x) ∂μ ≤ C * ((n:ℝ≥0∞)+1)^d)
    (hgrowth : ∀ x ∈ B, ∃ c > (0:ℝ), ∃ b > (0:ℝ),
      ∀ᶠ n : ℕ in atTop, c * Real.exp (b * ((n:ℝ)+1)) ≤ J n x) :
    μ (B ∩ K) = 0 := by
  apply real_growth_subset_null hK hJ hC d hbound
  intro x hx
  obtain ⟨c, hc, b, hb, hexp⟩ := hgrowth x hx
  have htimes : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := ((tendsto_exp_mul_div_rpow_atTop (d:ℝ) b hb).comp htimes).const_mul_atTop hc
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [hexp] with n hn
  simp only [Function.comp_apply, Real.rpow_natCast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (by positivity)

end HebbianPolynomialVolume
