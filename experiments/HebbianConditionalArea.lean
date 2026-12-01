import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Null sets for conditional volume growth on finite-time open domains

All derivatives can be relative to a measurable domain. Integrating only
over points whose terminal state lies in a fixed finite-measure set avoids
any uniform-in-the-orbit forward bound. -/

namespace HebbianConditionalArea

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

/-- Area on each measurable injectivity set and Fatou exclude any prescribed
subset whose actual Jacobians tend to infinity and which eventually stays on
the injectivity sets. The prescribed subset is not required to be measurable. -/
theorem bounded_image_null {S : ℕ → Set E} {D B : Set E}
    {F : ℕ → E → E} {J : ℕ → E → E →L[ℝ] E}
    (hS : ∀ n, MeasurableSet (S n)) (hD : μ D ≠ ∞)
    (hf : ∀ n, ∀ x ∈ S n, HasFDerivWithinAt (F n) (J n x) (S n) x)
    (hi : ∀ n, InjOn (F n) (S n)) (himg : ∀ n, F n '' S n ⊆ D)
    (hbad : ∀ x ∈ B, (∀ᶠ n in atTop, x ∈ S n) ∧
      Tendsto (fun n : ℕ => |(J n x).det|) atTop atTop) : μ B = 0 := by
  let g (n : ℕ) := (S n).indicator (fun x => ENNReal.ofReal |(J n x).det|)
  have hg (n : ℕ) : AEMeasurable (g n) μ := (aemeasurable_indicator_iff (hS n)).mpr
    (aemeasurable_ofReal_abs_det_fderivWithin μ (hS n) (hf n))
  let G (n : ℕ) := (hg n).mk (g n)
  have hG (n : ℕ) : Measurable (G n) := (hg n).measurable_mk
  have hbound (n : ℕ) : ∫⁻ x, G n x ∂μ ≤ μ D := by
    rw [lintegral_congr_ae (hg n).ae_eq_mk.symm]
    change ∫⁻ x, (S n).indicator _ x ∂μ ≤ _
    rw [lintegral_indicator (hS n), lintegral_abs_det_fderiv_eq_addHaar_image μ (hS n) (hf n) (hi n)]
    exact measure_mono (himg n)
  have hlim : ∀ᵐ x ∂μ, liminf (fun n => G n x) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hG) (ne_top_of_le_ne_top hD
      ((lintegral_liminf_le hG).trans (liminf_le_of_frequently_le' (.of_forall hbound))))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hlim, ae_all_iff.mpr (fun n => (hg n).ae_eq_mk)] with x hfin heq
  intro hx
  obtain ⟨hstay,hinf⟩ := hbad x hx
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal |(J n x).det| = G n x := by
    filter_upwards [hstay] with n hn
    simpa only [g,Set.indicator_of_mem hn] using heq n
  have htop := ((ENNReal.tendsto_ofReal_atTop.comp hinf).congr' hev).liminf_eq
  exact hfin.ne htop

/-- Canonical measurable truncation. Differentiability of F on U gives
measurability of U ∩ F⁻¹(D), with no global measurability assumption on
the arbitrary extension of F or J outside U. -/
theorem truncated_growth_null {U : ℕ → Set E} {D B : Set E}
    {F : ℕ → E → E} {J : ℕ → E → E →L[ℝ] E}
    (hU : ∀ n, MeasurableSet (U n)) (hmD : MeasurableSet D) (hD : μ D ≠ ∞)
    (hf : ∀ n, ∀ x ∈ U n, HasFDerivWithinAt (F n) (J n x) (U n) x)
    (hi : ∀ n, InjOn (F n) (U n))
    (hbad : ∀ x ∈ B, (∀ᶠ n in atTop, x ∈ U n ∧ F n x ∈ D) ∧
      Tendsto (fun n : ℕ => |(J n x).det|) atTop atTop) : μ B = 0 := by
  let S (n : ℕ) := U n ∩ F n ⁻¹' D
  have hS (n : ℕ) : MeasurableSet (S n) := by
    have hc : ContinuousOn (F n) (U n) := fun x hx => (hf n x hx).continuousWithinAt
    have hm := hc.domRestrict.measurable hmD
    have hh := MeasurableSet.subtype_image (hU n) hm
    have heq : Subtype.val '' ((U n).domRestrict (F n) ⁻¹' D) = S n := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.2,hy⟩
      · rintro ⟨hx,hd⟩
        exact ⟨⟨x,hx⟩,hd,rfl⟩
    exact heq ▸ hh
  apply bounded_image_null μ hS hD
    (fun n x hx => (hf n x hx.1).mono inter_subset_left)
    (fun n => (hi n).mono inter_subset_left)
    (fun _ _ ⟨_,hx,he⟩ => he ▸ hx.2)
  exact hbad

/-- A single measurable null superset covers all radii/patches. Both the
maps and their existence domains may depend on the patch. A different
patch may be used for each individual global trajectory. -/
theorem countable_truncations {U : ℕ → ℕ → Set E} {D : ℕ → Set E}
    {F : ℕ → ℕ → E → E} {J : ℕ → ℕ → E → E →L[ℝ] E} {B : Set E}
    (hU : ∀ r n, MeasurableSet (U r n))
    (hmD : ∀ r, MeasurableSet (D r)) (hD : ∀ r, μ (D r) ≠ ∞)
    (hf : ∀ r n, ∀ x ∈ U r n, HasFDerivWithinAt (F r n) (J r n x) (U r n) x)
    (hi : ∀ r n, InjOn (F r n) (U r n))
    (hbad : ∀ x ∈ B, ∃ r : ℕ, (∀ᶠ n in atTop, x ∈ U r n ∧ F r n x ∈ D r) ∧
      Tendsto (fun n : ℕ => |(J r n x).det|) atTop atTop) :
    ∃ Z : Set E, B ⊆ Z ∧ MeasurableSet Z ∧ μ Z = 0 := by
  let B₀ (r : ℕ) := {x : E | (∀ᶠ n in atTop, x ∈ U r n ∧ F r n x ∈ D r) ∧
    Tendsto (fun n : ℕ => |(J r n x).det|) atTop atTop}
  have hnull (r : ℕ) : μ (B₀ r) = 0 :=
    truncated_growth_null μ (hU r) (hmD r) (hD r) (hf r) (hi r) (fun _ hx => hx)
  apply exists_measurable_superset_of_null
  apply measure_mono_null (t := ⋃ r, B₀ r) _ (measure_iUnion_null hnull)
  intro x hx
  obtain ⟨r,hr⟩ := hbad x hx
  exact mem_iUnion.mpr ⟨r,hr⟩

end HebbianConditionalArea
