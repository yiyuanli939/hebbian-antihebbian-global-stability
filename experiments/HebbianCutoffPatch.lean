import HebbianCutoffFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A common scalar cutoff of the entire vector field, equal to one on a
specified compact tube inside the nonsingular feedback domain. -/
namespace HebbianCutoffPatch

open Set Filter Metric Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive collar between the compact set and the support boundary is
obtained by thresholding a smooth positive function for a bounded open set. -/
theorem scalar_cutoff {K U : Set E} (hK : IsCompact K) (hn : K.Nonempty) (hU : IsOpen U)
    (hsub : K ⊆ U) : ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp hK.isBounded
  let V := U ∩ ball 0 R
  obtain ⟨f,hf,hs,hr⟩ := (hU.inter Metric.isOpen_ball).exists_contDiff_support_eq (n:=1)
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hs.continuous.continuousOn
  have hxv : x ∈ support f := hf.symm ▸ (show x ∈ V from ⟨hsub hx,hR hx⟩)
  have hm : 0 < f x := lt_of_le_of_ne (hr (mem_range_self x)).1 (Ne.symm hxv)
  let χ (y : E) := Real.smoothTransition (2 * f y / f x - 1)
  let D := {y : E | f x / 2 ≤ f y}
  have hD : IsClosed D := isClosed_le continuous_const hs.continuous
  have hsupport : tsupport χ ⊆ D := by
    apply closure_minimal _ hD
    intro y hy
    by_contra! h
    apply hy
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    apply (div_le_iff₀ hm).mpr
    change ¬ (f x / 2 ≤ f y) at h
    linarith
  have hdv : D ⊆ V := by
    intro y hy
    change y ∈ U ∩ ball 0 R
    rw [← hf]
    change f y ≠ 0
    have hxy : f x / 2 ≤ f y := hy
    linarith
  have ht : tsupport χ ⊆ closedBall 0 R :=
    hsupport.trans (hdv.trans fun _ hy => ball_subset_closedBall hy.2)
  refine ⟨χ,Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul hs).div_const _).sub contDiff_const),
    (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure ht,
    hsupport.trans (hdv.trans inter_subset_left),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,?_⟩
  intro y hy
  apply Real.smoothTransition.one_of_one_le
  have hh : f x ≤ f y := hmin hy
  have hq := (le_div_iff₀ hm).mpr (show 2 * f x ≤ 2 * f y by linarith)
  linarith

omit [FiniteDimensional ℝ E] in
/-- A field only smooth on U becomes a globally smooth, compactly supported
field after multiplication by this common cutoff. -/
theorem smooth_cutoff_field {U : Set E} (hU : IsOpen U) {F : E → E}
    (hF : ContDiffOn ℝ 1 F U) {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (fun x => χ x • F x) ∧ HasCompactSupport (fun x => χ x • F x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,hχc.smul_right (f':=F)⟩
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hF x (hχU hx)).contDiffAt (hU.mem_nhds (hχU hx)))
  · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy,Pi.zero_apply,zero_smul]

end HebbianCutoffPatch
