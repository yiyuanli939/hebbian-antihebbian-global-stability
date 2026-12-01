import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Recover the derivative of a finite-time map from a continuous lift of an
exact two-point linear ODE, without assuming any derivative of the flow map. -/
namespace HebbianFlowSecant

open Set Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous exact secant factor at the diagonal is the true derivative. -/
theorem derivative_of_secants {f : E → E} {x : E} {S : Set E} {L : E → E →L[ℝ] E}
    (hl : ContinuousWithinAt L S x)
    (he : ∀ᶠ y in 𝓝[S] x, f y - f x = L y (y-x)) : HasFDerivWithinAt f (L x) S x := by
  apply HasFDerivWithinAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  have hdist := (Metric.tendsto_nhds.mp hl ε hε)
  filter_upwards [he, hdist] with y hy hsmall
  change ‖f y - f x - L x (y-x)‖ ≤ ε * ‖y-x‖
  rw [hy, ← sub_apply]
  exact ((L y - L x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hsmall.le) (norm_nonneg _))

/-- An exact two-point field identity propagates to an exact finite-time map
identity. The comparison path is the fundamental matrix applied to the initial
increment, with a Grönwall uniqueness argument over the entire interval. -/
theorem propagate_secant {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    {B J : ℝ → E →L[ℝ] E} {F : E → E} {K : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (F (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (F (v t)) (Icc a b) t)
    (hj : ∀ t ∈ Icc a b, HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t)
    (hja : J a = ContinuousLinearMap.id ℝ E) (hbound : ∀ t ∈ Ico a b, ‖B t‖ ≤ K)
    (he : ∀ t ∈ Ico a b, F (v t) - F (u t) = B t (v t-u t)) :
    v b - u b = J b (v a-u a) := by
  let d := v a-u a
  let w (t : ℝ) := v t-u t-J t d
  have hw (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt w
      (F (v t)-F (u t)-B t (J t d)) (Icc a b) t := by
    have hconst : HasDerivWithinAt (fun _ : ℝ => d) 0 (Icc a b) t := hasDerivWithinAt_const _ _ _
    simpa only [w,Pi.sub_def,ContinuousLinearMap.comp_apply,map_zero,add_zero,zero_add] using
      ((hv t ht).sub (hu t ht)).sub ((hj t ht).clm_apply hconst)
  have wzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K:=K)
    (f:=w) (f':=fun t => F (v t)-F (u t)-B t (J t d))
    (fun t ht => (hw t ht).continuousWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u htu hub
      exact ⟨ht.1.trans htu, hub.le⟩))
    (by simp [w,d,hja]) (fun t ht => by
      rw [he t ht,← map_sub]
      exact ((B t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))
  exact sub_eq_zero.mp (wzero b ⟨hab,le_rfl⟩)

/-- On a measurable initial patch this derivative can be supplied directly to
change of variables. Smoothness of the time map is a conclusion, and the
lifted solution only needs continuity with respect to initial conditions. -/
theorem derivative_of_lift {a b : ℝ} (hab : a ≤ b) {S : Set E} {x : E} (hx : x ∈ S)
    {φ : E → ℝ → E} {F : E → E} {B J : E → ℝ → E →L[ℝ] E}
    (hinit : ∀ y ∈ S, φ y a = y)
    (hφ : ∀ y ∈ S, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (F (φ y t)) (Icc a b) t)
    (hj : ∀ y ∈ S, ∀ t ∈ Icc a b, HasDerivWithinAt (J y)
      ((B y t).comp (J y t)) (Icc a b) t)
    (hja : ∀ y ∈ S, J y a = ContinuousLinearMap.id ℝ E)
    (hb : ∀ y ∈ S, ∃ K : ℝ, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (he : ∀ y ∈ S, ∀ t ∈ Ico a b, F (φ y t) - F (φ x t) = B y t (φ y t-φ x t))
    (hc : ContinuousWithinAt (fun y => J y b) S x) :
    HasFDerivWithinAt (fun y => φ y b) (J x b) S x := by
  apply derivative_of_secants hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨K,hK⟩ := hb y hy
  simpa only [hinit x hx,hinit y hy] using
    propagate_secant hab (hφ x hx) (hφ y hy) (hj y hy) (hja y hy) hK (he y hy)

end HebbianFlowSecant
