import HebbianEndpointTimeDerivative
import HebbianWeightedImage

/-! Actual finite-time weighted area in the physical endpoint coordinates.
Backward uniqueness gives injectivity, and uniqueness of the linear lift
allows using any fundamental solution in the change of variables. -/
namespace HebbianEndpointActualArea

open Set Filter MeasureTheory Module
open scoped Topology ENNReal NNReal Pointwise
open HebbianEndpointSecant (Mat scaledField secant)
open HebbianPhysicalPullback (State)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)

section Uniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of a continuous linear equation vanishing at the final time
vanishes throughout the interval, regardless of intermediate singularities
of the coefficient operator itself. -/
theorem linear_zero_of_terminal {a b : ℝ} {B : ℝ → E →L[ℝ] E} {w : ℝ → E}
    (hc : ContinuousOn B (Icc a b))
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (B t (w t)) (Icc a b) t) (hz : w b = 0) :
    EqOn w 0 (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C' : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  refine ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (K := C')
    (v := fun t => B t) ?_ (fun t ht => (hw t ht).continuousWithinAt) ?_
    (fun _ _ => mem_univ _) continuousOn_const ?_ (fun _ _ => mem_univ _) hz
  · intro t ht
    exact ((B t).lipschitz.weaken ((hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))).lipschitzOnWith
  · intro t ht
    apply (hw t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with u hu hu'
    exact ⟨hu'.le,hu.trans ht.2⟩
  · intro t _ht
    change HasDerivWithinAt (fun _ : ℝ => (0 : E)) (B t 0) (Iic t) t
    rw [map_zero]
    exact hasDerivWithinAt_const t (Iic t) 0

/-- Terminal values of any two fundamental solutions with the same start agree. -/
theorem fundamental_terminal_unique {a b : ℝ} (hab : a ≤ b) {B : ℝ → E →L[ℝ] E}
    (hc : ContinuousOn B (Icc a b)) {J V : ℝ → E →L[ℝ] E}
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V ((B t).comp (V t)) (Icc a b) t)
    (hi : V a = J a) : V b = J b := by
  have hB : TendstoUniformlyOn (fun _ : Unit => B) B (pure ()) (Ico a b) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ t _ => ?_
    simpa only [dist_self] using hε
  have ht := HebbianLinearFlowDependence.fundamental_endpoint hab hc hJ
    (V := fun _ : Unit => V) (Eventually.of_forall fun _ => hV)
    (Eventually.of_forall fun _ => hi) hB
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Uniqueness

variable {k n : ℕ} {A : Mat n n} {a b : ℝ} {K : Set (State k n)} {φ : State k n → ℝ → State k n}
abbrev EndOp (k n : ℕ) := State k n →L[ℝ] State k n

/-- The same two-point operator which gives the true Jacobian proves that the
endpoint evaluation never identifies distinct initial conditions. -/
theorem endpoint_injective (hab : a ≤ b)
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (scaledField A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2)) :
    InjOn (fun y => φ y b) K := by
  intro x hx y hy he
  let B := fun t => secant A (φ x t) (φ y t)
  let w := fun t => φ y t - φ x t
  have hc : ContinuousOn B (Icc a b) := by
    intro t ht
    exact (HebbianEndpointSecant.continuousAt_secant A (hinv x hx t ht) (hinv y hy t ht)).comp_continuousWithinAt
      (f := fun s => (φ x s,φ y s))
      ((hφ x hx t ht).continuousWithinAt.prodMk (hφ y hy t ht).continuousWithinAt)
  have hw (t) (ht : t ∈ Icc a b) : HasDerivWithinAt w (B t (w t)) (Icc a b) t :=
    ((hφ y hy t ht).sub (hφ x hx t ht)).congr_deriv
      (HebbianEndpointSecant.field_difference A (hinv x hx t ht) (hinv y hy t ht))
  have hz : w b = 0 := sub_eq_zero.mpr he.symm
  have h := linear_zero_of_terminal hc hw hz (left_mem_Icc.mpr hab)
  change φ y a - φ x a = 0 at h
  simpa only [hinit x hx,hinit y hy] using (sub_eq_zero.mp h).symm

/-- A lift selected by any other proof of the weighted Jacobian satisfies the
same terminal derivative statement as the lift produced by existence. -/
theorem derivative_for_fundamental (hab : a ≤ b)
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (scaledField A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2))
    {x : State k n} (hx : x ∈ K) {J : ℝ → EndOp k n} (hJa : J a = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((secant A (φ x t) (φ x t)).comp (J t)) (Icc a b) t) :
    HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  obtain ⟨V,hVa,hV,hd⟩ := HebbianEndpointTimeDerivative.actual_endpoint_derivative A hab hjoint hinit hφ hinv hx
  have hc : ContinuousOn (fun t => secant A (φ x t) (φ x t)) (Icc a b) := by
    intro t ht
    exact (HebbianEndpointSecant.continuousAt_secant A (hinv x hx t ht) (hinv x hx t ht)).comp_continuousWithinAt
      (f := fun s => (φ x s,φ x s))
      ((hφ x hx t ht).continuousWithinAt.prodMk (hφ x hx t ht).continuousWithinAt)
  rwa [fundamental_terminal_unique hab hc hV hJ (hJa.trans hVa.symm)]

/-- A common family for the area upper bound and any pointwise Liouville
lower bound. No measurable selection of the paths is assumed. -/
theorem exists_variations (hab : a ≤ b)
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (scaledField A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2)) :
    ∃ J : State k n → ℝ → EndOp k n, ∀ x ∈ K, J x a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (J x)
        ((secant A (φ x t) (φ x t)).comp (J x t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J x b) K x := by
  classical
  have hex (x : State k n) (hx : x ∈ K) :=
    HebbianEndpointTimeDerivative.actual_endpoint_derivative A hab hjoint hinit hφ hinv hx
  refine ⟨fun x => if hx : x ∈ K then (hex x hx).choose else 0,?_⟩
  intro x hx
  simpa only [dif_pos hx] using (hex x hx).choose_spec

/-- Change of variables for any actual variational family on the original
Lebesgue coordinates, with no injectivity or Jacobian assumption on φ. -/
theorem actual_area (hab : a ≤ b) (hK : MeasurableSet K)
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (scaledField A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2))
    {J : State k n → ℝ → EndOp k n} (hJa : ∀ x ∈ K, J x a = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ x ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (J x)
      ((secant A (φ x t) (φ x t)).comp (J x t)) (Icc a b) t)
    {D : Set (State k n)} {r C : ℝ} (hr : 0 ≤ r) (himage : (fun y => φ y b) '' K ⊆ r • D)
    (hC : ∀ y ∈ D, (symOf y.2).det ≤ C) :
    ∫⁻ x in K, ENNReal.ofReal |(J x b).det| * ENNReal.ofReal (symOf (φ x b).2).det ∂volume ≤
      (ENNReal.ofReal C * volume D) * (ENNReal.ofReal r)^(finrank ℝ (State k n) + k) := by
  let := HebbianPhysicalPullback.official_volume_haar (k := k) (n := n)
  exact HebbianWeightedImage.weighted_image_bound volume hK
    (fun x hx => derivative_for_fundamental hab hjoint hinit hφ hinv hx (hJa x hx) (hJ x hx))
    (endpoint_injective hab hinit hφ hinv) hr himage (fun y => (symOf y.2).det) k hC
    (fun y _ => HebbianWeightedImage.feedback_density_smul r y)

/-- One finite constant, fixed before choosing either the time interval or the
solution family, bounds the weighted area whenever the normalized image is
bounded by a fixed radius. -/
theorem polynomial_area (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {a b r : ℝ} (_hab : a ≤ b) (_hr : 0 < r) {K : Set (State k n)} (_hK : MeasurableSet K)
      {φ : State k n → ℝ → State k n} (_hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
      (_hinit : ∀ y ∈ K, φ y a = y)
      (_hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (scaledField A (φ y t)) (Icc a b) t)
      (_hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2))
      {J : State k n → ℝ → EndOp k n} (_hJa : ∀ x ∈ K, J x a = ContinuousLinearMap.id ℝ _)
      (_hJ : ∀ x ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (J x)
        ((secant A (φ x t) (φ x t)).comp (J x t)) (Icc a b) t)
      (_hsize : ∀ x ∈ K, ‖φ x b‖ ≤ r * R),
      ∫⁻ x in K, ENNReal.ofReal |(J x b).det| * ENNReal.ofReal (symOf (φ x b).2).det ∂volume ≤
        C * (ENNReal.ofReal r)^(finrank ℝ (State k n) + k) := by
  let := HebbianPhysicalPullback.official_volume_haar (k := k) (n := n)
  let D := Metric.closedBall (0 : State k n) R
  have hc : Continuous (fun y : State k n => symOf y.2) := by
    apply continuous_matrix
    intro i j
    by_cases h : i ≤ j <;> simp only [symOf,Matrix.of_apply,h,reduceDIte] <;> fun_prop
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn hc.matrix_det.continuousOn
  refine ⟨ENNReal.ofReal M * volume D,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.measure_lt_top.ne,?_⟩
  intro a b r hab hr K hK φ hjoint hinit hφ hinv J hJa hJ hsize
  apply actual_area hab hK hjoint hinit hφ hinv hJa hJ hr.le (D := D)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨r⁻¹ • φ x b,?_,smul_inv_smul₀ hr.ne' _⟩
    change r⁻¹ • φ x b ∈ Metric.closedBall 0 R
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc r⁻¹ * ‖φ x b‖ ≤ r⁻¹ * (r * R) := mul_le_mul_of_nonneg_left (hsize x hx) (inv_nonneg.mpr hr.le)
         _ = R := by rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  · intro y hy
    exact (le_abs_self _).trans (hM y hy)

#print axioms linear_zero_of_terminal
#print axioms fundamental_terminal_unique
#print axioms endpoint_injective
#print axioms derivative_for_fundamental
#print axioms exists_variations
#print axioms actual_area
#print axioms polynomial_area

end HebbianEndpointActualArea
