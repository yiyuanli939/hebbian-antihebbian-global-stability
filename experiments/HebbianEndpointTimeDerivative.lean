import HebbianEndpointSecant
import HebbianFlowSecant
import HebbianLinearFlowDependence
import HebbianLinearFlowExistence

/-! Actual endpoint-map derivative on an arbitrary initial-data set.
Only the nonlinear solution family and its joint continuity are supplied;
the linear fundamental paths and their continuity at terminal time are proved. -/
namespace HebbianEndpointTimeDerivative

open Set Filter
open scoped Topology
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (secant scaledField Mat)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)

section Uniformity
variable {X T Y : Type*} [TopologicalSpace X] [TopologicalSpace T] [PseudoMetricSpace Y]

/-- Joint continuity on a physical patch times a compact time set gives
uniform-in-time convergence as the initial point moves within that patch. -/
theorem uniform_at_compact_time {K : Set X} {I : Set T} {x : X} (hx : x ∈ K)
    (hI : IsCompact I) {B : X → T → Y} (hB : ContinuousOn B.uncurry (K ×ˢ I)) :
    TendstoUniformlyOn B (B x) (𝓝[K] x) I := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let d := fun p : X × T => dist (B x p.2) (B p.1 p.2)
  have href := ContinuousOn.uncurry_left x hx hB
  have hr : ContinuousOn (fun p : X × T => B x p.2) (K ×ˢ I) :=
    href.comp continuous_snd.continuousOn fun _p hp => hp.2
  have hd : ContinuousOn d (K ×ˢ I) :=
    continuous_dist.comp_continuousOn (hr.prodMk hB)
  obtain ⟨W, hW, he⟩ := continuousOn_iff'.mp hd (Iio ε) isOpen_Iio
  have hsub : ({x} : Set X) ×ˢ I ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have hy' : y=x := hy
    subst y
    have hm : (x,t) ∈ d ⁻¹' Iio ε ∩ (K ×ˢ I) := ⟨by simpa [d] using hε, hx, ht⟩
    exact (he ▸ hm).1
  obtain ⟨u,v,hu,_hv,hxu,hIv,huv⟩ := generalized_tube_lemma isCompact_singleton hI hW hsub
  have hux : u ∈ 𝓝[K] x := mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hxu (mem_singleton x)))
  filter_upwards [hux,self_mem_nhdsWithin] with y hy hyK
  intro t ht
  have hm : (y,t) ∈ W ∩ (K ×ˢ I) := ⟨huv ⟨hy,hIv ht⟩,hyK,ht⟩
  exact (he.symm ▸ hm).1

end Uniformity

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Jointly continuous exact two-point coefficients suffice for the actual
finite-time derivative. The base point x is fixed in the exact field identity. -/
theorem actual_derivative_of_joint_secants {a b : ℝ} (hab : a ≤ b) {K : Set E} {x : E}
    (hx : x ∈ K) {φ : E → ℝ → E} {F : E → E} {B : E → ℝ → E →L[ℝ] E}
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (F (φ y t)) (Icc a b) t)
    (hB : ContinuousOn B.uncurry (K ×ˢ Icc a b))
    (he : ∀ y ∈ K, ∀ t ∈ Ico a b, F (φ y t) - F (φ x t) = B y t (φ y t - φ x t)) :
    ∃ J : ℝ → E →L[ℝ] E, J a = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((B x t).comp (J t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  classical
  have hcont (y : E) (hy : y ∈ K) : ContinuousOn (B y) (Icc a b) :=
    ContinuousOn.uncurry_left y hy hB
  have hex (y : E) (hy : y ∈ K) := HebbianLinearFlowExistence.exists_fundamental hab (hcont y hy)
  let L (y : E) : ℝ → E →L[ℝ] E := if hy : y ∈ K then (hex y hy).choose else 0
  have hL (y : E) (hy : y ∈ K) : L y a = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (L y) ((B y t).comp (L y t)) (Icc a b) t := by
    simpa only [L,dif_pos hy] using (hex y hy).choose_spec
  have hclose : ContinuousWithinAt (fun y => L y b) K x := by
    apply HebbianLinearFlowDependence.fundamental_endpoint (A := B x) (B := B)
      hab (hcont x hx) (hL x hx).2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hL y hy).2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hL y hy).1.trans (hL x hx).1.symm
    · exact (uniform_at_compact_time hx isCompact_Icc hB).mono Ico_subset_Icc_self
  refine ⟨L x,(hL x hx).1,(hL x hx).2,?_⟩
  refine HebbianFlowSecant.derivative_of_lift hab hx hinit hφ (fun y hy => (hL y hy).2)
    (fun y hy => (hL y hy).1) ?_ he hclose
  intro y hy
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont y hy)
  exact ⟨C,fun t ht => hC t (Ico_subset_Icc_self ht)⟩

end General

/-- Terminal evaluation of the actual rescaled endpoint system in the official
independent-entry state has the variational derivative on every initial patch. -/
theorem actual_endpoint_derivative {k n : ℕ} (A : Mat n n) {a b : ℝ} (hab : a ≤ b)
    {K : Set (State k n)} {φ : State k n → ℝ → State k n}
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y)
      (scaledField A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2))
    {x : State k n} (hx : x ∈ K) :
    ∃ J : ℝ → State k n →L[ℝ] State k n, J a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((secant A (φ x t) (φ x t)).comp (J t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  let B := fun (y : State k n) (t : ℝ) => secant A (φ x t) (φ y t)
  have hbase := ContinuousOn.uncurry_left x hx hjoint
  have hpair : ContinuousOn (fun p : State k n × ℝ => (φ x p.2, φ p.1 p.2)) (K ×ˢ Icc a b) :=
    (hbase.comp continuous_snd.continuousOn fun _p hp => hp.2).prodMk hjoint
  have hc : ContinuousOn B.uncurry (K ×ˢ Icc a b) := by
    intro p hp
    exact (HebbianEndpointSecant.continuousAt_secant A (hinv x hx p.2 hp.2)
      (hinv p.1 hp.1 p.2 hp.2)).comp_continuousWithinAt
      (f := fun q : State k n × ℝ => (φ x q.2,φ q.1 q.2)) (hpair p hp)
  apply actual_derivative_of_joint_secants hab hx hinit hφ hc
  intro y hy t ht
  exact HebbianEndpointSecant.field_difference A
    (hinv x hx t (Ico_subset_Icc_self ht)) (hinv y hy t (Ico_subset_Icc_self ht))

#print axioms uniform_at_compact_time
#print axioms actual_derivative_of_joint_secants
#print axioms actual_endpoint_derivative

end HebbianEndpointTimeDerivative
