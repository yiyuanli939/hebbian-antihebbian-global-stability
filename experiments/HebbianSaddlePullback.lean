import HebbianPhysicalPullback
import HebbianContinuousTrapping

namespace HebbianSaddlePullback

open Matrix Set MeasureTheory HebbianPhysicalPullback OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology RealInnerProductSpace

variable {k n : ℕ} {C U : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace U] [BorelSpace U]

/-- A split derivative of the physical vector field in linear coordinates produces
a null trapping neighborhood in the original upper-triangular coordinates. -/
theorem local_physical_trap (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure C) (ν : Measure U) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    [NullSingletonClass ν] {p : State k n} (e : State k n ≃L[ℝ] C × U)
    {L : (C × U) →L[ℝ] (C × U)} (hd : HasStrictFDerivAt (fun z => e (field τ A (e.symm z))) L (e p))
    {b : ℝ} (hb : 0 < b) (hC : ∀ z, ⟪z.1,(L z).1⟫ ≤ 0)
    (hU : ∀ z, b*‖z.2‖^2 ≤ ⟪z.2,(L z).2⟫) :
    ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧ volume (trappedStates τ A S) = 0 := by
  let F (z : C × U) := e (field τ A (e.symm z))
  obtain ⟨R,hR,hnull⟩ := HebbianContinuousTrapping.local_trapped_null_of_split μ ν hd hb hC hU
  let V := Metric.ball (e p) R
  let S := e ⁻¹' V
  have hV := official_volume_haar (k := k) (n := n)
  have hsub : trappedStates τ A S ⊆ e ⁻¹' HebbianContinuousTrapping.trapped F V := by
    rintro x ⟨f,hx,hf⟩
    refine ⟨fun t => e (f t),congrArg e hx,?_⟩
    intro t ht
    have hh := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hf t ht).2
    refine ⟨(hf t ht).1,?_⟩
    change HasDerivWithinAt (fun s => e (f s)) (e (field τ A (e.symm (e (f t))))) (Ici 0) t
    rw [e.symm_apply_apply]
    exact hh
  refine ⟨S,Metric.isOpen_ball.preimage e.continuous,Metric.mem_ball_self hR,measure_mono_null hsub ?_⟩
  have hmap : Measure.IsAddHaarMeasure (Measure.map e (volume : Measure (State k n))) := e.isAddHaarMeasure_map _
  have h := (Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map e volume) (μ.prod ν)) hnull
  have he : MeasurableEmbedding (e : State k n → C × U) := e.toHomeomorph.measurableEmbedding
  exact (he.map_apply (volume : Measure (State k n)) (HebbianContinuousTrapping.trapped F V)).symm.trans h

/-- One exceptional set suffices for an entire family with a local split at each point. -/
theorem split_family_basin_null (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure C) (ν : Measure U) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    [NullSingletonClass ν] (P : Set (State k n))
    (hP : ∀ p ∈ P, ∃ (e : State k n ≃L[ℝ] C × U) (L : (C × U) →L[ℝ] (C × U)) (b : ℝ),
      0 < b ∧ HasStrictFDerivAt (fun z => e (field τ A (e.symm z))) L (e p) ∧
      (∀ z, ⟪z.1,(L z).1⟫ ≤ 0) ∧ (∀ z, b*‖z.2‖^2 ≤ ⟪z.2,(L z).2⟫)) :
    ∃ Z : Set (State k n), volume Z = 0 ∧ ∀ x ∉ Z,
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → Matrix.of (M 0) = symOf x.2 →
        ∀ p ∈ P, ¬ Filter.Tendsto (state W M) Filter.atTop (𝓝 p) := by
  apply null_local_traps_exclude_limits τ A P
  intro p hp
  obtain ⟨e,L,b,hb,hd,hC,hU⟩ := hP p hp
  exact local_physical_trap τ A μ ν e hd hb hC hU

end HebbianSaddlePullback
