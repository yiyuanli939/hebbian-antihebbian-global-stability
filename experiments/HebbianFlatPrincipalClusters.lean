import HebbianFlatLimitSelection
import HebbianClusterTrace
import HebbianTraceVisit
import HebbianPersistentInterior
import HebbianInteriorConclusion

namespace HebbianFlatPrincipalClusters

open Matrix Set Filter MeasureTheory HebbianPhysicalPath HebbianFlatLimitSelection
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

/-- With a flat principal level of multiplicity k, the physical feedback
converges to the scalar principal eigenvalue, and *every* cluster filter is
a principal orthonormal frame. The statement requires no point-convergence
hypothesis and includes the endpoint timescale. -/
theorem ae_feedback_and_principal_clusters {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {τ μ c : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hμ : 0 < μ) (hc : c < μ) (hcap : (μ • 1-A).PosSemidef)
    (hdim : Module.finrank ℝ (topSpace A c) = k)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A * E = μ • E) (hIso : Eᵀ * E = 1) :
    ∀ᵐ x : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 →
        Tendsto (fun t => Matrix.of (M t)) atTop (𝓝 (μ • 1)) ∧
        ∀ z : State k n, MapClusterPt z atTop (fun t => (W t,M t)) →
          let N := Matrix.of z.2
          let B := Matrix.of z.1
          let F := N⁻¹ * B
          N = μ • 1 ∧ N.PosDef ∧ rhsW A B N = 0 ∧ rhsM τ A B N = 0 ∧ F * Fᵀ = 1 ∧
            Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  filter_upwards [HebbianPersistentInterior.ae_eigenvolume_interior hτ hhalf hA hμ hE hIso,
    HebbianEigenvolumePersistence.ae_initial_minor hIso] with x hcompact hminor
  intro W M sol hW
  obtain ⟨K,hK,hreg,hstay⟩ := hcompact W M sol hW
  let f (t : ℝ) : State k n := (W t,M t)
  let D := {z | MapClusterPt z atTop f}
  let g (z : State k n) := (Matrix.of z.2).trace
  have hcont : ContinuousOn f (Ici 0) := fun t ht =>
    (sol t ht).2.1.continuousWithinAt.prodMk (sol t ht).2.2.continuousWithinAt
  have hconn : IsConnected D := HebbianEquilibriumCluster.connected_physical_clusters hcont hK hstay
  have hstat (z : State k n) (hz : z ∈ D) :=
    HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA sol hK hreg hstay hz
  let vals (s : Fin k → Fin n) := ∑ i, hA.isHermitian.eigenvalues (s i)
  have hval (z : State k n) (hz : z ∈ D) : g z ∈ range vals := by
    obtain ⟨hp,hw,hm⟩ := hstat z hz
    have hF := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hp hw hm
    obtain ⟨s,hs⟩ := HebbianClusterTrace.equilibrium_trace_values hA hp hF
      (HebbianEquilibriumCluster.equilibrium_intertwines hp hw)
    exact ⟨s,hs.symm⟩
  have hg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨b,hb⟩ := HebbianClusterTrace.constant_on_connected_clusters hconn hg.continuousOn
    (Set.finite_range vals) hval
  obtain ⟨p,hp,ht⟩ := HebbianTraceVisit.exists_cluster_trace_le sol hμ.le hE
    (by simpa [HebbianEigenvolume.vol,hW] using hminor) hK hreg hstay
  obtain ⟨hpN,hpw,hpm⟩ := hstat p hp
  have he := inverse_trace_rigidity hpN (equilibrium_feedback_cap hτ.ne' hpN hcap hpw hpm) ht
  have hscalar (z : State k n) (hz : z ∈ D) : Matrix.of z.2 = μ • 1 := by
    obtain ⟨hN,hw,hm⟩ := hstat z hz
    have hpos := equilibrium_feedback_cap hτ.ne' hN hcap hw hm
    have hsame := (hb z hz).trans (hb p hp).symm
    change (Matrix.of z.2).trace = (Matrix.of p.2).trace at hsame
    rw [he] at hsame
    apply Eq.symm
    apply sub_eq_zero.mp
    apply hpos.trace_eq_zero_iff.mp
    rw [Matrix.trace_sub,hsame,sub_self]
  refine ⟨?_,?_⟩
  · apply tendsto_def.mpr
    intro S hS
    have hatt := hK.tendsto_nhdsSet_of_mapClusterPt (s' := D) hstay (fun _ _ h => h)
    apply hatt.eventually (p := fun z => Matrix.of z.2 ∈ S)
    apply mem_nhdsSet_iff_forall.mpr
    intro z hz
    have ht' : Tendsto (fun y : State k n => Matrix.of y.2) (𝓝 z) (𝓝 (Matrix.of z.2)) :=
      continuous_snd.continuousAt.tendsto
    rw [hscalar z hz] at ht'
    exact ht'.eventually hS
  · intro z hz
    obtain ⟨hN,hw,hm⟩ := hstat z hz
    have hs := hscalar z hz
    exact ⟨hs,hN,hw,hm,OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hN hw hm,
      principal_of_scalar_feedback hτ.ne' hA hc hdim hN hs hw hm⟩

end HebbianFlatPrincipalClusters
