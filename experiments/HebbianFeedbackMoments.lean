import HebbianClusterTrace
import HebbianInteriorConclusion

namespace HebbianFeedbackMoments

open Matrix Set Filter HebbianPhysicalPath
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

/-- For arbitrary input spectrum, interior precompactness forces each
feedback power trace to converge over the full time trajectory. The limit
is a sum of k eigenvalues of the corresponding input power. -/
theorem interior_power_trace_limit {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (State k n)} (hK : IsCompact K) (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hstay : ∀ᶠ t in atTop, (W t,M t) ∈ K) (q : ℕ) :
    ∃ s : Fin k → Fin n, Tendsto (fun t => ((Matrix.of (M t)) ^ q).trace) atTop
      (𝓝 (∑ i, (hA.posSemidef.pow q).isHermitian.eigenvalues (s i))) := by
  let f (t : ℝ) : State k n := (W t,M t)
  let D := {z | MapClusterPt z atTop f}
  let g (z : State k n) := ((Matrix.of z.2)^q).trace
  have hcont : ContinuousOn f (Ici 0) := fun t ht =>
    (sol t ht).2.1.continuousWithinAt.prodMk (sol t ht).2.2.continuousWithinAt
  have hconn : IsConnected D := HebbianEquilibriumCluster.connected_physical_clusters hcont hK hstay
  have hAp := (hA.posSemidef.pow q).posDef_iff_isUnit.mpr (hA.isUnit.pow q)
  let vals (s : Fin k → Fin n) := ∑ i, hAp.isHermitian.eigenvalues (s i)
  have hval (z : State k n) (hz : z ∈ D) : g z ∈ range vals := by
    let N := Matrix.of z.2
    let F := N⁻¹ * Matrix.of z.1
    obtain ⟨hp,hw,hm⟩ := HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA
      sol hK hreg hstay hz
    have hF : F * Fᵀ = 1 := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hp hw hm
    have hFA : F * A = N * F := HebbianEquilibriumCluster.equilibrium_intertwines hp hw
    have hpow (j : ℕ) : F * A ^ j = N ^ j * F := by
      induction j with
      | zero => simp
      | succ j hj => rw [pow_succ,pow_succ,← Matrix.mul_assoc,hj,Matrix.mul_assoc,hFA,← Matrix.mul_assoc]
    have hNp := (hp.posSemidef.pow q).posDef_iff_isUnit.mpr (hp.isUnit.pow q)
    obtain ⟨s,hs⟩ := HebbianClusterTrace.equilibrium_trace_values hAp hNp hF (hpow q)
    exact ⟨s,hs.symm⟩
  have hg : Continuous g := by
    have hN : Continuous (fun z : State k n => Matrix.of z.2) := continuous_snd
    exact (hN.pow q).matrix_trace
  obtain ⟨b,hb⟩ := HebbianClusterTrace.constant_on_connected_clusters hconn hg.continuousOn
    (Set.finite_range vals) hval
  obtain ⟨z,hz⟩ := hconn.nonempty
  obtain ⟨s,hs⟩ := hval z hz
  refine ⟨s,?_⟩
  apply tendsto_def.mpr
  intro S hS
  have hatt := hK.tendsto_nhdsSet_of_mapClusterPt (s' := D) hstay (fun _ _ h => h)
  apply hatt.eventually (p := fun y => g y ∈ S)
  apply mem_nhdsSet_iff_forall.mpr
  intro y hy
  have he : g y = vals s := ((hb y hy).trans (hb z hz).symm).trans hs.symm
  exact hg.continuousAt.tendsto.eventually (he.symm ▸ hS)

end HebbianFeedbackMoments
