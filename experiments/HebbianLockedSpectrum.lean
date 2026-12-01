import HebbianClusterTrace
import HebbianInteriorConclusion

namespace HebbianLockedSpectrum

open Matrix Set Filter HebbianPhysicalPath OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Polynomial

/-- The characteristic polynomial, including every multiplicity, is common to
all cluster feedback matrices of an arbitrary interior-precompact trajectory. -/
theorem cluster_charpoly_eq {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (State k n)} (hK : IsCompact K) (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hstay : ∀ᶠ t in atTop, (W t,M t) ∈ K) {v w : State k n}
    (hv : MapClusterPt v atTop (fun t => (W t,M t))) (hw : MapClusterPt w atTop (fun t => (W t,M t))) :
    (Matrix.of v.2).charpoly = (Matrix.of w.2).charpoly := by
  let f (t : ℝ) : State k n := (W t,M t)
  let D := {z | MapClusterPt z atTop f}
  have hcont : ContinuousOn f (Ici 0) := fun t ht =>
    (sol t ht).2.1.continuousWithinAt.prodMk (sol t ht).2.2.continuousWithinAt
  have hconn : IsConnected D := HebbianEquilibriumCluster.connected_physical_clusters hcont hK hstay
  apply Polynomial.funext
  intro r
  let g (z : State k n) := (Matrix.of z.2).charpoly.eval r
  let vals (s : Fin k → Fin n) := ∏ i, (r-hA.isHermitian.eigenvalues (s i))
  have hg : Continuous g := by
    simp only [g,Matrix.eval_charpoly]
    exact (continuous_const.sub (continuous_snd : Continuous (fun z : State k n => Matrix.of z.2))).matrix_det
  have hval (z : State k n) (hz : z ∈ D) : g z ∈ range vals := by
    obtain ⟨hp,hw,hm⟩ := HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA sol hK hreg hstay hz
    obtain ⟨s,hs⟩ := HebbianClusterTrace.equilibrium_eigenvalues hA hp
      (OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hp hw hm)
      (HebbianEquilibriumCluster.equilibrium_intertwines hp hw)
    refine ⟨s,?_⟩
    simp [vals,g,hp.isHermitian.charpoly_eq,Polynomial.eval_prod,hs]
  obtain ⟨b,hb⟩ := HebbianClusterTrace.constant_on_connected_clusters hconn hg.continuousOn
    (Set.finite_range vals) hval
  exact (hb v hv).trans (hb w hw).symm

end HebbianLockedSpectrum
