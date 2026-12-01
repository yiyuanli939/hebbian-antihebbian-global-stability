import HebbianPhysicalHull
import HebbianCompactInduction
import HebbianSpectralLadder

/-! Every physical cluster point of an interior-precompact trajectory
is an equilibrium. Compactness is required only on a late tail. -/

namespace HebbianInteriorConclusion

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianPhysicalHull HebbianTranslationFlow
open scoped Topology

/-- All dimensions and all SPD input spectra are allowed. No eigengap
is needed to identify interior cluster points as equilibria. -/
theorem cluster_equilibrium {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {K : Set (State k n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (htail : ∀ᶠ t in atTop, (W t, M t) ∈ K)
    {z : State k n} (hz : MapClusterPt z atTop (fun t => (W t,M t))) :
    (Matrix.of z.2).PosDef ∧ rhsW A (Matrix.of z.1) (Matrix.of z.2) = 0 ∧
      rhsM τ A (Matrix.of z.1) (Matrix.of z.2) = 0 := by
  let Y := State k n
  let X := C(ℝ,Y)
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let φ := translation Y
  let p := forwardPath sol
  let w (g : X) := Matrix.of (g 0).1
  let m (g : X) := Matrix.of (g 0).2
  obtain ⟨K',hc,hp,hr⟩ := enlarge_tail sol hK hreg htail
  obtain ⟨L,hL,htrans⟩ := compact_translates sol hc hp hr
  obtain ⟨ladder⟩ := HebbianSpectralLadder.exists_ladder hn hA
  have hs : HebbianIteratedFreezing.SolOn φ (omegaLimit atTop φ {p}) τ A w m := by
    intro g hg
    have go := (complete_omega sol hc hp hr hg).2 0
    change IsSolution τ A (fun t => (g (0+t)).1) (fun t => (g (0+t)).2)
    simpa only [zero_add,add_zero] using go
  have hw : Continuous w := (continuous_eval_const (0:ℝ)).fst
  have hm : Continuous m := (continuous_eval_const (0:ℝ)).snd
  have h := HebbianCompactInduction.equilibria_on_omega φ p hL
    (Eventually.of_forall htrans) hk hn hτ hhalf ladder w m hw hm hs
  have hmemb : z ∈ (fun g : X => g 0) '' omegaLimit atTop φ {p} := by
    rw [show (fun g : X => g 0) '' omegaLimit atTop φ {p} = _ from
      physical_clusters sol hc hp hr]
    exact hz
  obtain ⟨g,hg,rfl⟩ := hmemb
  exact h g hg

end HebbianInteriorConclusion
