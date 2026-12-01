import HebbianPersistentInterior
import HebbianAsymptoticRest
import HebbianEquilibriumCluster

/-! Almost-everywhere asymptotic stationarity when one input eigenspace
has dimension at least k. The eigenspace may lie anywhere in the spectrum. -/

namespace HebbianEigenvolumeRest

open Matrix Set Filter MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

/-- Every solution from almost every official initial condition comes to
rest in velocity; every cluster filter is an orthonormal frame of an
invariant k-space. -/
theorem ae_asymptotic_rest {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {τ μ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hμ : 0 < μ)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A * E = μ • E) (hIso : Eᵀ * E = 1) :
    ∀ᵐ p : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = p.1 → Matrix.of (M 0) = symOf p.2 →
        (Tendsto (deriv W) atTop (𝓝 0) ∧ Tendsto (deriv M) atTop (𝓝 0)) ∧
          ∀ z : HebbianPhysicalPath.State k n, MapClusterPt z atTop (fun t => (W t,M t)) →
            let N := Matrix.of z.2
            let B := Matrix.of z.1
            let F := N⁻¹ * B
            let U := Submodule.span ℝ (Set.range fun i => F i)
            N.PosDef ∧ rhsW A B N = 0 ∧ rhsM τ A B N = 0 ∧ F * Fᵀ = 1 ∧
              Module.finrank ℝ U = k ∧ ∀ v ∈ U, Matrix.toLin' A v ∈ U := by
  filter_upwards [HebbianPersistentInterior.ae_eigenvolume_interior hτ hhalf hA hμ hE hIso]
    with p hp
  intro W M sol hW _
  obtain ⟨K,hK,hreg,ht⟩ := hp W M sol hW
  refine ⟨HebbianAsymptoticRest.derivatives_tendsto_zero hk hn hτ hhalf hA sol hK hreg ht, ?_⟩
  intro z hz
  obtain ⟨hm,hw,he⟩ := HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA
    sol hK hreg ht hz
  have horth := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hm hw he
  exact ⟨hm,hw,he,horth,HebbianEquilibriumCluster.rowSpan_finrank horth,
    HebbianEquilibriumCluster.rowSpan_invariant
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
      (Matrix.isHermitian_iff_isSymm.mp hm.isHermitian).eq
      (HebbianEquilibriumCluster.equilibrium_intertwines hm hw)⟩

end HebbianEigenvolumeRest
