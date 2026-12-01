import HebbianCompactPointLimit
import HebbianFlatPrincipalClusters

/-! Point convergence in the original Lebesgue coordinates for every input
with an eigenspace of dimension at least k. A flat principal spectrum also
identifies the limiting frame as principal in all output dimensions. -/
namespace HebbianEigenvolumePointLimit

open Matrix Set Filter MeasureTheory HebbianPhysicalPath
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

variable {k n : ℕ} {τ μ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {E : Matrix (Fin n) (Fin k) ℝ}

/-- The eigenvalue furnishing k independent eigenvectors may be anywhere in
A's spectrum. The output frame limit is orthonormal and A-invariant. -/
theorem ae_point_equilibrium (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (hμ : 0 < μ) (hE : A*E = μ • E) (hIso : Eᵀ*E = 1) :
    ∀ᵐ x : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → ∃ z : State k n,
          Tendsto (fun t => (W t,M t)) atTop (𝓝 z) ∧
          let N := Matrix.of z.2
          let B := Matrix.of z.1
          let F := N⁻¹ * B
          N.PosDef ∧ rhsW A B N = 0 ∧ rhsM τ A B N = 0 ∧ F*Fᵀ=1 ∧ F*A=N*F := by
  filter_upwards [HebbianPersistentInterior.ae_eigenvolume_interior hτ hhalf hA hμ hE hIso] with x hx
  intro W M sol hw
  obtain ⟨K,hK,hreg,hstay⟩ := hx W M sol hw
  obtain ⟨z,hlim,hp,hr,hm⟩ := HebbianCompactPointLimit.compact_interior_point_limit
    hk hn hA hτ hhalf sol hK hreg hstay
  exact ⟨z,hlim,hp,hr,hm,OMA.HebbianLemmas.eq_filter_orthonormal τ hτ.ne' _ _ _ hp hr hm,
    HebbianEquilibriumCluster.equilibrium_intertwines hp hr⟩

/-- Full official single-point principal conclusion for a maximum eigenvalue
with a k-frame above the outer gap. The exceptional set precedes every choice
of solution and is measured in the official upper-entry coordinates. -/
theorem official_flat_principal (hk : 0 < k) (hn : k < n) (hA : A.PosDef)
    (hdim : Module.finrank ℝ (topSpace A c) = k)
    (hμ : 0 < μ) (hc : c < μ) (hcap : (μ • 1-A).PosSemidef)
    (hE : A * E = μ • E) (hIso : Eᵀ*E=1) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) :
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ (W₀ : Fin k → Fin n → ℝ) (u : UT k → ℝ), (W₀,u) ∉ Z → (symOf u).PosDef →
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t,M t)) atTop (𝓝 (Wst,Mst)) ∧
          (Matrix.of Mst).PosDef ∧ rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) = topSpace A c := by
  classical
  have ht := (ae_point_equilibrium hk (hk.trans hn) hτ hhalf hA hμ hE hIso).and
    (HebbianFlatPrincipalClusters.ae_feedback_and_principal_clusters hk (hk.trans hn) hτ hhalf
      hA hμ hc hcap hdim hE hIso)
  rw [ae_iff] at ht
  refine ⟨_,ht,?_⟩
  intro W₀ u hx _ W M sol hw _
  obtain ⟨hpoint,hcluster⟩ := not_not.mp hx
  obtain ⟨z,hlim,_⟩ := hpoint W M sol hw
  have hz : MapClusterPt z atTop (fun t => (W t,M t)) := hlim.mapClusterPt
  obtain ⟨_,hp,hr,hm,ho,hspan⟩ := (hcluster W M sol hw).2 z hz
  exact ⟨z.1,z.2,hlim,hp,hr,hm,ho,hspan⟩

end HebbianEigenvolumePointLimit
