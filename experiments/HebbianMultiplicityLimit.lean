import HebbianEigenvolumePointLimit
import HebbianEigenspaceFrame

namespace HebbianMultiplicityLimit

open Matrix Set Filter MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

/-- The official conclusion whenever a single eigenvalue above c has geometric
multiplicity at least k. The initial-data null set is uniform over solutions. -/
theorem official_flat_top {n k : ℕ} (hk : 0 < k) (hn : k < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {c : ℝ}
    (hdim : Module.finrank ℝ (topSpace A c) = k)
    (hflat : ∃ μ > c, k ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ))
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) :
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
  obtain ⟨μ,hc,hm⟩ := hflat
  obtain ⟨E,hE,hIso⟩ := HebbianEigenspaceFrame.of_multiplicity hm
  obtain ⟨hμ,hcap⟩ := HebbianEigenspaceFrame.flat_top_cap hA hc hk hdim hm
  exact HebbianEigenvolumePointLimit.official_flat_principal hk hn hA hdim hμ hc hcap hE hIso hτ hhalf

#print axioms official_flat_top

end HebbianMultiplicityLimit
