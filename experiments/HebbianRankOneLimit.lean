import HebbianRankOneCore
import HebbianTopEigenframe

namespace HebbianRankOneLimit

open Matrix Set Filter MeasureTheory HebbianPhysicalPath
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

/-- Official point-convergence conclusion specialized to k=1, with precisely
its one-dimensional principal-space hypothesis and the official null coordinates. -/
theorem official_rank_one (n : ℕ) (hn : 1 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : ℝ) (hdim : Module.finrank ℝ (topSpace A c) = 1)
    (τ : ℝ) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) :
    ∃ Z : Set ((Fin 1 → Fin n → ℝ) × (UT 1 → ℝ)), volume Z = 0 ∧
      ∀ (W₀ : Fin 1 → Fin n → ℝ) (u : UT 1 → ℝ), (W₀,u) ∉ Z → (symOf u).PosDef →
      ∀ (W : ℝ → Fin 1 → Fin n → ℝ) (M : ℝ → Fin 1 → Fin 1 → ℝ),
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin 1 → Fin n → ℝ, ∃ Mst : Fin 1 → Fin 1 → ℝ,
          Tendsto (fun t => (W t,M t)) atTop (𝓝 (Wst,Mst)) ∧
          (Matrix.of Mst).PosDef ∧ rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) = topSpace A c := by
  classical
  have hn' : 0 < n := by omega
  obtain ⟨μ,E,hμ,hc,hcap,hE,hIso⟩ := HebbianTopEigenframe.exists_leading_frame hn' hA hdim
  have ha := ae_rank_one_limit hn' hτ hhalf hA hμ hc hcap hdim hE hIso
  rw [ae_iff] at ha
  refine ⟨_,ha,?_⟩
  intro W₀ u hx _ W M sol hW _
  obtain ⟨z,hlim,_,hp,hw,hm,hOrth,hSpan⟩ := (not_not.mp hx) W M sol hW
  exact ⟨z.1,z.2,hlim,hp,hw,hm,hOrth,hSpan⟩

end HebbianRankOneLimit
