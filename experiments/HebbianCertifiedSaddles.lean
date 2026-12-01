import HebbianPhysicalSaddleCriterion
import HebbianUnstableNull
import HebbianCertifiedInterior
import HebbianEigenvolumePointLimit

/-! All-dimensional saddle selection in the official physical coordinates. -/
namespace HebbianCertifiedSaddles

open Matrix Set Filter MeasureTheory HebbianPhysicalPullback
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

/-- In every allowed dimension, the basin of a positive nonprincipal limit
has measure zero in the independent physical initialization coordinates. -/
theorem saddle_avoidance : ClaudeHebbianEndgame.SaddleAvoidance := by
  apply HebbianPhysicalSaddleCriterion.saddle_of_mode_trapping
  intro k n τ A p d γ hd he hγ hLe
  let : Measure.IsAddHaarMeasure (volume : Measure (State k n)) := official_volume_haar
  exact HebbianUnstableNull.trapped_ball_null volume hd d he hγ hLe

/-- The sole remaining general obligation of the original target is eventual
uniform positivity of feedback outside one null set of original initial data. -/
theorem main_of_persistence (hp : ClaudeHebbianEndgame.Persistence) :
    type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  ClaudeHebbianEndgame.main_of_parts hp HebbianCertifiedInterior.interior_convergence saddle_avoidance

/-- Single-point principal convergence, including nonflat leading spectra,
whenever any eigenspace of A contains k independent eigenvectors. -/
theorem official_eigenframe {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (c : ℝ)
    (hdim : Module.finrank ℝ (topSpace A c) = k) {μ : ℝ} (hμ : 0 < μ)
    {E : Matrix (Fin n) (Fin k) ℝ} (hE : A*E = μ • E) (hIso : Eᵀ*E=1)
    (τ : ℝ) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) :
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
  have hp := HebbianEigenvolumePointLimit.ae_point_equilibrium (by omega : 0<k)
    (by omega : 0<n) hτ hhalf hA hμ hE hIso
  obtain ⟨Z,hZ,hgap⟩ := saddle_avoidance n k hk hkn A hA c hdim τ hτ hhalf
  rw [ae_iff] at hp
  refine ⟨_ ∪ Z,measure_union_null hp hZ,?_⟩
  intro W₀ u hx hpd W M sol hw hm
  obtain ⟨z,hlim,hN,hr,hs,ho,_⟩ := (not_not.mp (fun hn => hx (Or.inl hn))) W M sol hw
  have hg := hgap W₀ u (fun hz => hx (Or.inr hz)) hpd W M sol hw hm z.1 z.2 hlim hN
  obtain ⟨_,_,_,hspan⟩ := ClaudeHebbianEndgame.endgame hτ hA.isHermitian hdim sol hlim hN hg
  exact ⟨z.1,z.2,hlim,hN,hr,hs,ho,hspan⟩

end HebbianCertifiedSaddles
