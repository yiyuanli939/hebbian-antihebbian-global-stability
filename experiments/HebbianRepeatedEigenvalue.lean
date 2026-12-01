import HebbianPersistenceEntry
import HebbianEigenspaceFrame

namespace HebbianRepeatedEigenvalue

open Matrix Set Filter MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

/-- The official principal convergence conclusion if any input eigenspace has
dimension at least k, including eigenspaces below the principal cutoff. -/
theorem official_of_multiplicity {n k : ℕ} (hk : 0 < k) (hn : k < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {c : ℝ}
    (hdim : Module.finrank ℝ (topSpace A c) = k)
    (hmult : ∃ μ : ℝ, k ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ))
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
  obtain ⟨μ,hm⟩ := hmult
  obtain ⟨E,hE,hIso⟩ := HebbianEigenspaceFrame.of_multiplicity hm
  have hμ := HebbianEigenspaceFrame.positive_of_multiplicity hA (hk.trans_le hm)
  exact HebbianCertifiedSaddles.official_eigenframe hk hn A hA c hdim hμ hE hIso τ hτ hhalf

/-- Only inputs all of whose eigenspaces have dimension strictly below k
remain in the outer-measure problem. -/
theorem main_iff_small_eigenspace_nonentry :
    (type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main) ↔
    ∀ n k : ℕ, 1 ≤ k → k < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
      ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
      (∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) < k) →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → volume (HebbianPersistenceEntry.nonentry (k:=k) τ A) = 0 := by
  constructor
  · intro h n k hk hkn A hA c hc _
    exact HebbianPersistenceEntry.main_iff_null_nonentry.mp h n k hk hkn A hA c hc
  · intro h
    apply HebbianPersistenceEntry.main_iff_null_nonentry.mpr
    intro n k hk hkn A hA c hc τ hτ hhalf
    by_cases hsmall : ∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) < k
    · exact h n k hk hkn A hA c hc hsmall τ hτ hhalf
    · obtain ⟨μ,hnlt⟩ := not_forall.mp hsmall
      have hm := le_of_not_gt hnlt
      obtain ⟨E,hE,hIso⟩ := HebbianEigenspaceFrame.of_multiplicity hm
      have hμ := HebbianEigenspaceFrame.positive_of_multiplicity hA (lt_of_lt_of_le hk hm)
      have ha := HebbianEigenvolumePointLimit.ae_point_equilibrium hk (lt_trans hk hkn)
        hτ hhalf hA hμ hE hIso
      rw [ae_iff] at ha
      apply measure_mono_null _ ha
      rintro x ⟨W,M,sol,hw,_,hmiss⟩ hx
      obtain ⟨z,hlim,hp,hw',hm',_,_⟩ := hx W M sol hw
      obtain ⟨m,hentry⟩ := HebbianPersistenceEntry.integer_entry_of_limit hτ hhalf hlim hp hw' hm'
      exact hmiss m hentry

#print axioms main_iff_small_eigenspace_nonentry
#print axioms official_of_multiplicity

end HebbianRepeatedEigenvalue
