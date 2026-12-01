import HebbianCertifiedEndpoint
import HebbianRepeatedEigenvalue

namespace HebbianStrictResidual

open Matrix Set Filter MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability

/-- At the endpoint almost every initialization enters the open score region
at some integer time, for every official forward solution. -/
theorem endpoint_nonentry_null {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    volume (HebbianPersistenceEntry.nonentry (k:=k) (1/2) A) = 0 := by
  obtain ⟨Z,hZ,H⟩ := HebbianCertifiedEndpoint.endpoint_persistence hkn hA
  apply measure_mono_null _ hZ
  intro x hx
  by_contra hxZ
  obtain ⟨W,M,sol,hw,hm,hmiss⟩ := hx
  have hp : (symOf x.2).PosDef := hm ▸ (sol 0 le_rfl).1
  obtain ⟨m,hm'⟩ := (HebbianPersistenceEntry.floor_iff_integer_entry hk (hk.trans hkn)
    (by norm_num : (0:ℝ) < 1/2) le_rfl hA sol).mp (H x.1 x.2 hxZ hp W M sol hw hm)
  exact hmiss m hm'

/-- Exact remaining null-set problem after removing the endpoint and inputs
with a k-dimensional frame belonging to any one eigenvalue. -/
theorem main_iff_strict_small_eigenspace_nonentry :
    (type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main) ↔
    ∀ n k : ℕ, 1 ≤ k → k < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
      ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
      (∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) < k) →
      ∀ τ : ℝ, 0 < τ → τ < 1/2 → volume (HebbianPersistenceEntry.nonentry (k:=k) τ A) = 0 := by
  rw [HebbianRepeatedEigenvalue.main_iff_small_eigenspace_nonentry]
  constructor
  · intro h n k hk hkn A hA c hc hs τ hτ hhalf
    exact h n k hk hkn A hA c hc hs τ hτ hhalf.le
  · intro h n k hk hkn A hA c hc hs τ hτ hhalf
    rcases hhalf.lt_or_eq with hlt | rfl
    · exact h n k hk hkn A hA c hc hs τ hτ hlt
    · exact endpoint_nonentry_null hk hkn hA

end HebbianStrictResidual
