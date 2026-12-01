import HebbianCompactPointLimit
import HebbianPersistentInterior
import ClaudeHebbianEndgame

/-! The complete interior convergence contract appearing in the endgame
reduction. A positive tail floor is the only dynamical input beyond the
original solution equations. -/
namespace HebbianCertifiedInterior

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

theorem floor_to_compact {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hA : A.PosDef) (hτ : 0<τ) (hhalf : τ ≤ 1/2)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hf : ClaudeHebbianEndgame.HasFloor M) :
    ∃ K : Set (HebbianPhysicalPath.State k n), IsCompact K ∧
      (∀ x ∈ K, (Matrix.of x.2).PosDef) ∧ ∀ᶠ t in Filter.atTop,(W t,M t)∈K := by
  obtain ⟨ε,hε,T,hT,hf⟩ := hf
  apply HebbianPersistentInterior.compact_tail_of_floor hτ hhalf hε hA sol
  refine ⟨T,hT,?_⟩
  intro t ht v
  have h := (hf t ht).dotProduct_mulVec_nonneg v
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  have hsmall : 2*τ*ε*(1-Real.exp (-(t-T)/τ)) ≤ ε := by
    have hτ' : 2*τ ≤ 1 := by linarith
    have h₂ := mul_le_mul_of_nonneg_right hτ' hε.le
    nlinarith only [h₂,mul_nonneg (show 0 ≤ 2*τ*ε by positivity) (Real.exp_pos (-(t-T)/τ)).le]
  have hnorm : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact (mul_le_mul_of_nonneg_right hsmall hnorm).trans (sub_nonneg.mp h)

/-- The interior convergence proposition of the endgame reduction is proved
for every allowed parameter using only the standard Lean axioms. -/
theorem interior_convergence : ClaudeHebbianEndgame.InteriorConvergence := by
  intro n k hk hkn A hA _c _hgap τ hτ hhalf W M sol hf
  obtain ⟨K,hK,hp,hs⟩ := floor_to_compact hA hτ hhalf sol hf
  obtain ⟨z,hz,hpd,_,_⟩ := HebbianCompactPointLimit.compact_interior_point_limit
    (by omega : 0<k) (by omega : 0<n) hA hτ hhalf sol hK hp hs
  exact ⟨z.1,z.2,hz,hpd⟩

#print axioms floor_to_compact
#print axioms interior_convergence

end HebbianCertifiedInterior
