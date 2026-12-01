import HebbianConditionalVariations
import HebbianConditionalIntegratedGain
import HebbianConditionalPersistence

/-! Unconditional growth of the conditional Jacobian on every physical
trajectory failing persistence, for the entire parameter range. -/
namespace HebbianConditionalPhysicalGain

open Matrix Set Filter
open HebbianPhysicalPullback (State state upper)
open HebbianEndpointSecant (Mat)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise

private theorem unpack_state {k n : ℕ} {τ : ℝ} {A : Mat n n}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    symOf (state W M t).2=Matrix.of (M t) := by
  ext i j
  by_cases hij : i ≤ j
  · simp [state,upper,symOf,hij]
  · simpa [state,upper,symOf,hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq i) j

theorem gain {k n : ℕ} (hk : 0 < k) (hkn : k < n) {τ : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1/2) {A : Mat n n} (hA : A.PosDef) : HebbianConditionalPersistence.Gain (k:=k) τ A := by
  obtain ⟨ℓ,hℓ,hq⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  have ha : (A-ℓ • 1).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hA.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
    intro v
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hq v
  intro W M sol hbad J hJ
  apply HebbianConditionalIntegratedGain.growth_of_windows hk hkn hℓ hτ hhalf hA sol hbad J
  intro m
  have hM (t : ℝ) (ht : t ∈ Icc 0 (m:ℝ)) : (symOf (state W M t).2).PosDef := by
    rw [unpack_state sol ht.1]
    exact (sol t ht.1).1
  obtain ⟨G,V,B,hinit,hcert⟩ := HebbianConditionalVariations.path_gram hτ hhalf hℓ.le
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) ha hM (hJ m).1 (hJ m).2
  apply HebbianConditionalIntegratedGain.finite_gain (Nat.cast_nonneg m) hℓ.le
    ((HebbianConditionalEscape.continuousOn_inverse_trace sol).mono Icc_subset_Ici_self) hinit
  intro t ht
  simpa only [unpack_state sol ht.1] using hcert t ht

end HebbianConditionalPhysicalGain
