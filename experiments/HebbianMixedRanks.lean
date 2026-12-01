import HebbianOrderedSplitting
import HebbianExcludeTotalCollapse
import ClaudeHebbianEndgame

namespace HebbianMixedRanks

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOrderedMinmax HebbianOrderedContinuity
open scoped Topology

/-- Every nonzero-weight failure of positive feedback persistence has a genuine
mixed rank, with one common lower bound and one common exponentially small envelope. -/
theorem mixed_rank_of_no_floor {k n : ℕ} (hk : 0 < k) {τ : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1/2) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hn : Matrix.of (W 0) ≠ 0) (hbad : ¬ClaudeHebbianEndgame.HasFloor M) :
    ∃ (r : ℕ) (a b : ℝ), 0 < r ∧ r < k ∧ 0 < a ∧ 0 < b ∧
      ∀ᶠ t in atTop, ∀ i : Fin k, (i.val < r → a ≤ physicalOrdered sol i t) ∧
        (r ≤ i.val → physicalOrdered sol i t ≤ b*Real.exp (-2*t)) := by
  obtain ⟨ℓ,hℓ,hAlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  obtain ⟨r,a,b,hr,ha,hb,hh⟩ := HebbianOrderedSplitting.physical_rank_split hτ hhalf hA sol hℓ hAlo
  refine ⟨r,a,b,?_,?_,ha,hb,hh⟩
  · by_contra! h
    have hzero : r = 0 := Nat.eq_zero_of_le_zero h
    have decay : Tendsto (fun t : ℝ => b*Real.exp (-2*t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))).const_mul b
    apply HebbianExcludeTotalCollapse.not_tendsto_top_zero hτ hhalf hk hA sol hn
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
    · exact Eventually.of_forall fun t => (ordered_pos (sol (max t 0) (le_max_right _ _)).1 _).le
    · exact hh.mono fun _ ht => (ht ⟨0,hk⟩).2 (by omega)
  · by_contra! h
    have hrk : r=k := le_antisymm hr h
    apply hbad
    obtain ⟨T,hT⟩ := eventually_atTop.mp hh
    refine ⟨a,ha,max 0 T,le_max_left _ _,fun t ht => ?_⟩
    have ht0 := (le_max_left 0 T).trans ht
    have hp := (sol t ht0).1
    let i : Fin k := ⟨k-1,by omega⟩
    have htop : HebbianOrderedMinmax.topSpace hp.isHermitian i = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [topSpace_finrank,Module.finrank_fin_fun]
      dsimp [i]
      omega
    have hf := (hT t ((le_max_right 0 T).trans ht) i).1 (by rw [hrk]; exact i.isLt)
    rw [physicalOrdered_of_nonneg sol i ht0] at hf
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hp.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)),fun v => ?_⟩
    have hv : v ∈ HebbianOrderedMinmax.topSpace hp.isHermitian i := by rw [htop]; trivial
    have hh' := (mul_le_mul_of_nonneg_right hf
      (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))).trans (topSpace_rayleigh _ _ hv)
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hh'

#print axioms mixed_rank_of_no_floor

end HebbianMixedRanks
