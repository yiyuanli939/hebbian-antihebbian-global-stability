import HebbianOrderedContinuity

/-! Every ordered feedback eigenvalue along an official solution either stays
uniformly positive or decays at least as fast as exp(-2t). The persistent
indices form an initial segment, with one common threshold and decay constant. -/

namespace HebbianOrderedSplitting

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOrderedMinmax HebbianOrderedBarrier HebbianOrderedContinuity
open scoped Topology

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem gate_penalty {K τ t m : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (hm : 0 < m)
    (hgate : Real.sqrt ((K+1)/τ)*Real.exp (-2*t) ≤ m) :
    Real.exp (-4*t)*K*m⁻¹^2 ≤ τ := by
  have hk : 0 ≤ (K+1)/τ := by positivity
  have hg := (sq_le_sq₀ (by positivity) hm.le).2 hgate
  rw [mul_pow, Real.sq_sqrt hk, pow_two (Real.exp _), ← Real.exp_add] at hg
  rw [show -2*t + -2*t = -4*t by ring] at hg
  rw [div_mul_eq_mul_div, div_le_iff₀ hτ] at hg
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hm)]
  nlinarith [Real.exp_pos (-4*t)]

/-- The ordered alternatives hold simultaneously with the same decay coefficient. -/
theorem all_ordered_dichotomy (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ b > 0, ∀ i : Fin k,
      (∃ a > 0, ∀ᶠ t in atTop, a ≤ physicalOrdered sol i t) ∨
      (∀ᶠ t in atTop, physicalOrdered sol i t ≤ b*Real.exp (-2*t)) := by
  obtain ⟨K,hK,hinit⟩ := HebbianEigenvolumePersistence.defect_initial_lower sol hτ
  let b := Real.sqrt ((K+1)/τ)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  refine ⟨b,hb,fun i => floor_or_small (κ:=τ*ℓ) hb (mul_pos hτ hℓ)
    (continuous_physicalOrdered sol i).continuousOn ?_⟩
  intro t ht hgate hgap
  let Y := Matrix.of (M t)
  have hp : Y.PosDef := (sol t ht).1
  let m := ordered hp.isHermitian i
  have hm : 0 < m := ordered_pos hp i
  have hv : physicalOrdered sol i t = m := physicalOrdered_of_nonneg sol i ht
  rw [hv] at hgate hgap
  have hpen := gate_penalty hK hτ hm hgate
  let V := HebbianOrderedMinmax.topSpace hp.isHermitian i
  have hQ (v : Fin k → ℝ) (hvm : v ∈ V) :
      τ*ℓ*(v ⬝ᵥ v) ≤ v ⬝ᵥ (HebbianEndpointComparison.feedbackDrive A (Matrix.of (W t)) Y *ᵥ v) := by
    have h := physical_drive_lower hτ hhalf hA hℓ.le hAlo sol hinit ht v
    let w := Y⁻¹ *ᵥ v
    change ℓ*(2*τ*(v ⬝ᵥ v)-(Real.exp (-4*t)*K)*(w ⬝ᵥ w)) ≤ _ at h
    have hwi : w ⬝ᵥ w ≤ m⁻¹^2*(v ⬝ᵥ v) := topSpace_inverse_sq hp i hvm
    have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    have hcost : Real.exp (-4*t)*K*(w ⬝ᵥ w) ≤ τ*(v ⬝ᵥ v) :=
      (mul_le_mul_of_nonneg_left hwi (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpen hn)
    apply le_trans _ h
    nlinarith [mul_le_mul_of_nonneg_left hcost hℓ.le]
  have hright := subspace_right_contact hτ hgap sol ht V (fun _ he => topSpace_rayleigh _ _ he) hQ
  filter_upwards [hright,self_mem_nhdsWithin] with s hs hts
  rw [hv,physicalOrdered_of_nonneg sol i (ht.trans hts.le)]
  exact le_ordered_of_subspace _ i V (by rw [show Module.finrank ℝ V=i.val+1 from topSpace_finrank _ _]; omega) hs

private theorem initial_segment (f : Fin k → ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (horder : ∀ t, Antitone (fun i => f i t))
    (h : ∀ i, (∃ a > 0, ∀ᶠ t in atTop, a ≤ f i t) ∨
      (∀ᶠ t in atTop, f i t ≤ b*Real.exp (-2*t))) :
    ∃ (r : ℕ) (a : ℝ), r ≤ k ∧ 0 < a ∧
      ∀ᶠ t in atTop, ∀ i : Fin k,
        (i.val < r → a ≤ f i t) ∧ (r ≤ i.val → f i t ≤ b*Real.exp (-2*t)) := by
  classical
  let P (i : Fin k) := ∃ a > 0, ∀ᶠ t in atTop, a ≤ f i t
  let S := Finset.univ.filter P
  have hS (i : Fin k) : i ∈ S ↔ P i := by simp [S]
  have small : ∀ᶠ t in atTop, ∀ i, ¬P i → f i t ≤ b*Real.exp (-2*t) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : P i
    · exact Filter.Eventually.of_forall fun _ hh => (hh hi).elim
    · exact ((h i).resolve_left hi).mono fun _ ht _ => ht
  by_cases hne : S.Nonempty
  · let j := S.max' hne
    obtain ⟨a,ha,hf⟩ := (hS j).1 (Finset.max'_mem S hne)
    refine ⟨j.val+1,a,by omega,ha,?_⟩
    filter_upwards [small,hf] with t ht hft
    intro i
    refine ⟨fun hi => hft.trans (horder t (show i ≤ j by exact Nat.le_of_lt_succ hi)), fun hi => ht i ?_⟩
    intro hiP
    have hij : i ≤ j := Finset.le_max' S i ((hS i).2 hiP)
    exact (not_lt_of_ge hij) (show j < i from hi)
  · refine ⟨0,b,Nat.zero_le _,hb,?_⟩
    filter_upwards [small] with t ht i
    exact ⟨fun hi => (Nat.not_lt_zero _ hi).elim, fun _ => ht i fun hi => hne ⟨i,(hS i).2 hi⟩⟩

/-- On a common tail the first r eigenvalues have a positive lower bound and
all the other eigenvalues have the same explicit exponential upper envelope. -/
theorem physical_rank_split (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ (r : ℕ) (a b : ℝ), r ≤ k ∧ 0 < a ∧ 0 < b ∧
      ∀ᶠ t in atTop, ∀ i : Fin k, (i.val < r → a ≤ physicalOrdered sol i t) ∧
        (r ≤ i.val → physicalOrdered sol i t ≤ b*Real.exp (-2*t)) := by
  obtain ⟨b,hb,hh⟩ := all_ordered_dichotomy hτ hhalf hA sol hℓ hAlo
  obtain ⟨r,a,hr,ha,hh'⟩ := initial_segment (physicalOrdered sol) hb
    (fun t => ordered_antitone _) hh
  exact ⟨r,a,b,hr,ha,hb,hh'⟩

#print axioms all_ordered_dichotomy
#print axioms physical_rank_split

end HebbianOrderedSplitting
