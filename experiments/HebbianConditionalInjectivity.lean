import HebbianConditionalTangent

namespace HebbianConditionalInjectivity
open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State field upper)
open HebbianEndpointSecant (Mat)
open HebbianConditionalEnergy HebbianConditionalTangent
variable {k n : ℕ}

private theorem rhsM_sym (τ : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (W : Mat k n) {M : Mat k k} (hM : M.PosDef) : (rhsM τ A W M).IsSymm := by
  change _ᵀ = _
  simp only [rhsM,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_transpose,(Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq,
    (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,hA.eq,Matrix.mul_assoc]

theorem within_packed {τ : ℝ} {A : Mat n n} (hA : A.IsSymm)
    {φ : ℝ → State k n} {t : ℝ} {I : Set ℝ} (hp : (feedback (φ t)).PosDef)
    (hd : HasDerivWithinAt φ (field τ A (φ t)) I t) :
    HebbianConditionalSlice.withinAt τ A (fun u => (φ u).1)
      (fun u => Matrix.of.symm (feedback (φ u))) I t := by
  refine ⟨hp,hd.fst,?_⟩
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have h := (entries hd).2 i j
  let R := rhsM τ A (weights (φ t)) (feedback (φ t))
  have hs := rhsM_sym τ hA (weights (φ t)) hp
  change HasDerivWithinAt _ (symOf (upper R) i j) I t at h
  have hu : symOf (upper R)=R := by
    ext a b
    by_cases hab : a ≤ b
    · simp [symOf,upper,hab]
    · simp only [symOf,Matrix.of_apply,upper,hab,reduceDIte]
      exact hs.apply a b
  rw [hu] at h
  exact h

private theorem pair_eq_zero {X : Mat k n} (h : pair X X ≤ 0) : X=0 := by
  have hz := le_antisymm h (pair_self_nonneg X)
  rw [pair_eq_sum] at hz
  ext i j
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    fun j _ => mul_self_nonneg (X i j))).mp hz i (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (X i j))).mp hr j
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp he

/-- The finite-time map retaining initial feedback is injective on any genuine
physical patch, even if only the finite horizon is specified. -/
theorem retained_injective {τ T : ℝ} {A : Mat n n} (hτ : 0 < τ)
    (hh : τ ≤ 1/2) (hA : A.PosDef) (ht : 0 ≤ T) {K : Set (State k n)}
    (φ : State k n → ℝ → State k n) (hinit : ∀ x ∈ K, φ x 0=x)
    (hφ : ∀ x ∈ K, ∀ t ∈ Icc 0 T, (feedback (φ x t)).PosDef ∧
      HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) :
    InjOn (fun x => ((φ x T).1,x.2)) K := by
  intro x hx y hy he
  have hw := Prod.mk.inj he |>.1
  have hm := Prod.mk.inj he |>.2
  let f (u : ℝ) := Real.exp (4*u)*energy τ
    (weights (φ x u)-weights (φ y u)) (feedback (φ x u)-feedback (φ y u))
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : ∃ b : ℝ, 0 ≤ b ∧ HasDerivWithinAt f b (Icc 0 T) u := by
    have hs := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    exact HebbianConditionalSlice.weighted_energy_rate_at hτ hh hA
      (within_packed hs (hφ y hy u hu).1 (hφ y hy u hu).2)
      (within_packed hs (hφ x hx u hu).1 (hφ x hx u hu).2)
  have hmon : MonotoneOn f (Icc 0 T) := by
    let g (t : ℝ) := if hu : t ∈ Icc 0 T then (hd t hu).choose else 0
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t h => (hd t h).choose_spec.2.continuousWithinAt)
    · intro t h
      simpa only [g,dif_pos (interior_subset h)] using
        (hd t (interior_subset h)).choose_spec.2.mono interior_subset
    · intro t h
      simpa only [g,dif_pos (interior_subset h)] using (hd t (interior_subset h)).choose_spec.1
  have h0 : f 0 = pair (weights x-weights y) (weights x-weights y) := by
    simp [f,energy,hinit x hx,hinit y hy,feedback,hm,pair]
  have hT : f T ≤ 0 := by
    have hW : weights (φ x T)=weights (φ y T) := congrArg Matrix.of hw
    have hn := pair_self_nonneg (feedback (φ x T)-feedback (φ y T))
    simp only [f,energy,hW,sub_self,show pair (0 : Mat k n) 0 = 0 by simp [pair],zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr (mul_nonneg hτ.le hn))
  have hxy := (hmon (a:=0) (b:=T) (by simp [ht]) (by simp [ht]) ht).trans hT
  rw [h0] at hxy
  exact Prod.ext (sub_eq_zero.mp (pair_eq_zero hxy)) hm

end HebbianConditionalInjectivity
