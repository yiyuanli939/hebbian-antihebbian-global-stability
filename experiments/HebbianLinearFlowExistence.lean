import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Existence for a time-dependent linear variational equation on an arbitrary
finite interval. A smooth cutoff makes Picard–Lindelöf applicable on that whole
interval. Grönwall then shows the solution never activates the cutoff. -/
namespace HebbianLinearFlowExistence

open Set Metric Filter ODE
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous operator path admits a solution with each prescribed initial
value on the entire closed interval, with derivatives at both endpoints taken
within the interval. For a fundamental matrix use the space of endomorphisms
and take the coefficient to act by left composition. -/
theorem exists_linear_path {a b : ℝ} (hab : a ≤ b) (x₀ : E) {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc a b)) : ∃ u : ℝ → E, u a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (B t (u t)) (Icc a b) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K : ℝ≥0 := ⟨max K' 0,le_max_right _ _⟩
  have hK (t : ℝ) (ht : t ∈ Icc a b) : ‖B t‖ ≤ K := (hK' t ht).trans (le_max_left _ _)
  let R := ‖x₀‖ * Real.exp (K * (b-a)) + 1
  let χ : ContDiffBump (0:E) := ⟨R,R+1,by dsimp [R]; positivity,by linarith⟩
  let g (x : E) := χ x • x
  have hcg : ContDiff ℝ 1 g := χ.contDiff.smul contDiff_id
  have hsg : HasCompactSupport g := χ.hasCompactSupport.smul_right (f':=id)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsg hcg (by decide)
  obtain ⟨D',hD'⟩ := hsg.exists_bound_of_continuous hcg.continuous
  let D : ℝ≥0 := ⟨max D' 0,le_max_right _ _⟩
  have hD (x : E) : ‖g x‖ ≤ D := (hD' x).trans (le_max_left _ _)
  let v (t : ℝ) (x : E) := B t (g x)
  let δ : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have pic : IsPicardLindelof v ta x₀ (K*D*δ) 0 (K*D) (K*C) := by
    constructor
    · intro t ht
      have hL : LipschitzWith K (B t) := (B t).lipschitz.weaken (hK t ht)
      exact (hL.comp hC).lipschitzOnWith
    · intro y _
      exact hB.clm_apply continuousOn_const
    · intro t ht x _
      exact ((B t).le_opNorm _).trans (mul_le_mul (hK t ht) (hD x) (norm_nonneg _) K.coe_nonneg)
    · simp [ta,δ, max_eq_left (sub_nonneg.mpr hab)]
      exact le_rfl
  obtain ⟨u,hu,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hg (x : E) : ‖g x‖ ≤ ‖x‖ := by
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  have hs (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt u (v t (u t)) (Ici t) t := by
    apply (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with x htx hxb
    exact ⟨ht.1.trans htx, hxb.le⟩
  have hbnd (t : ℝ) (ht : t ∈ Icc a b) : ‖u t‖ ≤ ‖x₀‖ * Real.exp (K*(t-a)) := by
    have q := norm_le_gronwallBound_of_norm_deriv_right_le (K:=(K:ℝ)) (ε:=0)
      (fun t ht => (hd t ht).continuousWithinAt) hs (by rw [show u a = x₀ from hu])
      (fun s hs' => by
        change ‖B s (g (u s))‖ ≤ _
        rw [add_zero]
        exact ((B s).le_opNorm _).trans
          (mul_le_mul (hK s (Ico_subset_Icc_self hs')) (hg _) (norm_nonneg _) K.coe_nonneg)) t ht
    simpa only [gronwallBound_ε0] using q
  refine ⟨u,hu,fun t ht => ?_⟩
  have hc : u t ∈ closedBall 0 χ.rIn := by
    rw [mem_closedBall,dist_zero_right]
    calc ‖u t‖ ≤ ‖x₀‖ * Real.exp (K*(t-a)) := hbnd t ht
         _ ≤ ‖x₀‖ * Real.exp (K*(b-a)) := mul_le_mul_of_nonneg_left
           (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg)) (norm_nonneg _)
         _ ≤ R := by dsimp only [R]; linarith
  simpa only [v,g,χ.one_of_mem_closedBall hc,one_smul] using hd t ht

/-- The matrix lift used for the two-point flow derivative starts at the identity. -/
theorem exists_fundamental {a b : ℝ} (hab : a ≤ b) {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc a b)) : ∃ J : ℝ → E →L[ℝ] E,
      J a = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t := by
  exact exists_linear_path hab (ContinuousLinearMap.id ℝ E)
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hB)

end HebbianLinearFlowExistence
