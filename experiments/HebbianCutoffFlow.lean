import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Finite-horizon solution families for a compactly supported cutoff of a
smooth field. The time horizon is independent of the field's Lipschitz constant. -/
namespace HebbianCutoffFlow

open Set Metric ODE
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global boundedness permits one Picard ball for all trajectories from the
initial ball and the entire requested finite time interval. -/
theorem continuous_family {a b : ℝ} (hab : a ≤ b) (x₀ : E) (r : ℝ≥0)
    {F : E → E} {K L : ℝ≥0} (hk : LipschitzWith K F) (hl : ∀ x, ‖F x‖ ≤ L) :
    ∃ φ : E × ℝ → E, (∀ x ∈ closedBall x₀ r, φ (x,a) = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ (x,s)) (F (φ (x,t))) (Icc a b) t) ∧
      ContinuousOn φ (closedBall x₀ r ×ˢ Icc a b) := by
  let δ : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have pic : IsPicardLindelof (fun _ => F) ta x₀ (r+L*δ) r L K := by
    constructor
    · exact fun _ _ => hk.lipschitzOnWith
    · exact fun _ _ => continuousOn_const
    · exact fun _ _ x _ => hl x
    · change (L:ℝ) * max (b-a) (a-a) ≤ (r:ℝ)+(L:ℝ)*(b-a)-(r:ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      linarith
  exact pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn

/-- A compactly supported continuously differentiable field supplies both
constants of the preceding construction. -/
theorem smooth_family {a b : ℝ} (hab : a ≤ b) (x₀ : E) (r : ℝ≥0)
    {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∃ φ : E × ℝ → E, (∀ x ∈ closedBall x₀ r, φ (x,a) = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ (x,s)) (F (φ (x,t))) (Icc a b) t) ∧
      ContinuousOn φ (closedBall x₀ r ×ˢ Icc a b) := by
  obtain ⟨K,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hF (by decide)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuous hF.continuous
  exact continuous_family hab x₀ r hk (L:=⟨max L 0,le_max_right _ _⟩)
    (fun x => (hL x).trans (le_max_left _ _))

end HebbianCutoffFlow
