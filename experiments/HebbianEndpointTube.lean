import HebbianCutoffPatch
import HebbianEndpointSecant

/-! Smooth common cutoffs for finite-time endpoint trajectories in the official
independent coordinates. The plateau permits a fixed norm bound and a uniform
lower bound for every feedback Rayleigh quotient. -/
namespace HebbianEndpointTube

open Matrix Set Metric Filter
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat secant scaledField)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}

def tube (R ε : ℝ) : Set (State k n) := closedBall 0 R ∩
  ⋂ v : Fin k → ℝ, {x | ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (symOf x.2 *ᵥ v)}

private theorem continuous_feedback : Continuous (fun x : State k n => symOf x.2) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i ≤ j <;> simp only [symOf,Matrix.of_apply,hij,reduceDIte] <;> fun_prop

private theorem symmetric_feedback (z : State k n) : (symOf z.2).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

theorem compact_tube (R ε : ℝ) : IsCompact (tube (k:=k) (n:=n) R ε) := by
  apply (isCompact_closedBall _ R).inter_right
  apply isClosed_iInter
  intro v
  exact isClosed_le continuous_const (continuous_const.dotProduct (continuous_feedback.matrix_mulVec continuous_const))

theorem positive_on_tube {R ε : ℝ} (hε : 0 < ε) {z : State k n} (hz : z ∈ tube R ε) :
    (symOf z.2).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (symmetric_feedback z)
  intro v hv
  have hs := mem_iInter.mp hz.2 v
  have hp := (Matrix.PosDef.one : (1 : Mat k k).PosDef).dotProduct_mulVec_pos hv
  simp only [star_trivial,Matrix.one_mulVec] at hp
  exact (mul_pos hε hp).trans_le hs

private theorem isOpen_invertible : IsOpen {z : State k n | IsUnit (symOf z.2)} := by
  have e : {z : State k n | IsUnit (symOf z.2)} =
      {z : State k n | (symOf z.2).det ≠ 0} := Set.ext fun z =>
    (Matrix.isUnit_iff_isUnit_det (symOf z.2)).trans isUnit_iff_ne_zero
  rw [e]
  exact isOpen_ne_fun continuous_feedback.matrix_det continuous_const

private theorem continuous_diagonal {z : State k n} (A : Mat n n) (hz : IsUnit (symOf z.2)) :
    ContinuousAt (fun y : State k n => secant A y y) z := by
  have hp : ContinuousAt (fun y : State k n => (y,y)) z := continuousAt_id.prodMk continuousAt_id
  exact (HebbianEndpointSecant.continuousAt_secant (z:=z) (z':=z) A hz hz).comp
    (f:=fun y : State k n => (y,y)) hp

/-- The endpoint field is continuously differentiable on invertible feedbacks. -/
theorem smooth_invertible (A : Mat n n) : ContDiffOn ℝ 1 (scaledField (k:=k) A)
    {z : State k n | IsUnit (symOf z.2)} := by
  let U := {z : State k n | IsUnit (symOf z.2)}
  have hc : ContinuousOn (fun y : State k n => secant A y y) U :=
    fun y hy => (continuous_diagonal A hy).continuousWithinAt
  have hd : ∀ y ∈ U, HasFDerivAt (scaledField A) (secant A y y) y :=
    fun y hy => (HebbianEndpointSecant.hasStrictFDerivAt_scaledField (z:=y) A hy).hasFDerivAt
  intro z hz
  have hlocal : ContDiffAt ℝ 1 (scaledField A) z := contDiffAt_one_iff.mpr
    ⟨fun y : State k n => secant A y y, U, isOpen_invertible.mem_nhds hz, hc, hd⟩
  exact hlocal.contDiffWithinAt

/-- A uniformly bounded, globally C¹ cutoff of the physical endpoint field,
equal to that field on the specified compact plateau. -/
theorem choose_cutoff (A : Mat n n) {R ε : ℝ} (hε : 0 < ε) (hn : (tube (k:=k) (n:=n) R ε).Nonempty) :
    ∃ χ : State k n → ℝ, (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ tube R ε, χ z = 1) ∧
      ContDiff ℝ 1 (fun z => χ z • scaledField A z) ∧ HasCompactSupport (fun z => χ z • scaledField A z) := by
  let U := {z : State k n | (symOf z.2).det ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun continuous_feedback.matrix_det continuous_const
  obtain ⟨χ,hχ,hC,hs,hb,h1⟩ := HebbianCutoffPatch.scalar_cutoff (compact_tube R ε) hn ho
    (fun _ hz => (positive_on_tube hε hz).det_pos.ne')
  have he : U ⊆ {z : State k n | IsUnit (symOf z.2)} := fun z hz =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
  exact ⟨χ,hb,h1,HebbianCutoffPatch.smooth_cutoff_field ho ((smooth_invertible A).mono he) hχ hC hs⟩

end HebbianEndpointTube
