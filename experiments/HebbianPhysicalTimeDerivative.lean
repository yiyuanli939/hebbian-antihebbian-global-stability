import HebbianEndpointTimeDerivative
import HebbianEndpointTube

/-! Secants and finite-time derivatives for all physical time constants in the
original independent coordinates. The fundamental map may be restricted to
the rectangular initial variations after the terminal time is fixed. -/
namespace HebbianPhysicalTimeDerivative

open Set Filter Matrix
open HebbianPhysicalPullback (State field upper)
open HebbianEndpointSecant (Mat secant scaledField filterAt)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}

noncomputable def rates (τ : ℝ) : State k n →L[ℝ] State k n :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ _ _).prod (τ⁻¹ • ContinuousLinearMap.snd ℝ _ _)

noncomputable def coeff (τ : ℝ) (A : Mat n n) (x y : State k n) : State k n →L[ℝ] State k n :=
  (rates τ).comp (secant A x y - ContinuousLinearMap.id ℝ _)

private theorem sym_unpack (x : State k n) : (symOf x.2)ᵀ = symOf x.2 := by
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

/-- The physical vector field has the same matrix nonlinearity as the scaled
one, with diagonal rates and a linear damping term. -/
theorem field_eq (τ : ℝ) (A : Mat n n) (x : State k n) :
    field τ A x = rates τ (scaledField A x - x) := by
  apply Prod.ext
  · rfl
  · funext e
    change τ⁻¹ * (( (symOf x.2)⁻¹ * of x.1 * A * (of x.1)ᵀ * (symOf x.2)⁻¹) e.1.1 e.1.2 -
      symOf x.2 e.1.1 e.1.2) = τ⁻¹ * (((symOf x.2)⁻¹ * of x.1 * A * ((symOf x.2)⁻¹ * of x.1)ᵀ) e.1.1 e.1.2 - x.2 e)
    rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,sym_unpack x,← Matrix.mul_assoc]
    simp only [symOf,Matrix.of_apply,e.2,reduceDIte]

theorem smooth_field (τ : ℝ) (A : Mat n n) : ContDiffOn ℝ 1 (field (k:=k) τ A)
    {x : State k n | IsUnit (symOf x.2)} := by
  have h := (rates (k:=k) (n:=n) τ).contDiff.comp_contDiffOn
    ((HebbianEndpointTube.smooth_invertible (k:=k) A).sub contDiffOn_id)
  exact h.congr fun x _ => field_eq τ A x

theorem field_difference (τ : ℝ) (A : Mat n n) {x y : State k n}
    (hx : IsUnit (symOf x.2)) (hy : IsUnit (symOf y.2)) :
    field τ A y - field τ A x = coeff τ A x y (y - x) := by
  rw [field_eq,field_eq,← map_sub]
  change rates τ ((scaledField A y-y)-(scaledField A x-x)) =
    rates τ ((secant A x y) (y-x)-(y-x))
  rw [← HebbianEndpointSecant.field_difference A hx hy]
  congr 1
  abel

private theorem cont_coeff (τ : ℝ) (A : Mat n n) {x y : State k n}
    (hx : IsUnit (symOf x.2)) (hy : IsUnit (symOf y.2)) :
    ContinuousAt (fun p : State k n × State k n => coeff τ A p.1 p.2) (x,y) :=
  continuousAt_const.clm_comp ((HebbianEndpointSecant.continuousAt_secant A hx hy).sub continuousAt_const)

/-- The actual derivative, within any common patch of genuine physical paths.
The output is one full variational solution for this particular trajectory. -/
theorem actual_derivative (τ : ℝ) (A : Mat n n) {a b : ℝ} (hab : a ≤ b)
    {K : Set (State k n)} {φ : State k n → ℝ → State k n}
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (field τ A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2)) {x : State k n} (hx : x ∈ K) :
    ∃ J : ℝ → State k n →L[ℝ] State k n, J a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((coeff τ A (φ x t) (φ x t)).comp (J t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  let B := fun (y : State k n) (t : ℝ) => coeff τ A (φ x t) (φ y t)
  have hbase := ContinuousOn.uncurry_left x hx hjoint
  have hpair : ContinuousOn (fun p : State k n × ℝ => (φ x p.2, φ p.1 p.2)) (K ×ˢ Icc a b) :=
    (hbase.comp continuous_snd.continuousOn fun _p hp => hp.2).prodMk hjoint
  have hc : ContinuousOn B.uncurry (K ×ˢ Icc a b) := by
    intro p hp
    exact (cont_coeff τ A (hinv x hx p.2 hp.2) (hinv p.1 hp.1 p.2 hp.2)).comp_continuousWithinAt
      (f := fun q : State k n × ℝ => (φ x q.2,φ q.1 q.2)) (hpair p hp)
  apply HebbianEndpointTimeDerivative.actual_derivative_of_joint_secants hab hx hinit hφ hc
  intro y hy t ht
  exact field_difference τ A (hinv x hx t (Ico_subset_Icc_self ht)) (hinv y hy t (Ico_subset_Icc_self ht))

end HebbianPhysicalTimeDerivative
