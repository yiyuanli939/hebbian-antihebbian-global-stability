import HebbianPhysicalPullback
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Two-point linearization of the rescaled endpoint field in physical
upper-triangular coordinates. The operator is continuous in operator norm
on pairs of invertible feedbacks. -/
namespace HebbianEndpointSecant

open Matrix Filter Topology OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

/-- The resolvent identity applied to two rectangular filters. -/
theorem filter_difference {N N' : Mat k k} (hN : IsUnit N) (hN' : IsUnit N')
    (R R' : Mat k n) :
    N'⁻¹ * R' - N⁻¹ * R = N'⁻¹ * ((R' - R) - (N' - N) * (N⁻¹ * R)) := by
  have hNF : N * (N⁻¹ * R) = R := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hN),
      Matrix.one_mul]
  have he : R' - R - (N' - N) * (N⁻¹ * R) = R' - N' * (N⁻¹ * R) := by
    rw [Matrix.sub_mul, hNF]
    abel
  rw [he, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hN'), Matrix.one_mul]

noncomputable def midpoint (F F' : Mat k n) : Mat k n := (2 : ℝ)⁻¹ • (F + F')

/-- Polarization with the arithmetic midpoint, valid for any coefficient A. -/
theorem gram_difference (A : Mat n n) (F F' : Mat k n) :
    F' * A * F'ᵀ - F * A * Fᵀ =
    (F' - F) * A * (midpoint F F')ᵀ + midpoint F F' * A * (F' - F)ᵀ := by
  simp only [midpoint, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private def symLinear : (UT k → ℝ) →ₗ[ℝ] Mat k k where
  toFun := symOf
  map_add' := by
    intro x y
    ext i j
    by_cases h : i ≤ j <;> simp [symOf,h]
  map_smul' := by
    intro a x
    ext i j
    by_cases h : i ≤ j <;> simp [symOf,h]

private noncomputable def deltaLinear (P : Mat k k) (F : Mat k n) : State k n →ₗ[ℝ] Mat k n :=
  let rect : State k n →ₗ[ℝ] Mat k n :=
    { toFun := fun H => of H.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fb := symLinear.comp (LinearMap.snd ℝ (Fin k → Fin n → ℝ) (UT k → ℝ))
  (mulLeftLinearMap (Fin n) ℝ P).comp (rect - (mulRightLinearMap (Fin k) ℝ F).comp fb)

noncomputable def filterAt (z : State k n) : Mat k n := (symOf z.2)⁻¹ * of z.1

noncomputable def scaledField (A : Mat n n) (z : State k n) : State k n :=
  let F := filterAt z
  (of.symm (F * A), upper (F * A * Fᵀ))

/-- For a fixed pair of endpoints, a bounded linear map on the full physical
state. No independent lower-triangular perturbations are introduced. -/
noncomputable def secant (A : Mat n n) (z z' : State k n) : State k n →L[ℝ] State k n :=
  let G := midpoint (filterAt z) (filterAt z')
  let dF := deltaLinear (symOf z'.2)⁻¹ (filterAt z)
  let r := (mulRightLinearMap (Fin k) ℝ A).comp dF
  let unpackR : Mat k n →ₗ[ℝ] (Fin k → Fin n → ℝ) :=
    { toFun := of.symm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj : Mat k k →ₗ[ℝ] (UT k → ℝ) :=
    { toFun := upper, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let dFT := (Matrix.transposeLinearEquiv (Fin k) (Fin n) ℝ ℝ).toLinearMap.comp dF
  let v := (mulRightLinearMap (Fin k) ℝ Gᵀ).comp r + (mulLeftLinearMap (Fin k) ℝ (G * A)).comp dFT
  ((unpackR.comp r).prod (proj.comp v)).toContinuousLinearMap

theorem secant_apply (A : Mat n n) (z z' H : State k n) :
    secant A z z' H =
    let U := (symOf z'.2)⁻¹ * (of H.1 - symOf H.2 * filterAt z)
    let G := midpoint (filterAt z) (filterAt z')
    (of.symm (U * A), upper (U * A * Gᵀ + G * A * Uᵀ)) := rfl

/-- The exact field increment, with no limiting argument or remainder. -/
theorem field_difference (A : Mat n n) {z z' : State k n}
    (h : IsUnit (symOf z.2)) (h' : IsUnit (symOf z'.2)) :
    scaledField A z' - scaledField A z = secant A z z' (z' - z) := by
  have hs : symOf (z'.2 - z.2) = symOf z'.2 - symOf z.2 := map_sub symLinear _ _
  have hu := filter_difference h h' (of z.1) (of z'.1)
  have hd : filterAt z' - filterAt z =
      (symOf z'.2)⁻¹ * (of (z' - z).1 - symOf (z' - z).2 * filterAt z) := by
    change _ = (symOf z'.2)⁻¹ * ((of z'.1 - of z.1) - symOf (z'.2 - z.2) * filterAt z)
    rw [hs]
    exact hu
  rw [secant_apply]
  dsimp only
  rw [← hd]
  apply Prod.ext
  · exact congrArg of.symm (Matrix.sub_mul (filterAt z') (filterAt z) A).symm
  · exact congrArg upper (gram_difference A (filterAt z) (filterAt z'))

private theorem continuousAt_inv_feedback {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (fun x : State k n => (symOf x.2)⁻¹) z := by
  have hi : ContinuousAt (Inv.inv : Mat k k → Mat k k) (symOf z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)))
  have hs : Continuous (fun x : State k n => symOf x.2) :=
    symLinear.toContinuousLinearMap.continuous.comp continuous_snd
  exact hi.comp (f := fun x : State k n => symOf x.2) (hs.continuousAt (x := z))

private theorem mul_at {E : Type*} [TopologicalSpace E] {a b c : ℕ} {x : E}
    {f : E → Mat a b} {g : E → Mat b c} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private theorem transpose_at {E : Type*} [TopologicalSpace E] {a b : ℕ} {x : E}
    {f : E → Mat a b} (hf : ContinuousAt f x) : ContinuousAt (fun y => (f y)ᵀ) x :=
  continuous_id.matrix_transpose.continuousAt.comp hf

private theorem continuousAt_filterAt {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (filterAt (k := k) (n := n)) z :=
  mul_at (continuousAt_inv_feedback h) (show ContinuousAt (fun x : State k n => of x.1) z
    from continuous_fst.continuousAt)

/-- Continuity of the two-point operator in the norm topology on bounded
linear maps, including at coincident endpoints. -/
theorem continuousAt_secant (A : Mat n n) {z z' : State k n}
    (h : IsUnit (symOf z.2)) (h' : IsUnit (symOf z'.2)) :
    ContinuousAt (fun p : State k n × State k n => secant A p.1 p.2) (z,z') := by
  apply continuousAt_clm_apply.mpr
  intro H
  let G (p : State k n × State k n) := midpoint (filterAt p.1) (filterAt p.2)
  let U (p : State k n × State k n) :=
    (symOf p.2.2)⁻¹ * (of H.1 - symOf H.2 * filterAt p.1)
  have hf := (continuousAt_filterAt h).comp (f := Prod.fst) (continuous_fst.continuousAt (x := (z,z')))
  have hf' := (continuousAt_filterAt h').comp (f := Prod.snd) (continuous_snd.continuousAt (x := (z,z')))
  have hp := (continuousAt_inv_feedback h').comp (f := Prod.snd)
    (continuous_snd.continuousAt (x := (z,z')))
  have hg : ContinuousAt G (z,z') := (hf.add hf').const_smul (2 : ℝ)⁻¹
  have hu : ContinuousAt U (z,z') :=
    mul_at hp (continuousAt_const.sub (mul_at continuousAt_const hf))
  have hr := mul_at (g := fun _ => A) hu continuousAt_const
  have hq := (mul_at hr (transpose_at hg)).add
    (mul_at (mul_at (g := fun _ => A) hg continuousAt_const) (transpose_at hu))
  change ContinuousAt (fun p => (of.symm (U p * A), upper (U p * A * (G p)ᵀ + G p * A * (U p)ᵀ))) _
  apply ContinuousAt.prodMk (show ContinuousAt (fun p => of.symm (U p * A)) _ from hr)
  apply continuousAt_pi.mpr
  intro e
  exact continuousAt_pi.mp (continuousAt_pi.mp hq e.1.1) e.1.2

/-- Exact secants continuous on the diagonal give strict differentiability.
The increment identity is needed only near the diagonal point. -/
theorem strict_of_secants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (L : E × E → E →L[ℝ] E) (x : E)
    (hL : ContinuousAt L (x,x))
    (he : ∀ᶠ p : E × E in nhds (x,x), V p.1 - V p.2 = L p (p.1-p.2)) :
    HasStrictFDerivAt V (L (x,x)) x := by
  apply hasStrictFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb := Metric.tendsto_nhds.mp hL.tendsto c hc
  filter_upwards [hb,he] with p hp heq
  change ‖V p.1 - V p.2 - L (x,x) (p.1-p.2)‖ ≤ c * ‖p.1-p.2‖
  rw [heq]
  have hnorm : ‖L p - L (x,x)‖ ≤ c := by simpa only [dist_eq_norm] using hp.le
  exact ((L p - L (x,x)).le_opNorm (p.1-p.2)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private theorem open_invertible : IsOpen {x : State k n | IsUnit (symOf x.2)} := by
  have hs : Continuous (fun x : State k n => symOf x.2) :=
    symLinear.toContinuousLinearMap.continuous.comp continuous_snd
  have he : {x : State k n | IsUnit (symOf x.2)} = {x | (symOf x.2).det ≠ 0} := by
    ext x
    exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
  rw [he]
  exact isOpen_ne_fun hs.matrix_det continuous_const

private theorem valid_pair {z : State k n} (h : IsUnit (symOf z.2)) :
    ∀ᶠ p : State k n × State k n in nhds (z,z), IsUnit (symOf p.1.2) ∧ IsUnit (symOf p.2.2) := by
  let S : Set (State k n) := {x | IsUnit (symOf x.2)}
  have ho : IsOpen S := open_invertible
  exact (ho.prod ho).mem_nhds (show (z,z) ∈ S ×ˢ S from ⟨h,h⟩)

private theorem swapped_continuous (A : Mat n n) {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (fun p : State k n × State k n => secant A p.2 p.1) (z,z) := by
  let B := fun p : State k n × State k n => secant A p.1 p.2
  have hc : ContinuousAt B (Prod.swap (z,z)) := continuousAt_secant A h h
  exact hc.comp (f := Prod.swap) (continuous_swap.continuousAt (x := (z,z)))

/-- The diagonal of the two-point operator is the strict Fréchet derivative
of the entire rescaled field in independent physical coordinates. -/
theorem hasStrictFDerivAt_scaledField (A : Mat n n) {z : State k n} (h : IsUnit (symOf z.2)) :
    HasStrictFDerivAt (scaledField A) (secant A z z) z := by
  let L := fun p : State k n × State k n => secant A p.2 p.1
  change HasStrictFDerivAt (scaledField A) (L (z,z)) z
  refine strict_of_secants (scaledField A) L z (swapped_continuous A h) ?_
  filter_upwards [valid_pair h] with p hp
  exact field_difference A hp.2 hp.1

#print axioms strict_of_secants
#print axioms hasStrictFDerivAt_scaledField
#print axioms filter_difference
#print axioms gram_difference
#print axioms secant_apply
#print axioms field_difference
#print axioms continuousAt_secant

end HebbianEndpointSecant
