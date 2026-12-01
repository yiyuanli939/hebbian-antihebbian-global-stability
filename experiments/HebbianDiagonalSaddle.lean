import HebbianSaddlePullback

namespace HebbianDiagonalSaddle

open Matrix Set MeasureTheory HebbianPhysicalPullback OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology RealInnerProductSpace

variable {k n : ℕ} {ι : Type*} [Fintype ι]

private noncomputable def splitCoords (r : ι → ℝ) :
    (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ {i // r i ≤ 0} × EuclideanSpace ℝ {i // ¬ r i ≤ 0} := by
  classical
  let a : (ι → ℝ) ≃ₗ[ℝ] ({i // r i ≤ 0} → ℝ) × ({i // ¬ r i ≤ 0} → ℝ) :=
    { Equiv.piEquivPiSubtypeProd (fun i => r i ≤ 0) (fun _ => ℝ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact a.trans (((WithLp.linearEquiv 2 ℝ _).symm).prodCongr (WithLp.linearEquiv 2 ℝ _).symm)

/-- In any finite real diagonalizing chart, a single positive entry implies a
null forward-trapping neighborhood in the official state space. -/
theorem local_trap_of_diagonal_coordinates (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : State k n} {J : State k n →L[ℝ] State k n} (hd : HasStrictFDerivAt (field τ A) J p)
    (a : State k n ≃ₗ[ℝ] (ι → ℝ)) (r : ι → ℝ) (hr : ∃ i, 0 < r i)
    (hJ : ∀ x i, a (J x) i = r i * a x i) :
    ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧ volume (trappedStates τ A S) = 0 := by
  classical
  let C := {i // r i ≤ 0}
  let U := {i // ¬ r i ≤ 0}
  obtain ⟨i,hi⟩ := hr
  let _ : Nonempty U := ⟨⟨i,not_le_of_gt hi⟩⟩
  let e := (a.trans (splitCoords r)).toContinuousLinearEquiv
  let D := e.toContinuousLinearMap.comp (J.comp e.symm.toContinuousLinearMap)
  have hd' : HasStrictFDerivAt (fun z => e (field τ A (e.symm z))) D (e p) := by
    have hp' : HasStrictFDerivAt (field τ A) J (e.symm (e p)) := by rwa [e.symm_apply_apply]
    exact e.toContinuousLinearMap.hasStrictFDerivAt.comp (e p)
      (hp'.comp (e p) e.symm.toContinuousLinearMap.hasStrictFDerivAt)
  have hC (z : EuclideanSpace ℝ C × EuclideanSpace ℝ U) (j : C) :
      (D z).1 j = r j * z.1 j := by
    have h := hJ (e.symm z) j
    change (e (J (e.symm z))).1 j = r j * z.1 j
    calc
      _ = r j * (e (e.symm z)).1 j := h
      _ = _ := by rw [e.apply_symm_apply]
  have hU (z : EuclideanSpace ℝ C × EuclideanSpace ℝ U) (j : U) :
      (D z).2 j = r j * z.2 j := by
    have h := hJ (e.symm z) j
    change (e (J (e.symm z))).2 j = r j * z.2 j
    calc
      _ = r j * (e (e.symm z)).2 j := h
      _ = _ := by rw [e.apply_symm_apply]
  obtain ⟨j₀,_,hm⟩ := Finset.exists_min_image (Finset.univ : Finset U) (fun j => r j) Finset.univ_nonempty
  have hb : 0 < r (j₀ : ι) := lt_of_not_ge j₀.property
  apply HebbianSaddlePullback.local_physical_trap τ A volume volume e hd' hb
  · intro z
    rw [PiLp.inner_apply]
    apply Finset.sum_nonpos
    intro j _
    rw [hC,Real.inner_apply]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg j.property (sq_nonneg (z.1 j))]
  · intro z
    rw [EuclideanSpace.real_norm_sq_eq,PiLp.inner_apply,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hU,Real.inner_apply]
    nlinarith [mul_le_mul_of_nonneg_right (hm j (Finset.mem_univ _)) (sq_nonneg (z.2 j))]

/-- Construct the needed diagonal chart directly from a real eigenbasis. -/
theorem local_trap_of_real_eigenbasis (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : State k n} {J : State k n →L[ℝ] State k n} (hd : HasStrictFDerivAt (field τ A) J p)
    (B : Module.Basis ι ℝ (State k n)) (r : ι → ℝ) (hr : ∃ i, 0 < r i)
    (hJ : ∀ i, J (B i) = r i • B i) :
    ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧ volume (trappedStates τ A S) = 0 := by
  classical
  apply local_trap_of_diagonal_coordinates τ A hd B.equivFun r hr
  intro x i
  let f : State k n →ₗ[ℝ] ℝ := (LinearMap.proj i).comp B.equivFun.toLinearMap
  have hmaps : f.comp J.toLinearMap = r i • f := by
    apply B.ext
    intro j
    change B.equivFun (J (B j)) i = r i * B.equivFun (B j) i
    rw [hJ,map_smul]
    change r j * B.equivFun (B j) i = r i * B.equivFun (B j) i
    by_cases h : j = i
    · rw [h]
    · simp [B.equivFun_self,h]
  exact LinearMap.congr_fun hmaps x

end HebbianDiagonalSaddle
