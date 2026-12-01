import HebbianPhysicalTimeDerivative

/-! Coordinate matrices of the rectangular and symmetric responses to initial
weight variations. The auxiliary area map leaves the initial feedback fixed. -/
namespace HebbianConditionalCoordinates

open Matrix Set Module
open HebbianPhysicalPullback (State)
open OMA.S_aist_hebbian_antihebbian_global_stability (UT symOf)
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Index (k n : ℕ) := Fin k × Fin n
abbrev Rct (k n : ℕ) := Fin k → Fin n → ℝ
abbrev EndState (k n : ℕ) := State k n →L[ℝ] State k n

noncomputable def weightMatrix (J : EndState k n) : Matrix (Index k n) (Index k n) ℝ :=
  of fun i j => (J (of.symm (single j.1 j.2 (1:ℝ)),0)).1 i.1 i.2

noncomputable def feedbackMatrix (J : EndState k n) : Matrix (Index k k) (Index k n) ℝ :=
  of fun i j => symOf (J (of.symm (single j.1 j.2 (1:ℝ)),0)).2 i.1 i.2

noncomputable def holdFeedback (J : EndState k n) : EndState k n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp J).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The derivative of the physical map which remembers the initial feedback. -/
theorem held_derivative {K : Set (State k n)} {x : State k n} {f : State k n → State k n}
    {J : EndState k n} (h : HasFDerivWithinAt f J K x) :
    HasFDerivWithinAt (fun y => ((f y).1,y.2)) (holdFeedback J) K x :=
  ((ContinuousLinearMap.fst ℝ (Rct k n) (UT k → ℝ)).hasFDerivAt.comp_hasFDerivWithinAt x h).prodMk
    (ContinuousLinearMap.snd ℝ (Rct k n) (UT k → ℝ)).hasFDerivAt.hasFDerivWithinAt

/-- The full determinant for this area map is the conditional determinant of W. -/
theorem held_det (J : EndState k n) : (holdFeedback J).det = (weightMatrix J).det := by
  classical
  let b : Basis (Index k n) ℝ (Rct k n) := Matrix.stdBasis ℝ (Fin k) (Fin n)
  let c := Pi.basisFun ℝ (UT k)
  let D : Matrix (Index k n) (UT k) ℝ := of fun i j => (J (0,c j)).1 i.1 i.2
  have hmat : LinearMap.toMatrix (b.prod c) (b.prod c) (holdFeedback J).toLinearMap =
      Matrix.fromBlocks (weightMatrix J) D 0 1 := by
    ext (i | i) (j | j)
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_apply,Sum.elim_inl,
        Function.comp_apply,LinearMap.inl_apply]
      change (J (b j,0)).1 i.1 i.2 = (J (of.symm (single j.1 j.2 (1:ℝ)),0)).1 i.1 i.2
      rw [show b j = of.symm (single j.1 j.2 (1:ℝ)) from Matrix.stdBasis_eq_single ℝ j.1 j.2]
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_apply,Sum.elim_inr,
        Function.comp_apply,LinearMap.inr_apply]
      rfl
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inr,Basis.prod_apply,Sum.elim_inl,
        Function.comp_apply,LinearMap.inl_apply]
      change c.repr 0 i = 0
      simp
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inr,Basis.prod_apply,Sum.elim_inr,
        Function.comp_apply,LinearMap.inr_apply]
      change c.repr (c j) i = (1 : Matrix (UT k) (UT k) ℝ) i j
      rw [Basis.repr_self,Finsupp.single_apply,Matrix.one_apply]
      split_ifs <;> grind
  change LinearMap.det (holdFeedback J).toLinearMap = _
  rw [← LinearMap.det_toMatrix (b.prod c),hmat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

end HebbianConditionalCoordinates
