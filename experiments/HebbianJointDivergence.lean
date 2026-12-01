import HebbianFiberDivergence
import HebbianEigenvolume

/-! # Divergence of the full scaled field in independent symmetric coordinates

At the point of evaluation an orthogonal output frame diagonalizes the inverse
of the scaled feedback. The official upper-entry coordinates count each
off-diagonal direction just once. -/

namespace HebbianJointDivergence
open Matrix Finset
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianFiberDivergence (Rect)
variable {k n : ℕ}

/-- The row of a coordinate variation which contributes to the diagonal of the
Jacobian in the upper-entry coordinate system of the official conjecture. -/
theorem upper_basis_row (i j : Fin k) (hij : i ≤ j) (a : Fin k) :
    symOf (Pi.single (⟨(i,j), hij⟩ : UT k) (1:ℝ)) i a = if a = j then 1 else 0 := by
  classical
  simp only [symOf, Matrix.of_apply, Pi.single_apply, Subtype.ext_iff, Prod.mk.injEq]
  split_ifs <;> grind

theorem upper_basis_col (i j : Fin k) (hij : i ≤ j) (a : Fin k) :
    symOf (Pi.single (⟨(i,j), hij⟩ : UT k) (1:ℝ)) a j = if a = i then 1 else 0 := by
  classical
  simp only [symOf, Matrix.of_apply, Pi.single_apply, Subtype.ext_iff, Prod.mk.injEq]
  split_ifs <;> grind

/-- A pair-sum over the official upper triangle equals the full rectangular sum
plus one diagonal copy. This identity handles the diagonal coordinates as well. -/
theorem upper_pair_sum (r : Fin k → Fin k → ℝ) :
    (∑ e : UT k, (r e.1.1 e.1.2 + r e.1.2 e.1.1)) =
      (∑ i, ∑ j, r i j) + ∑ i, r i i := by
  classical
  let f : (Fin k × Fin k) → ℝ := fun e => r e.1 e.2 + r e.2 e.1
  change (∑ e : {e : Fin k × Fin k // e.1 ≤ e.2}, f e.1) = _
  rw [← Finset.subtype_univ (fun e : Fin k × Fin k => e.1 ≤ e.2), Finset.sum_subtype_eq_sum_filter, sum_filter, Fintype.sum_prod_type]
  have h (i j : Fin k) : (if i ≤ j then f (i,j) else 0) =
      (if i < j then r i j + r j i else 0) + (if j = i then r i i + r i i else 0) := by
    rcases lt_trichotomy i j with hh | hh | hh
    · simp [f, hh, hh.le, hh.ne']
    · subst j; simp [f]
    · simp [hh.not_ge, hh.not_gt, hh.ne]
  simp_rw [h, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [sum_add_distrib]
  have ho := HebbianFiberDivergence.sum_offdiag r
  linarith only [ho]

/-- Full matrix multiplication traced only on independent symmetric entries.
The expression for L is the N-block derivative at fixed rectangular weights. -/
theorem symmetric_block_trace {p : Fin k → ℝ} (Q : Rect k k)
    (L : (UT k → ℝ) →ₗ[ℝ] (UT k → ℝ))
    (hL : ∀ y e, L y e = -((diagonal p * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * diagonal p) e.1.1 e.1.2)) :
    LinearMap.trace ℝ _ L =
      -(∑ i, p i) * Q.trace - (diagonal p * Q).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (UT k))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have he (e : UT k) : L (Pi.single e 1) e = -(p e.1.1 * Q e.1.2 e.1.2 +
      p e.1.2 * Q e.1.1 e.1.1) := by
    rcases e with ⟨⟨i,j⟩,hij⟩
    rw [hL]
    simp only [Matrix.mul_diagonal, Matrix.mul_apply (M := diagonal p * _),
      Matrix.diagonal_mul, Matrix.mul_apply (M := Q), upper_basis_row i j hij,
      upper_basis_col i j hij]
    simp [mul_ite, ite_mul]
    ring
  simp_rw [he, sum_neg_distrib]
  rw [upper_pair_sum (fun i j => p i * Q j j)]
  simp only [← mul_sum, ← sum_mul, Matrix.diagonal_mul]
  ring


/-- The rectangular block obtained by varying R and keeping N fixed. -/
theorem rectangular_block_trace {p : Fin k → ℝ} {A : Rect n n}
    (L : Rect k n →ₗ[ℝ] Rect k n) (hL : ∀ X, L X = diagonal p * X * A) :
    LinearMap.trace ℝ _ L = (∑ i, p i) * A.trace := by
  rw [HebbianFiberDivergence.trace_entries]
  simp_rw [hL, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.single_mul_apply_same, one_mul,
    ← mul_sum, ← sum_mul]
  rfl

/-- The trace on a product is the sum of its two diagonal block traces, even
when both of the mixed derivatives are nonzero. -/
theorem trace_blocks {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Free ℝ M] [Module.Finite ℝ M] [AddCommGroup N] [Module ℝ N]
    [Module.Free ℝ N] [Module.Finite ℝ N] (L : (M × N) →ₗ[ℝ] (M × N)) :
    LinearMap.trace ℝ _ L =
      LinearMap.trace ℝ _ (((LinearMap.fst ℝ M N).comp L).comp (LinearMap.inl ℝ M N)) +
      LinearMap.trace ℝ _ (((LinearMap.snd ℝ M N).comp L).comp (LinearMap.inr ℝ M N)) := by
  let L₁ := (LinearMap.fst ℝ M N).comp L
  let L₂ := (LinearMap.snd ℝ M N).comp L
  have hd : L = (LinearMap.inl ℝ M N).comp L₁ + (LinearMap.inr ℝ M N).comp L₂ := by
    apply LinearMap.ext
    intro x
    change L x = ((L x).1, 0) + (0, (L x).2)
    simp
  calc
    LinearMap.trace ℝ _ L =
      LinearMap.trace ℝ _ ((LinearMap.inl ℝ M N).comp L₁) +
      LinearMap.trace ℝ _ ((LinearMap.inr ℝ M N).comp L₂) := by
        conv_lhs => rw [hd, map_add]
    _ = _ := congrArg₂ (· + ·) (LinearMap.trace_comp_comm' L₁ _) (LinearMap.trace_comp_comm' L₂ _)

/-- Adding the density correction to the ordinary full-space divergence
cancels exactly one diagonal trace. The hypotheses use only the actions of
the actual full linearization L on the two coordinate injections. -/
theorem weighted_joint_trace {p : Fin k → ℝ} {Q : Rect k k} {A : Rect n n}
    (L : (Rect k n × (UT k → ℝ)) →ₗ[ℝ] (Rect k n × (UT k → ℝ)))
    (hR : ∀ X, (L (X,0)).1 = diagonal p * X * A)
    (hN : ∀ y e, (L (0,y)).2 e = -((diagonal p * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * diagonal p) e.1.1 e.1.2)) :
    LinearMap.trace ℝ _ L + (diagonal p * Q).trace =
      (∑ i, p i) * (A.trace - Q.trace) := by
  rw [trace_blocks L, rectangular_block_trace _ hR, symmetric_block_trace Q _ hN]
  ring

/-- The correction term is the actual derivative of log(det N), in the same
time coordinate as N'=Q. This lemma accepts an arbitrary matrix basis. -/
theorem log_det_derivative {N : ℝ → Rect k k} {t : ℝ} {Q P : Rect k k}
    (hdet : (N t).det ≠ 0) (hinv : P * N t = 1)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (Q i j) t) :
    HasDerivAt (fun s => Real.log (N s).det) (P * Q).trace t := by
  have h := HebbianEigenvolume.det_deriv_of_left_mul (B := N)
    (L := Q*P) (s := Set.univ) (t := t) (fun i j => by
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      exact (hN i j).hasDerivWithinAt)
  apply ((hasDerivWithinAt_univ.mp h).log hdet).congr_deriv
  rw [mul_div_cancel_right₀ _ hdet, Matrix.trace_mul_comm]

/-- The density correction is expressed as a derivative, so the weighted
Liouville formula can use this equality directly on a solution trajectory. -/
theorem weighted_divergence {p : Fin k → ℝ} {Q : Rect k k} {A : Rect n n}
    {N : ℝ → Rect k k} {t : ℝ}
    (L : (Rect k n × (UT k → ℝ)) →ₗ[ℝ] (Rect k n × (UT k → ℝ)))
    (hR : ∀ X, (L (X,0)).1 = diagonal p * X * A)
    (hN : ∀ y e, (L (0,y)).2 e = -((diagonal p * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * diagonal p) e.1.1 e.1.2))
    (hdet : (N t).det ≠ 0) (hinv : diagonal p * N t = 1)
    (hpath : ∀ i j, HasDerivAt (fun s => N s i j) (Q i j) t) :
    LinearMap.trace ℝ _ L + deriv (fun s => Real.log (N s).det) t =
      (∑ i, p i) * (A.trace - Q.trace) := by
  rw [(log_det_derivative hdet hinv hpath).deriv]
  exact weighted_joint_trace L hR hN

end HebbianJointDivergence
