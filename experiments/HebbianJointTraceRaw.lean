import HebbianWeightedLiouville

/-! # The endpoint divergence in fixed independent coordinates

No diagonalization is involved. An independent off-diagonal feedback
variation changes both symmetric entries by one. Their contributions sum
to the off-diagonal part of tr(P Q).
-/

namespace HebbianJointTraceRaw

open Matrix Finset
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianFiberDivergence (Rect)
variable {k n m : ℕ}

/-- The coordinate injection in the official symmetric upper-entry parametrization. -/
theorem symOf_basis (i j : Fin k) (hij : i ≤ j) :
    symOf (Pi.single (⟨(i,j),hij⟩ : UT k) (1:ℝ)) =
      single i j 1 + (if i = j then 0 else single j i 1) := by
  classical
  ext a b
  by_cases h : i = j
  · subst j
    simp only [ite_true, add_zero, symOf, Matrix.of_apply, Pi.single_apply, single_apply,
      Subtype.ext_iff, Prod.mk.injEq]
    split_ifs <;> grind
  · simp only [h, if_false, Matrix.add_apply, symOf, Matrix.of_apply, Pi.single_apply, single_apply,
      Subtype.ext_iff, Prod.mk.injEq]
    split_ifs <;> grind

/-- Summing strict-upper coordinate corrections counts every off-diagonal ordered pair once. -/
theorem upper_offdiag (r : Fin k → Fin k → ℝ) :
    (∑ e : UT k, if e.1.1 = e.1.2 then 0 else r e.1.1 e.1.2 + r e.1.2 e.1.1) =
      (∑ i, ∑ j, r i j) - ∑ i, r i i := by
  classical
  rw [HebbianFiberDivergence.sum_offdiag r]
  let f (e : Fin k × Fin k) : ℝ := if e.1 = e.2 then 0 else r e.1 e.2 + r e.2 e.1
  change (∑ e : {e : Fin k × Fin k // e.1 ≤ e.2}, f e.1) = _
  rw [← Finset.subtype_univ (fun e : Fin k × Fin k => e.1 ≤ e.2),
    Finset.sum_subtype_eq_sum_filter, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [f]
  split_ifs <;> grind

private theorem sandwich_entry (B : Rect k k) (C : Rect n n) (i a : Fin k) (j b : Fin n) :
    (B * single i j (1:ℝ) * C) a b = B a i * C j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hlj, zero_mul]
  · simp

/-- This rectangular trace formula does not require symmetry of either coefficient. -/
theorem rectangular_block_trace {P : Rect k k} {A : Rect n n}
    (L : Rect k n →ₗ[ℝ] Rect k n) (hL : ∀ X, L X = P * X * A) :
    LinearMap.trace ℝ _ L = P.trace * A.trace := by
  rw [HebbianFiberDivergence.trace_entries]
  simp_rw [hL, sandwich_entry, ← mul_sum, ← sum_mul]
  rfl

/-- Trace on the independent symmetric entries for arbitrary symmetric P and Q. -/
theorem symmetric_block_trace {P Q : Rect k k} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (L : (UT k → ℝ) →ₗ[ℝ] (UT k → ℝ))
    (hL : ∀ y e, L y e = -((P * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * P) e.1.1 e.1.2)) :
    LinearMap.trace ℝ _ L = -P.trace * Q.trace - (P * Q).trace := by
  classical
  let d (i j : Fin k) := P i i * Q j j
  let r (i j : Fin k) := P i j * Q j i
  have he (e : UT k) : L (Pi.single e 1) e =
      -((d e.1.1 e.1.2 + d e.1.2 e.1.1) +
      (if e.1.1 = e.1.2 then 0 else r e.1.1 e.1.2 + r e.1.2 e.1.1)) := by
    rcases e with ⟨⟨i,j⟩,hij⟩
    rw [hL, symOf_basis i j hij]
    by_cases h : i = j
    · subst j
      simp [d,sandwich_entry]
      ring
    · simp only [h, if_false, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, sandwich_entry, d, r]
      rw [hP.apply j i, hQ.apply j i]
      ring
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (UT k))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  simp_rw [he]
  rw [sum_neg_distrib, sum_add_distrib, HebbianJointDivergence.upper_pair_sum d, upper_offdiag r]
  simp only [d, r, ← mul_sum, ← sum_mul, Matrix.mul_apply]
  ring

/-- The full trace in the original product coordinates with the determinant-density correction. -/
theorem weighted_joint_trace {P Q : Rect k k} {A : Rect n n}
    (hP : P.IsSymm) (hQ : Q.IsSymm)
    (L : (Rect k n × (UT k → ℝ)) →ₗ[ℝ] (Rect k n × (UT k → ℝ)))
    (hR : ∀ X, (L (X,0)).1 = P * X * A)
    (hN : ∀ y e, (L (0,y)).2 e = -((P * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * P) e.1.1 e.1.2)) :
    LinearMap.trace ℝ _ L + (P * Q).trace = P.trace * (A.trace - Q.trace) := by
  rw [HebbianJointDivergence.trace_blocks L, rectangular_block_trace _ hR,
    symmetric_block_trace hP hQ _ hN]
  ring

/-- Along a variational solution in any fixed full-space basis, the weighted
logarithmic volume derivative uses the original, generally nondiagonal inverse P. -/
theorem joint_log_weightedDet
    {J : ℝ → Rect m m} {N : ℝ → Rect k k} {N₀ P Q : Rect k k}
    {A : Rect n n} {t : ℝ} {S : Set ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (b : Module.Basis (Fin m) ℝ (Rect k n × (UT k → ℝ)))
    (L : (Rect k n × (UT k → ℝ)) →ₗ[ℝ] (Rect k n × (UT k → ℝ)))
    (hR : ∀ X, (L (X,0)).1 = P * X * A)
    (hN : ∀ y e, (L (0,y)).2 e = -((P * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * P) e.1.1 e.1.2))
    (hJ : ∀ i j, HasDerivWithinAt (fun s => J s i j) ((LinearMap.toMatrix b b L * J t) i j) S t)
    (hQpath : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Q i j) S t)
    (hinv : P * N t = 1)
    (hJpos : 0 < (J t).det) (hNpos : 0 < (N t).det) (h₀ : 0 < N₀.det) :
    HasDerivWithinAt (fun s => Real.log (HebbianWeightedLiouville.weightedDet J N N₀ s))
      (P.trace * (A.trace - Q.trace)) S t := by
  apply (HebbianWeightedLiouville.log_weightedDet_within hJ hQpath hinv hJpos hNpos h₀).congr_deriv
  rw [← LinearMap.trace_eq_matrix_trace ℝ b L]
  exact weighted_joint_trace hP hQ L hR hN

end HebbianJointTraceRaw
