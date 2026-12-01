import HebbianJointDivergence

/-! # Logarithmic derivative of a determinant-weighted variational Jacobian

The two matrix paths satisfy the entrywise variational equation J' = L J and
the feedback equation N' = Q. The normalizing factor det(N₀) is fixed. The
within-set statement includes one-sided initial-time derivatives. The final
specialization uses the independent symmetric coordinates of the official ODE.
-/

namespace HebbianWeightedLiouville

open Matrix Set
open HebbianFiberDivergence (Rect)
open OMA.S_aist_hebbian_antihebbian_global_stability
variable {m k n : ℕ}

/-- Weighted Jacobian determinant, with density det N in feedback coordinates. -/
noncomputable def weightedDet (J : ℝ → Rect m m) (N : ℝ → Rect k k) (N₀ : Rect k k) (s : ℝ) : ℝ :=
  (J s).det * (N s).det / N₀.det

/-- If the variation starts from the identity, the normalized weight starts at one. -/
theorem weightedDet_initial (J : ℝ → Rect m m) (N : ℝ → Rect k k) (t₀ : ℝ)
    (hJ : J t₀ = 1) (hN : (N t₀).det ≠ 0) : weightedDet J N (N t₀) t₀ = 1 := by
  simp [weightedDet, hJ, hN]

/-- The weighted determinant is the positive volume factor on oriented
variations with positive determinant and positive feedback density. -/
theorem weightedDet_pos {J : ℝ → Rect m m} {N : ℝ → Rect k k} {N₀ : Rect k k} {s : ℝ}
    (hJ : 0 < (J s).det) (hN : 0 < (N s).det) (h₀ : 0 < N₀.det) :
    0 < weightedDet J N N₀ s :=
  div_pos (mul_pos hJ hN) h₀

/-- Jacobi's formula along J and N, including the fixed normalization. The
inverse matrix P may be supplied in any frame where P N = I. -/
theorem log_weightedDet_within {J : ℝ → Rect m m} {N : ℝ → Rect k k}
    {N₀ P Q : Rect k k} {L : Rect m m} {t : ℝ} {S : Set ℝ}
    (hJ : ∀ i j, HasDerivWithinAt (fun s => J s i j) ((L * J t) i j) S t)
    (hN : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Q i j) S t)
    (hinv : P * N t = 1)
    (hJpos : 0 < (J t).det) (hNpos : 0 < (N t).det) (h₀ : 0 < N₀.det) :
    HasDerivWithinAt (fun s => Real.log (weightedDet J N N₀ s))
      (L.trace + (P * Q).trace) S t := by
  have hdJ := HebbianEigenvolume.det_deriv_of_left_mul hJ
  have hdN := HebbianEigenvolume.det_deriv_of_left_mul (B := N) (L := Q * P)
    (s := S) (t := t) (fun i j => by simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one] using hN i j)
  have hw := (hdJ.mul hdN).div_const N₀.det
  apply (hw.log (weightedDet_pos hJpos hNpos h₀).ne').congr_deriv
  rw [Matrix.trace_mul_comm Q P]
  simp only [Pi.mul_apply]
  field_simp [hJpos.ne', hNpos.ne', h₀.ne']

/-- Two-sided version for interior times of a positive matrix trajectory. -/
theorem log_weightedDet {J : ℝ → Rect m m} {N : ℝ → Rect k k}
    {N₀ P Q : Rect k k} {L : Rect m m} {t : ℝ}
    (hJ : ∀ i j, HasDerivAt (fun s => J s i j) ((L * J t) i j) t)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (Q i j) t)
    (hinv : P * N t = 1)
    (hJpos : 0 < (J t).det) (hNpos : 0 < (N t).det) (h₀ : 0 < N₀.det) :
    HasDerivAt (fun s => Real.log (weightedDet J N N₀ s)) (L.trace + (P * Q).trace) t :=
  hasDerivWithinAt_univ.mp (log_weightedDet_within
    (fun i j => (hJ i j).hasDerivWithinAt) (fun i j => (hN i j).hasDerivWithinAt)
    hinv hJpos hNpos h₀)

/-- In any basis b of the full space, the matrix of its true linearization
acts on the variational matrix J. The two coordinate-block actions and the
feedback path equation give the endpoint's weighted divergence exactly. -/
theorem joint_log_weightedDet
    {J : ℝ → Rect m m} {N : ℝ → Rect k k} {N₀ Q : Rect k k}
    {p : Fin k → ℝ} {A : Rect n n} {t : ℝ} {S : Set ℝ}
    (b : Module.Basis (Fin m) ℝ (Rect k n × (UT k → ℝ)))
    (L : (Rect k n × (UT k → ℝ)) →ₗ[ℝ] (Rect k n × (UT k → ℝ)))
    (hR : ∀ X, (L (X,0)).1 = diagonal p * X * A)
    (hP : ∀ y e, (L (0,y)).2 e = -((diagonal p * symOf y * Q) e.1.1 e.1.2) -
      ((Q * symOf y * diagonal p) e.1.1 e.1.2))
    (hJ : ∀ i j, HasDerivWithinAt (fun s => J s i j) ((LinearMap.toMatrix b b L * J t) i j) S t)
    (hN : ∀ i j, HasDerivWithinAt (fun s => N s i j) (Q i j) S t)
    (hinv : diagonal p * N t = 1)
    (hJpos : 0 < (J t).det) (hNpos : 0 < (N t).det) (h₀ : 0 < N₀.det) :
    HasDerivWithinAt (fun s => Real.log (weightedDet J N N₀ s))
      ((∑ i, p i) * (A.trace - Q.trace)) S t := by
  apply (log_weightedDet_within hJ hN hinv hJpos hNpos h₀).congr_deriv
  rw [← LinearMap.trace_eq_matrix_trace ℝ b L]
  exact HebbianJointDivergence.weighted_joint_trace L hR hP

end HebbianWeightedLiouville
