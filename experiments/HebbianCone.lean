import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianCone
open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

-- Algebraic identity from the project brief, contributed by @pix3l-p33p3r.
theorem hebbian_diff_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • (W * Wᵀ - M * M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : (rhsW A W M) * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
    simp only [rhsW, Matrix.smul_mul, Matrix.sub_mul]
  have h2 : W * (rhsW A W M)ᵀ = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - W * Wᵀ) := by
    simp only [rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
  have h3 : (2 * τ) • (rhsM τ A W M * M) = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - M * M) := by
    simp only [rhsM, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.sub_mul, hMinvM]
  have h4 : (2 * τ) • (M * rhsM τ A W M) = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - M * M) := by
    simp only [rhsM, Matrix.mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = W * A * Wᵀ * M⁻¹ := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  rw [smul_add, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {k n : ℕ}

def defect (τ : ℝ) (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :=
  W * Wᵀ - (2 * τ) • (M * M)

private theorem mul_entry_deriv {a b c : ℕ}
    {U : ℝ → Matrix (Fin a) (Fin b) ℝ} {V : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {U' : Matrix (Fin a) (Fin b) ℝ} {V' : Matrix (Fin b) (Fin c) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivWithinAt (fun u => U u i j) (U' i j) s t)
    (hV : ∀ i j, HasDerivWithinAt (fun u => V u i j) (V' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (U u * V u) i j) ((U' * V t + U t * V') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro l _
  exact (hU i l).mul (hV l j)

/-- The exponential integrating factor removes the signed part of the defect derivative. -/
theorem weighted_defect_deriv
    {τ : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun u => Real.exp (4*u) * defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (4*(1-2*τ)*Real.exp (4*t)*(Matrix.of (M t) * Matrix.of (M t)) i j) (Set.Ici 0) t := by
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let P := rhsW A (X t) (Y t)
  let Q := rhsM τ A (X t) (Y t)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hg := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ) hx
    (fun a b => hx b a) i j
  have hh := mul_entry_deriv (U := Y) (V := Y) hy hy i j
  have hd := hg.sub (hh.const_mul (2*τ))
  have he : HasDerivWithinAt (fun u : ℝ => Real.exp (4*u)) (Real.exp (4*t)*4) (Set.Ici 0) t := by
    simpa using (((hasDerivWithinAt_id t (Set.Ici 0)).const_mul (4:ℝ)).exp)
  have hid := congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B i j)
    (hebbian_diff_identity τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  change (P * (X t)ᵀ + X t * Pᵀ) i j - (2*τ)*((Q * Y t + Y t * Q) i j) =
    (-4)*((X t * (X t)ᵀ) i j - (Y t * Y t) i j) at hid
  apply (he.mul hd).congr_deriv
  symm
  change _ = Real.exp (4*t)*4*((X t * (X t)ᵀ) i j - (2*τ)*(Y t * Y t) i j) +
    Real.exp (4*t)*((P * (X t)ᵀ + X t * Pᵀ) i j - (2*τ)*((Q * Y t + Y t * Q) i j))
  rw [hid]
  change 4*(1-2*τ)*Real.exp (4*t)*(Y t * Y t) i j = _
  ring


private theorem quad_deriv {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) (v : Fin k → ℝ) :
    HasDerivWithinAt (fun u => star v ⬝ᵥ (D u *ᵥ v)) (star v ⬝ᵥ (D' *ᵥ v)) s t := by
  unfold Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).mul_const (v j)

private theorem monotone_of_deriv_on_ray {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Set.Ici 0) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) : MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))

/-- Along every solution, the exponentially weighted defect increases in the quadratic-form order. -/
theorem weighted_defect_monotone
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (v : Fin k → ℝ) :
    MonotoneOn (fun u => star v ⬝ᵥ ((Real.exp (4*u) •
      defect τ (Matrix.of (W u)) (Matrix.of (M u))) *ᵥ v)) (Set.Ici 0) := by
  let Y (u : ℝ) := Matrix.of (M u)
  let g (u : ℝ) := 4*(1-2*τ)*Real.exp (4*u)
  apply monotone_of_deriv_on_ray (g := fun u => star v ⬝ᵥ ((g u • (Y u * Y u)) *ᵥ v))
  · intro t ht
    apply quad_deriv
    exact weighted_defect_deriv hτ hA sol ht
  · intro t ht
    have hm := (sol t ht).1
    have hy : (Y t)ᴴ = Y t := hm.isHermitian.eq
    have hp := posSemidef_conjTranspose_mul_self (Y t)
    rw [hy] at hp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hg : 0 ≤ g t := by
      dsimp [g]
      have : 0 ≤ 1-2*τ := by linarith
      positivity
    exact mul_nonneg hg (hp.dotProduct_mulVec_nonneg v)

/-- Initial positive semidefiniteness propagates to every nonnegative time. -/
theorem defect_forward_invariant
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    (h0 : (defect τ (Matrix.of (W 0)) (Matrix.of (M 0))).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : (defect τ (Matrix.of (W t)) (Matrix.of (M t))).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    change _ᵀ = _
    simp only [defect, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      (isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq]
  · intro v
    have h := weighted_defect_monotone hτ hhalf hA sol v (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht
    simp only [mul_zero, Real.exp_zero, one_smul, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right ((h0.dotProduct_mulVec_nonneg v).trans h) (Real.exp_pos _)

/-- At the endpoint the entire weighted defect is conserved, entry by entry. -/
theorem half_defect_exact
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (4*t) • defect (1/2) (Matrix.of (W t)) (Matrix.of (M t)) =
      defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) := by
  ext i j
  let f (u : ℝ) := Real.exp (4*u) * defect (1/2) (Matrix.of (W u)) (Matrix.of (M u)) i j
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f 0 (Set.Ici 0) u := by
    simpa [f] using weighted_defect_deriv (by norm_num : (0:ℝ) < 1/2) hA sol hu i j
  have hp := monotone_of_deriv_on_ray hd (by intros; exact le_rfl)
  have hn := monotone_of_deriv_on_ray (f := fun u => -f u) (g := fun _ => 0)
    (fun u hu => by
      apply (hd u hu).neg.congr_deriv
      exact neg_zero) (by intros; exact le_rfl)
  have hz : (0:ℝ) ∈ Set.Ici 0 := by simp
  have hEq : f t = f 0 := le_antisymm (neg_le_neg_iff.mp (hn hz ht ht)) (hp hz ht ht)
  simpa [f] using hEq

end HebbianCone
