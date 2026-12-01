import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-!
# Global uniform trace bounds and exact k = 1 kappa-independent Lyapunov derivative

Proves directly from the official `OMA.S_aist_hebbian_antihebbian_global_stability.IsSolution`:

1. Global uniform upper bounds on the dissipative barrier
   `B(t) = tr(W Wᵀ) - 2 τ tr(M²) + (2 τ / (3 L)) tr(M³)`
   and on `tr(W Wᵀ)`, `tr(M²)`, `tr(M³)` for all `t ≥ 0`, all `k n : ℕ`, all `A.PosDef`
   with `A ≤ L • 1` (`L > 0`), and all `0 < τ ≤ 1 / 2`:
   - `barrier_gronwall_deriv_le`:
     `B'(t) + 2 B(t) ≤ (4 - 4 τ) tr(M²) - ((2 - 4 τ / 3) / L) tr(M³)`
   - `scalar_quad_sub_cube_le` and `posDef_quad_sub_cube_trace_le`:
     sharp spectral upper bound `a tr(M²) - b tr(M³) ≤ k * (4 a³ / (27 b²))`
   - `barrier_exp_weighted_antitone` and `barrier_global_upper_bound`:
     `d/dt (exp(2 t) * (B(t) - C₂)) ≤ 0`, hence `B(t) ≤ max (B(0)) C₂` for all `t ≥ 0`
     (both for the sharp `τ`-dependent constant and the `τ`-independent constant `(8 / 3) * k * L²`)
   - `barrier_coercive_W`, `barrier_coercive_M_sq`, `barrier_coercive_M_cube`,
     `global_uniform_bounds`, and `exists_uniform_trace_bounds`:
     explicit uniform upper bounds on `B(t)`, `tr(W Wᵀ)`, `tr(M²)`, and `tr(M³)` for all `t ≥ 0`.

2. Exact `k = 1` kappa-independent global Lyapunov derivative for
   `F3(w, m) = (3 / 2) * (wᵀ A w)^(2 / 3) - wᵀ w - (3 / 2) * (m - (wᵀ A w)^(1 / 3))²`:
   - `k1_lyapunov_alg_nonneg`:
     exact algebraic lower bound
     `0 ≤ (4 / T²) * (X - T⁶ / B²) + 4 * (B - T² / B)² + ((m - T)² / (τ * m²)) * (3 * (m² + m * T + T²) - 4 * τ * m * T)`
     for all `0 < τ ≤ 9 / 4` (in particular `0 < τ ≤ 1 / 2`)
   - `k1_w_norm_sq_exp_lower` and `k1_w_ne_zero`:
     `W 0 0 ≠ 0 → ∀ t ≥ 0, W t 0 ≠ 0`
   - `k1_F3_hasDerivWithinAt`:
     exact derivative identity along any `k = 1` `IsSolution τ A W M`
   - `k1_F3_deriv_nonneg`, `k1_F3_monotoneOn`, and `k1_F3_deriv_eq_zero_iff`:
     global monotonicity on `[0, ∞)` and exact characterization of zero dissipation as equilibria.
-/

namespace HebbianUniformBounds

open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability

/-! ### Basic calculus and matrix helpers -/

private theorem monotone_of_deriv_on_Ici {a : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hg : ∀ t, a ≤ t → 0 ≤ g t) : MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))

private theorem antitone_of_deriv_on_Ici {a : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hg : ∀ t, a ≤ t → g t ≤ 0) : AntitoneOn f (Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))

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

private theorem trace_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) :
    HasDerivWithinAt (fun u => (D u).trace) D'.trace s t := by
  unfold Matrix.trace Matrix.diag
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact h i i

private theorem dot_mulVec_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem hebbian_symm_diff_id {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • (W * Wᵀ - M * M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : rhsW A W M * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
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

/-! ### Part 1: Spectral trace formulas and elementary scalar cubic bounds -/

/-- For any real Hermitian matrix `M`, `tr(M²) = ∑ i, (eigenvalues i)²`. -/
theorem isHermitian_trace_sq_eq_sum_eigenvalues_sq {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hH : M.IsHermitian) :
    (M * M).trace = ∑ i : Fin k, (hH.eigenvalues i) ^ 2 := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : M = Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hH.eigenvectorUnitary D :=
    hH.spectral_theorem
  have hmul : M * M =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hH.eigenvectorUnitary (D * D) := by
    rw [map_mul, ← hspec]
  rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two]

/-- For any real Hermitian matrix `M`, `tr(M³) = ∑ i, (eigenvalues i)³`. -/
theorem isHermitian_trace_cube_eq_sum_eigenvalues_cube {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hH : M.IsHermitian) :
    (M * M * M).trace = ∑ i : Fin k, (hH.eigenvalues i) ^ 3 := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : M = Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hH.eigenvectorUnitary D :=
    hH.spectral_theorem
  have hmul : M * M * M =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hH.eigenvectorUnitary (D * D * D) := by
    rw [map_mul, map_mul, ← hspec]
  rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_succ, mul_assoc]

/-- Sharp elementary scalar cubic bound: for `a ≥ 0`, `b > 0`, `m ≥ 0`,
`a * m² - b * m³ ≤ 4 * a³ / (27 * b²)`, proved from the exact factorization
`4 a³ - 27 a b² m² + 27 b³ m³ = (3 b m - 2 a)² * (3 b m + a) ≥ 0`. -/
theorem scalar_quad_sub_cube_le {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 ≤ m) :
    a * m ^ 2 - b * m ^ 3 ≤ 4 * a ^ 3 / (27 * b ^ 2) := by
  have hdenom : 0 < 27 * b ^ 2 := by positivity
  rw [le_div_iff₀ hdenom]
  have hfac : 4 * a ^ 3 - (a * m ^ 2 - b * m ^ 3) * (27 * b ^ 2) =
      (3 * b * m - 2 * a) ^ 2 * (3 * b * m + a) := by
    ring
  have hnn : 0 ≤ (3 * b * m - 2 * a) ^ 2 * (3 * b * m + a) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith

/-- Spectral trace bound for positive definite `M`: for `a ≥ 0` and `b > 0`,
`a * tr(M²) - b * tr(M³) ≤ k * (4 * a³ / (27 * b²))`. -/
theorem posDef_quad_sub_cube_trace_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * (M * M).trace - b * (M * M * M).trace ≤ (k : ℝ) * (4 * a ^ 3 / (27 * b ^ 2)) := by
  rw [isHermitian_trace_sq_eq_sum_eigenvalues_sq hM.isHermitian,
    isHermitian_trace_cube_eq_sum_eigenvalues_cube hM.isHermitian,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ∑ i : Fin k, (a * (hM.isHermitian.eigenvalues i) ^ 2 -
          b * (hM.isHermitian.eigenvalues i) ^ 3)
      ≤ ∑ _i : Fin k, (4 * a ^ 3 / (27 * b ^ 2)) := by
        apply Finset.sum_le_sum
        intro i _
        exact scalar_quad_sub_cube_le ha hb (hM.eigenvalues_pos i).le
    _ = (k : ℝ) * (4 * a ^ 3 / (27 * b ^ 2)) := by
        simp

/-- Trace of `W * Wᵀ` is nonnegative. -/
theorem trace_mul_transpose_nonneg {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ (W * Wᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-! ### Part 2: Dissipative barrier, Gronwall bound, and global uniform trace bounds -/

/-- The coercive dissipative barrier `B(W, M) = tr(W Wᵀ) - 2 τ tr(M²) + (2 τ / (3 L)) tr(M³)`. -/
noncomputable def barrier {k n : ℕ} (τ L : ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (W * Wᵀ).trace - 2 * τ * (M * M).trace + (2 * τ / (3 * L)) * (M * M * M).trace

/-- Exact time derivative of `barrier` along any `IsSolution τ A W M`. -/
theorem barrier_hasDerivWithinAt {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => barrier τ L (Matrix.of (W u)) (Matrix.of (M u)))
      ((-4 : ℝ) * ((Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace -
          (Matrix.of (M t) * Matrix.of (M t)).trace) +
        (2 / L) * ((Matrix.of (W t) * A * (Matrix.of (W t))ᵀ).trace -
          (Matrix.of (M t) * Matrix.of (M t) * Matrix.of (M t)).trace))
      (Ici 0) t := by
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let P := rhsW A (X t) (Y t)
  let Q := rhsM τ A (X t) (Y t)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have h1 := trace_deriv (mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
    hx (fun a b => hx b a))
  have h2 := trace_deriv (mul_entry_deriv (U := Y) (V := Y) hy hy)
  have hY2 (a b) := mul_entry_deriv (U := Y) (V := Y) hy hy a b
  have h3 := trace_deriv (mul_entry_deriv (U := fun u => Y u * Y u) (V := Y) hY2 hy)
  have hB := (h1.sub (h2.const_mul (2 * τ))).add (h3.const_mul (2 * τ / (3 * L)))
  apply hB.congr_deriv
  have hsym := congrArg Matrix.trace
    (hebbian_symm_diff_id τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hsym
  have hcyc1 : (Q * Y t * Y t).trace = (Y t * Y t * Q).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q (Y t * Y t)]
  have hcyc2 : (Y t * Q * Y t).trace = (Y t * Y t * Q).trace := by
    calc (Y t * Q * Y t).trace
        = (Y t * (Y t * Q)).trace := Matrix.trace_mul_comm (Y t * Q) (Y t)
      _ = (Y t * Y t * Q).trace := by rw [Matrix.mul_assoc]
  have h3tr : (((Q * Y t + Y t * Q) * Y t + Y t * Y t * Q)).trace = 3 * (Y t * Y t * Q).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hcyc1, hcyc2]
    ring
  have hdet : IsUnit (Y t).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMinvM : (Y t)⁻¹ * Y t = 1 := Matrix.nonsing_inv_mul _ hdet
  have hMMinv : Y t * (Y t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hYYQ : (Y t * Y t * Q).trace =
      τ⁻¹ * ((X t * A * (X t)ᵀ).trace - (Y t * Y t * Y t).trace) := by
    dsimp only [Q, rhsM]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub]
    congr 1
    have h1' : Y t * Y t * ((Y t)⁻¹ * X t * A * (X t)ᵀ * (Y t)⁻¹) =
        Y t * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by
      calc Y t * Y t * ((Y t)⁻¹ * X t * A * (X t)ᵀ * (Y t)⁻¹)
          = Y t * (Y t * (Y t)⁻¹) * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Y t * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by rw [hMMinv, Matrix.mul_one]
    rw [h1', Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  rw [h3tr, hYYQ]
  have htau_cancel : 2 * τ / (3 * L) * (3 * (τ⁻¹ * ((X t * A * (X t)ᵀ).trace -
      (Y t * Y t * Y t).trace))) =
      (2 / L) * ((X t * A * (X t)ᵀ).trace - (Y t * Y t * Y t).trace) := by
    by_cases hL : L = 0
    · simp [hL]
    · field_simp [hτ.ne', hL]
  rw [htau_cancel, Matrix.trace_add, Matrix.trace_add]
  dsimp only [X, Y, P, Q] at hsym ⊢
  linarith

/-- Whenever `A ≤ L • 1` (`L > 0`), the barrier derivative obeys
`B'(t) ≤ -2 tr(W Wᵀ) + 4 tr(M²) - (2 / L) tr(M³)`. -/
theorem barrier_deriv_le {k n : ℕ} {L : ℝ} (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    (-4 : ℝ) * ((W * Wᵀ).trace - (M * M).trace) +
      (2 / L) * ((W * A * Wᵀ).trace - (M * M * M).trace) ≤
      -2 * (W * Wᵀ).trace + 4 * (M * M).trace - (2 / L) * (M * M * M).trace := by
  have htr_le : (W * A * Wᵀ).trace ≤ L * (W * Wᵀ).trace := by
    have h1 : (W * A * Wᵀ).trace = ∑ i : Fin k, (W i) ⬝ᵥ (A *ᵥ W i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl; intro i _
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      ring
    have h2 : (W * Wᵀ).trace = ∑ i : Fin k, (W i) ⬝ᵥ (W i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hA_le (W i)
  have h2L : 0 ≤ 2 / L := by positivity
  have hmul : (2 / L) * (W * A * Wᵀ).trace ≤ (2 / L) * (L * (W * Wᵀ).trace) :=
    mul_le_mul_of_nonneg_left htr_le h2L
  have hsimp : (2 / L) * (L * (W * Wᵀ).trace) = 2 * (W * Wᵀ).trace := by
    field_simp [hL.ne']
  linarith

/-- Adding `2 * B` eliminates `tr(W Wᵀ)` exactly:
`B' + 2 B ≤ (4 - 4 τ) tr(M²) - ((2 - 4 τ / 3) / L) tr(M³)`. -/
theorem barrier_gronwall_deriv_le {k n : ℕ} {τ L : ℝ} (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    ((-4 : ℝ) * ((W * Wᵀ).trace - (M * M).trace) +
      (2 / L) * ((W * A * Wᵀ).trace - (M * M * M).trace)) +
      2 * barrier τ L W M ≤
      (4 - 4 * τ) * (M * M).trace - ((2 - 4 * τ / 3) / L) * (M * M * M).trace := by
  have hle := barrier_deriv_le hL hA_le W M
  unfold barrier
  have halg : -2 * (W * Wᵀ).trace + 4 * (M * M).trace - (2 / L) * (M * M * M).trace +
      2 * ((W * Wᵀ).trace - 2 * τ * (M * M).trace +
        (2 * τ / (3 * L)) * (M * M * M).trace) =
      (4 - 4 * τ) * (M * M).trace - ((2 - 4 * τ / 3) / L) * (M * M * M).trace := by
    field_simp [hL.ne']
    ring
  linarith

/-- Sharp `τ`-dependent Gronwall ceiling `C₂(k, τ, L)` for `B'(t) + 2 B(t) ≤ 2 C₂`. -/
noncomputable def barrierCeilingSharp (k : ℕ) (τ L : ℝ) : ℝ :=
  (k : ℝ) * (2 * (4 - 4 * τ) ^ 3 / (27 * ((2 - 4 * τ / 3) / L) ^ 2))

/-- Clean `τ`-independent Gronwall ceiling `C₂(k, L) = (8 / 3) * k * L²` valid for all `0 < τ ≤ 1/2`. -/
noncomputable def barrierCeiling (k : ℕ) (L : ℝ) : ℝ :=
  (8 / 3 : ℝ) * (k : ℝ) * L ^ 2

/-- The sharp Gronwall ceiling is dominated by the `τ`-independent ceiling `(8 / 3) * k * L²`
for all `0 < τ ≤ 1 / 2` and `L > 0`. -/
theorem barrierCeilingSharp_le_barrierCeiling (k : ℕ) {τ L : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L) :
    barrierCeilingSharp k τ L ≤ barrierCeiling k L := by
  unfold barrierCeilingSharp barrierCeiling
  have h1 : 2 * (4 - 4 * τ) ^ 3 / (27 * ((2 - 4 * τ / 3) / L) ^ 2) ≤ (8 / 3 : ℝ) * L ^ 2 := by
    have ha_nn : 0 ≤ 4 - 4 * τ := by linarith
    have ha_le : 4 - 4 * τ ≤ 4 := by linarith
    have hb_ge : 4 / (3 * L) ≤ (2 - 4 * τ / 3) / L := by
      rw [div_le_div_iff₀ (by positivity) hL]
      nlinarith
    have hb_pos : 0 < 4 / (3 * L) := by positivity
    have hnum : 2 * (4 - 4 * τ) ^ 3 ≤ 2 * (4 : ℝ) ^ 3 := by
      gcongr
    have hden : 27 * (4 / (3 * L)) ^ 2 ≤ 27 * ((2 - 4 * τ / 3) / L) ^ 2 := by
      gcongr
    have hden_pos : 0 < 27 * (4 / (3 * L)) ^ 2 := by positivity
    calc 2 * (4 - 4 * τ) ^ 3 / (27 * ((2 - 4 * τ / 3) / L) ^ 2)
        ≤ 2 * (4 : ℝ) ^ 3 / (27 * (4 / (3 * L)) ^ 2) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = (8 / 3 : ℝ) * L ^ 2 := by
          field_simp [hL.ne']
          ring
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc (k : ℝ) * (2 * (4 - 4 * τ) ^ 3 / (27 * ((2 - 4 * τ / 3) / L) ^ 2))
      ≤ (k : ℝ) * ((8 / 3 : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_left h1 hk
    _ = (8 / 3 : ℝ) * (k : ℝ) * L ^ 2 := by ring

/-- Exponentially weighted barrier `t ↦ exp(2 t) * (B(t) - C₂)` is antitone on `[0, ∞)`
for any constant `C₂ ≥ barrierCeilingSharp k τ L`. -/
theorem barrier_exp_weighted_antitone {k n : ℕ} {τ L C₂ : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L)
    (hC₂ : barrierCeilingSharp k τ L ≤ C₂)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    AntitoneOn (fun u => Real.exp (2 * u) *
      (barrier τ L (Matrix.of (W u)) (Matrix.of (M u)) - C₂)) (Ici 0) := by
  let dB (u : ℝ) :=
    (-4 : ℝ) * ((Matrix.of (W u) * (Matrix.of (W u))ᵀ).trace -
        (Matrix.of (M u) * Matrix.of (M u)).trace) +
      (2 / L) * ((Matrix.of (W u) * A * (Matrix.of (W u))ᵀ).trace -
        (Matrix.of (M u) * Matrix.of (M u) * Matrix.of (M u)).trace)
  apply antitone_of_deriv_on_Ici
    (g := fun u => Real.exp (2 * u) *
      (dB u + 2 * barrier τ L (Matrix.of (W u)) (Matrix.of (M u)) - 2 * C₂))
  · intro u hu
    have hB := (barrier_hasDerivWithinAt (L := L) hτ hA sol hu).sub_const C₂
    have he : HasDerivWithinAt (fun s : ℝ => Real.exp (2 * s))
        (Real.exp (2 * u) * 2) (Ici 0) u := by
      simpa using (((hasDerivWithinAt_id u (Ici 0)).const_mul (2 : ℝ)).exp)
    apply (he.mul hB).congr_deriv
    dsimp only [dB]
    ring
  · intro u hu
    have hMu : (Matrix.of (M u)).PosDef := (sol u hu).1
    have hgron := barrier_gronwall_deriv_le (τ := τ) hL hA_le (Matrix.of (W u)) (Matrix.of (M u))
    have ha_nn : 0 ≤ 4 - 4 * τ := by linarith
    have hb_pos : 0 < (2 - 4 * τ / 3) / L := div_pos (by linarith) hL
    have hspec := posDef_quad_sub_cube_trace_le hMu ha_nn hb_pos
    have htwo : (k : ℝ) * (4 * (4 - 4 * τ) ^ 3 / (27 * ((2 - 4 * τ / 3) / L) ^ 2)) =
        2 * barrierCeilingSharp k τ L := by
      unfold barrierCeilingSharp
      ring
    have hnonpos : dB u + 2 * barrier τ L (Matrix.of (W u)) (Matrix.of (M u)) - 2 * C₂ ≤ 0 := by
      dsimp only [dB]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos

/-- Exponentially decaying upper bound on `B(t)` for all `t ≥ 0` and any
`C₂ ≥ barrierCeilingSharp k τ L`:
`B(t) ≤ C₂ + exp(-2 t) * (B(0) - C₂) ≤ max (B(0)) C₂`. -/
theorem barrier_global_upper_bound_of_ceiling {k n : ℕ} {τ L C₂ : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L)
    (hC₂ : barrierCeilingSharp k τ L ≤ C₂)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤
      C₂ + Real.exp (-2 * t) *
        (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0)) - C₂) ∧
    barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤
      max (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0))) C₂ := by
  have hant := barrier_exp_weighted_antitone hτ hτ2 hL hC₂ hA hA_le sol
  have hle := hant (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have hinv : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have h1 : barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) - C₂ ≤
      Real.exp (-2 * t) * (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0)) - C₂) := by
    rw [hinv, le_inv_mul_iff₀ hpos]
    exact hle
  have hdec : barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤
      C₂ + Real.exp (-2 * t) * (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0)) - C₂) := by
    linarith
  refine ⟨hdec, ?_⟩
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le1 : Real.exp (-2 * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  set B0 := barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0))
  have hmax : C₂ + Real.exp (-2 * t) * (B0 - C₂) ≤ max B0 C₂ := by
    have hB0 : B0 ≤ max B0 C₂ := le_max_left B0 C₂
    have hC : C₂ ≤ max B0 C₂ := le_max_right B0 C₂
    nlinarith
  exact hdec.trans hmax

/-- Global uniform upper bound on `B(t)` with the clean `τ`-independent ceiling `(8 / 3) * k * L²`:
for all `t ≥ 0`, `B(t) ≤ max (B(0)) ((8 / 3) * k * L²)`. -/
theorem barrier_global_upper_bound {k n : ℕ} {τ L : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤
      max (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0))) (barrierCeiling k L) :=
  (barrier_global_upper_bound_of_ceiling hτ hτ2 hL
    (barrierCeilingSharp_le_barrierCeiling k hτ hτ2 hL) hA hA_le sol ht).2

/-! ### Coercivity of the dissipative barrier -/

/-- Lower bound on the `M`-part of `barrier`:
`-(8 / 3) * k * τ * L² ≤ -2 τ tr(M²) + (2 τ / (3 L)) tr(M³)`. -/
theorem barrier_M_part_lower_bound {k : ℕ} {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    -(8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 ≤
      -2 * τ * (M * M).trace + (2 * τ / (3 * L)) * (M * M * M).trace := by
  have ha : 0 ≤ 2 * τ := by positivity
  have hb : 0 < 2 * τ / (3 * L) := by positivity
  have h := posDef_quad_sub_cube_trace_le hM ha hb
  have hval : (k : ℝ) * (4 * (2 * τ) ^ 3 / (27 * (2 * τ / (3 * L)) ^ 2)) =
      (8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
    field_simp [hτ.ne', hL.ne']
    ring
  rw [hval] at h
  linarith

/-- Uniform lower bound on `barrier τ L W M` itself. -/
theorem barrier_lower_bound {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    -(8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 ≤ barrier τ L W M := by
  unfold barrier
  have hW := trace_mul_transpose_nonneg W
  have hMlow := barrier_M_part_lower_bound hτ hL hM
  linarith

/-- Coercivity for `tr(W Wᵀ)`:
`tr(W Wᵀ) ≤ barrier τ L W M + (8 / 3) * k * τ * L²`. -/
theorem barrier_coercive_W {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    (W * Wᵀ).trace ≤ barrier τ L W M + (8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
  unfold barrier
  have hMlow := barrier_M_part_lower_bound hτ hL hM
  linarith

/-- Coercivity for `tr(M²)`:
`tr(M²) ≤ barrier τ L W M / (2 * τ) + (32 / 3) * k * L²`. -/
theorem barrier_coercive_M_sq {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    (M * M).trace ≤ barrier τ L W M / (2 * τ) + (32 / 3 : ℝ) * (k : ℝ) * L ^ 2 := by
  have ha : 0 ≤ 4 * τ := by positivity
  have hb : 0 < 2 * τ / (3 * L) := by positivity
  have h := posDef_quad_sub_cube_trace_le hM ha hb
  have hval : (k : ℝ) * (4 * (4 * τ) ^ 3 / (27 * (2 * τ / (3 * L)) ^ 2)) =
      (64 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
    field_simp [hτ.ne', hL.ne']
    ring
  rw [hval] at h
  have hW := trace_mul_transpose_nonneg W
  have h2t : 2 * τ * (M * M).trace ≤ barrier τ L W M + (64 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
    unfold barrier
    linarith
  have h2t_pos : 0 < 2 * τ := by positivity
  have hdiv : (M * M).trace ≤ (barrier τ L W M + (64 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2) / (2 * τ) := by
    rwa [le_div_iff₀' h2t_pos]
  have hsimp : (barrier τ L W M + (64 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2) / (2 * τ) =
      barrier τ L W M / (2 * τ) + (32 / 3 : ℝ) * (k : ℝ) * L ^ 2 := by
    field_simp [hτ.ne']
    ring
  linarith

/-- Coercivity for `tr(M³)`:
`tr(M³) ≤ (3 * L / τ) * barrier τ L W M + 32 * k * L³`. -/
theorem barrier_coercive_M_cube {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    (M * M * M).trace ≤ (3 * L / τ) * barrier τ L W M + 32 * (k : ℝ) * L ^ 3 := by
  have ha : 0 ≤ 2 * τ := by positivity
  have hb : 0 < τ / (3 * L) := by positivity
  have h := posDef_quad_sub_cube_trace_le hM ha hb
  have hval : (k : ℝ) * (4 * (2 * τ) ^ 3 / (27 * (τ / (3 * L)) ^ 2)) =
      (32 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
    field_simp [hτ.ne', hL.ne']
    ring
  rw [hval] at h
  have hW := trace_mul_transpose_nonneg W
  have hhalf : (τ / (3 * L)) * (M * M * M).trace ≤
      barrier τ L W M + (32 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 := by
    unfold barrier
    have hsplit : (2 * τ / (3 * L)) * (M * M * M).trace =
        (τ / (3 * L)) * (M * M * M).trace + (τ / (3 * L)) * (M * M * M).trace := by
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 3 * L / τ by positivity)
  have hlhs : (3 * L / τ) * ((τ / (3 * L)) * (M * M * M).trace) = (M * M * M).trace := by
    field_simp [hτ.ne', hL.ne']
  have hrhs : (3 * L / τ) * (barrier τ L W M + (32 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2) =
      (3 * L / τ) * barrier τ L W M + 32 * (k : ℝ) * L ^ 3 := by
    field_simp [hτ.ne', hL.ne']
  linarith

/-- Main Part (a) theorem: Explicit global uniform upper bounds on `B(t)`, `tr(W Wᵀ)`, `tr(M²)`,
and `tr(M³)` for ALL `t ≥ 0`, ALL `k n : ℕ`, ALL `A.PosDef` with `A ≤ L • 1` (`L > 0`), and
ALL `0 < τ ≤ 1 / 2`, directly from `IsSolution τ A W M`. -/
theorem global_uniform_bounds {k n : ℕ} {τ L : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    let Bmax := max (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0))) (barrierCeiling k L)
    ∀ t : ℝ, 0 ≤ t →
      barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤ Bmax ∧
      (Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace ≤
        Bmax + (8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2 ∧
      (Matrix.of (M t) * Matrix.of (M t)).trace ≤
        Bmax / (2 * τ) + (32 / 3 : ℝ) * (k : ℝ) * L ^ 2 ∧
      (Matrix.of (M t) * Matrix.of (M t) * Matrix.of (M t)).trace ≤
        (3 * L / τ) * Bmax + 32 * (k : ℝ) * L ^ 3 := by
  intro Bmax t ht
  have hB : barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤ Bmax :=
    barrier_global_upper_bound hτ hτ2 hL hA hA_le sol ht
  have hMt : (Matrix.of (M t)).PosDef := (sol t ht).1
  have hW := barrier_coercive_W hτ hL (Matrix.of (W t)) hMt
  have hM2 := barrier_coercive_M_sq hτ hL (Matrix.of (W t)) hMt
  have hM3 := barrier_coercive_M_cube hτ hL (Matrix.of (W t)) hMt
  refine ⟨hB, ?_, ?_, ?_⟩
  · linarith
  · have hdiv : barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) / (2 * τ) ≤ Bmax / (2 * τ) :=
      div_le_div_of_nonneg_right hB (by positivity)
    linarith
  · have hmul : (3 * L / τ) * barrier τ L (Matrix.of (W t)) (Matrix.of (M t)) ≤
        (3 * L / τ) * Bmax :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    linarith

/-- Existential summary of global uniform trace bounds directly from `IsSolution`. -/
theorem exists_uniform_trace_bounds {k n : ℕ} {τ L : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ C_W C_M C_M3 : ℝ, ∀ t : ℝ, 0 ≤ t →
      (Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace ≤ C_W ∧
      (Matrix.of (M t) * Matrix.of (M t)).trace ≤ C_M ∧
      (Matrix.of (M t) * Matrix.of (M t) * Matrix.of (M t)).trace ≤ C_M3 := by
  let Bmax := max (barrier τ L (Matrix.of (W 0)) (Matrix.of (M 0))) (barrierCeiling k L)
  refine ⟨Bmax + (8 / 3 : ℝ) * (k : ℝ) * τ * L ^ 2,
    Bmax / (2 * τ) + (32 / 3 : ℝ) * (k : ℝ) * L ^ 2,
    (3 * L / τ) * Bmax + 32 * (k : ℝ) * L ^ 3, ?_⟩
  intro t ht
  obtain ⟨_, hW, hM2, hM3⟩ := global_uniform_bounds hτ hτ2 hL hA hA_le sol t ht
  exact ⟨hW, hM2, hM3⟩

/-! ### Part 3: Exact `k = 1` kappa-independent global Lyapunov function `F3` -/

/-- Exact `k = 1` kappa-independent global Lyapunov function:
`F3(w, m) = (3 / 2) * (wᵀ A w)^(2 / 3) - wᵀ w - (3 / 2) * (m - (wᵀ A w)^(1 / 3))²`. -/
noncomputable def F3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (m : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) ^ ((2 : ℝ) / 3) - w ⬝ᵥ w -
    (3 / 2 : ℝ) * (m - (w ⬝ᵥ (A *ᵥ w)) ^ ((1 : ℝ) / 3)) ^ 2

/-- Cancellation identity: for `wᵀ A w ≥ 0`, the `(wᵀ A w)^(2 / 3)` terms cancel and
`F3 A w m = 3 * m * (wᵀ A w)^(1 / 3) - (3 / 2) * m² - wᵀ w`. -/
theorem F3_eq_simplified {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} (hS : 0 ≤ w ⬝ᵥ (A *ᵥ w)) (m : ℝ) :
    F3 A w m = 3 * m * (w ⬝ᵥ (A *ᵥ w)) ^ ((1 : ℝ) / 3) - (3 / 2 : ℝ) * m ^ 2 - w ⬝ᵥ w := by
  unfold F3
  have hpow : ((w ⬝ᵥ (A *ᵥ w)) ^ ((1 : ℝ) / 3)) ^ 2 = (w ⬝ᵥ (A *ᵥ w)) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    norm_num
  rw [← hpow]
  ring

/-- Core algebraic lower bound for `F3'`: for all `0 < τ ≤ 9 / 4`, `m > 0`, `T > 0`, `B > 0`,
and `T⁶ ≤ B² * X` (Cauchy-Schwarz), the exact three-term dissipation formula is nonnegative. -/
theorem k1_lyapunov_alg_nonneg {τ m T B X : ℝ}
    (hτ : 0 < τ) (hτ_le : τ ≤ 9 / 4) (hm : 0 < m) (hT : 0 < T) (hB : 0 < B)
    (hCS : T ^ 6 ≤ B ^ 2 * X) :
    0 ≤ (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
      ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) := by
  have h1 : 0 ≤ (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < B ^ 2)]
    linarith
  have h2 : 0 ≤ 4 * (B - T ^ 2 / B) ^ 2 := by positivity
  have hquad : 3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T =
      3 * (m - T) ^ 2 + (9 - 4 * τ) * m * T := by
    ring
  have h3 : 0 ≤ ((m - T) ^ 2 / (τ * m ^ 2)) *
      (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) := by
    rw [hquad]
    have hcoeff : 0 ≤ 9 - 4 * τ := by linarith
    have hpos_part : 0 ≤ 3 * (m - T) ^ 2 + (9 - 4 * τ) * m * T := by positivity
    exact mul_nonneg (by positivity) hpos_part
  linarith

/-- Core algebraic identity connecting the raw derivative of `F3` to the exact sum of three
nonnegative terms. -/
theorem k1_lyapunov_alg_identity {τ m T B X : ℝ}
    (hτ : τ ≠ 0) (hm : m ≠ 0) (hT : T ≠ 0) (hB : B ≠ 0) :
    3 * (τ⁻¹ * (T ^ 3 / m ^ 2 - m)) * (T - m) +
      ((4 / T ^ 2) * X - 4 * m * T) - ((4 / m) * T ^ 3 - 4 * B ^ 2) =
      (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
      ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) := by
  field_simp [hτ, hm, hT, hB]
  ring

/-- Cauchy-Schwarz inequality for dot products on `Fin n → ℝ`. -/
private theorem dotProduct_sq_le {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Positivity of `w ⬝ᵥ w` for nonzero `w : Fin n → ℝ`. -/
private theorem dotProduct_self_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  have hex : ∃ j : Fin n, w j ≠ 0 := Function.ne_iff.mp hw
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i))
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

/-- For `k = 1`, `M.PosDef` implies `0 < M 0 0`. -/
private theorem k1_posDef_entry_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    0 < M 0 0 := by
  let v : Fin 1 → ℝ := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hpos := hM.dotProduct_mulVec_pos hv
  simpa [v, dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hpos

/-- For `k = 1`, `M.PosDef` implies `M⁻¹ 0 0 = (M 0 0)⁻¹`. -/
private theorem k1_inv_entry {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hmul := congrArg (fun B : Matrix (Fin 1) (Fin 1) ℝ => B 0 0) (Matrix.mul_nonsing_inv M hdet)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Exact `k = 1` component formula for `rhsW`. -/
private theorem k1_rhsW_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (W : Matrix (Fin 1) (Fin n) ℝ) {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) (j : Fin n) :
    rhsW A W M 0 j = 2 * ((M 0 0)⁻¹ * (A *ᵥ W 0) j - W 0 j) := by
  simp only [rhsW, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_one, k1_inv_entry hM, Matrix.mulVec, dotProduct]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hAlj : A l j = A j l := by
    have := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j l) hA
    simpa [Matrix.transpose_apply] using this
  rw [hAlj]
  ring

/-- Exact `k = 1` scalar formula for `rhsM`. -/
private theorem k1_rhsM_apply {n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (W : Matrix (Fin 1) (Fin n) ℝ) {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    rhsM τ A W M 0 0 = τ⁻¹ * ((W 0 ⬝ᵥ (A *ᵥ W 0)) / (M 0 0) ^ 2 - M 0 0) := by
  have hM0_pos : 0 < M 0 0 := k1_posDef_entry_pos hM
  simp only [rhsM, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply, k1_inv_entry hM]
  congr 1
  congr 1
  have hsum : (∑ j : Fin n, (∑ l : Fin n, (M 0 0)⁻¹ * W 0 l * A l j) * W 0 j) * (M 0 0)⁻¹ =
      (W 0 ⬝ᵥ (A *ᵥ W 0)) / (M 0 0) ^ 2 := by
    have h1 : ∑ j : Fin n, (∑ l : Fin n, (M 0 0)⁻¹ * W 0 l * A l j) * W 0 j =
        (M 0 0)⁻¹ * (W 0 ⬝ᵥ (A *ᵥ W 0)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro j _
      have hAlj : A l j = A j l := by
        have := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j l) hA
        simpa [Matrix.transpose_apply] using this
      rw [hAlj]
      ring
    rw [h1]
    field_simp [hM0_pos.ne']
  exact hsum

/-- Derivative of `u ↦ w u ⬝ᵥ w u`. -/
private theorem dot_self_deriv {n : ℕ} {w : ℝ → Fin n → ℝ} {w' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hw : ∀ j, HasDerivWithinAt (fun u => w u j) (w' j) s t) :
    HasDerivWithinAt (fun u => w u ⬝ᵥ w u) (2 * (w' ⬝ᵥ w t)) s t := by
  have h : HasDerivWithinAt (fun u => ∑ j : Fin n, w u j * w u j)
      (∑ j : Fin n, (w' j * w t j + w t j * w' j)) s t := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact (hw j).mul (hw j)
  apply h.congr_deriv
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Derivative of `u ↦ w u ⬝ᵥ (A *ᵥ w u)` for symmetric `A`. -/
private theorem quad_self_deriv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    {w : ℝ → Fin n → ℝ} {w' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hw : ∀ j, HasDerivWithinAt (fun u => w u j) (w' j) s t) :
    HasDerivWithinAt (fun u => w u ⬝ᵥ (A *ᵥ w u)) (2 * (w' ⬝ᵥ (A *ᵥ w t))) s t := by
  have h : HasDerivWithinAt (fun u => ∑ i : Fin n, w u i * ∑ j : Fin n, A i j * w u j)
      (∑ i : Fin n, (w' i * (∑ j : Fin n, A i j * w t j) +
        w t i * (∑ j : Fin n, A i j * w' j))) s t := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply (hw i).mul
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact (hw j).const_mul (A i j)
  apply h.congr_deriv
  rw [Finset.sum_add_distrib]
  have hsym : (∑ i : Fin n, w t i * ∑ j : Fin n, A i j * w' j) =
      w' ⬝ᵥ (A *ᵥ w t) := by
    have h1 : w t ⬝ᵥ (A *ᵥ w') = w' ⬝ᵥ (A *ᵥ w t) := by
      rw [dot_mulVec_adjoint, hA, dotProduct_comm]
    simpa only [dotProduct, Matrix.mulVec] using h1
  have hfirst : (∑ i : Fin n, w' i * ∑ j : Fin n, A i j * w t j) = w' ⬝ᵥ (A *ᵥ w t) := by
    rfl
  rw [hfirst, hsym]
  ring

/-- For `k = 1`, `‖w(t)‖² ≥ exp(-4 t) * ‖w(0)‖²` for all `t ≥ 0` along any `IsSolution`. -/
theorem k1_w_norm_sq_exp_lower {n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t) * (W 0 0 ⬝ᵥ W 0 0) ≤ W t 0 ⬝ᵥ W t 0 := by
  have hAT : Aᵀ = A := (isHermitian_iff_isSymm.mp hA.isHermitian).eq
  let f (u : ℝ) := Real.exp (4 * u) * (W u 0 ⬝ᵥ W u 0)
  have hmon : MonotoneOn f (Ici 0) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => Real.exp (4 * u) * (4 * (M u 0 0)⁻¹ * (W u 0 ⬝ᵥ (A *ᵥ W u 0))))
    · intro u hu
      obtain ⟨hM, dW, _⟩ := sol u hu
      have hw (j : Fin n) : HasDerivWithinAt (fun s => W s 0 j)
          (2 * ((M u 0 0)⁻¹ * (A *ᵥ W u 0) j - W u 0 j)) (Ici 0) u := by
        have h0 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW 0) j
        exact h0.congr_deriv (by
          rw [Matrix.of_symm_apply, k1_rhsW_apply hAT (Matrix.of (W u)) hM j]
          rfl)
      have hdot := dot_self_deriv hw
      have he : HasDerivWithinAt (fun s : ℝ => Real.exp (4 * s))
          (Real.exp (4 * u) * 4) (Ici 0) u := by
        simpa using (((hasDerivWithinAt_id u (Ici 0)).const_mul (4 : ℝ)).exp)
      apply (he.mul hdot).congr_deriv
      have hdot_calc :
          (fun j => 2 * ((M u 0 0)⁻¹ * (A *ᵥ W u 0) j - W u 0 j)) ⬝ᵥ W u 0 =
          2 * (M u 0 0)⁻¹ * (W u 0 ⬝ᵥ (A *ᵥ W u 0)) - 2 * (W u 0 ⬝ᵥ W u 0) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hdot_calc]
      ring
    · intro u hu
      have hM : (Matrix.of (M u)).PosDef := (sol u hu).1
      have hM0_pos : 0 < M u 0 0 := k1_posDef_entry_pos hM
      have hS_nn : 0 ≤ W u 0 ⬝ᵥ (A *ᵥ W u 0) := by
        simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (W u 0)
      positivity
  have hle := hmon (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  dsimp only [f] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have hinv : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hinv, inv_mul_le_iff₀ hpos]
  exact hle

/-- For `k = 1`, `W 0 0 ≠ 0` is preserved for all `t ≥ 0`. -/
theorem k1_w_ne_zero {n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (sol : IsSolution τ A W M) (hw0 : W 0 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    W t 0 ≠ 0 := by
  have hpos0 : 0 < W 0 0 ⬝ᵥ W 0 0 := dotProduct_self_pos_of_ne_zero hw0
  have hlow := k1_w_norm_sq_exp_lower hA sol ht
  have hpost : 0 < W t 0 ⬝ᵥ W t 0 :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos0) hlow
  intro hzero
  rw [hzero] at hpost
  simp at hpost

/-- Main Part (b) derivative theorem: Exact `k = 1` derivative of `F3(W(t) 0, M(t) 0 0)`
directly from `IsSolution τ A W M` at any `t ≥ 0` with `W t 0 ≠ 0`. -/
theorem k1_F3_hasDerivWithinAt {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (hw : W t 0 ≠ 0) :
    let w := W t 0
    let m := M t 0 0
    let S := w ⬝ᵥ (A *ᵥ w)
    let T := S ^ ((1 : ℝ) / 3)
    let B := Real.sqrt (w ⬝ᵥ w)
    let X := (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
    HasDerivWithinAt (fun u => F3 A (W u 0) (M u 0 0))
      ((4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
        ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T))
      (Ici 0) t := by
  intro w m S T B X
  have hAT : Aᵀ = A := (isHermitian_iff_isSymm.mp hA.isHermitian).eq
  obtain ⟨hM, dW, dM⟩ := sol t ht
  have hm_pos : 0 < m := k1_posDef_entry_pos hM
  have hS_pos : 0 < S := by
    simpa only [S, star_trivial] using hA.dotProduct_mulVec_pos hw
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hS_pos _
  have hB2_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hB_sq : B ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hB2_pos.le
  have hT3 : T ^ 3 = S := by
    dsimp only [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
    norm_num
  have hT2 : T ^ 2 = S ^ ((2 : ℝ) / 3) := by
    dsimp only [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
    norm_num
  have hS_rpow_neg : S ^ ((1 : ℝ) / 3 - 1) = (T ^ 2)⁻¹ := by
    have hexp : (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) := by norm_num
    rw [hexp, Real.rpow_neg hS_pos.le, hT2]
  -- Pointwise equality `F3 A (W u 0) (M u 0 0) = 3 * m(u) * S(u)^(1/3) - (3/2) * m(u)^2 - w(u) ⬝ᵥ w(u)`
  have hfun_eq : (fun u => F3 A (W u 0) (M u 0 0)) =
      (fun u => 3 * M u 0 0 * (W u 0 ⬝ᵥ (A *ᵥ W u 0)) ^ ((1 : ℝ) / 3) -
        (3 / 2 : ℝ) * (M u 0 0) ^ 2 - W u 0 ⬝ᵥ W u 0) := by
    funext u
    have hSu : 0 ≤ W u 0 ⬝ᵥ (A *ᵥ W u 0) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (W u 0)
    exact F3_eq_simplified hSu (M u 0 0)
  rw [hfun_eq]
  -- Derivatives of `w(u)`, `m(u)`, `w(u) ⬝ᵥ w(u)`, `S(u)`, and `S(u)^(1/3)`
  let w' : Fin n → ℝ := fun j => 2 * (m⁻¹ * (A *ᵥ w) j - w j)
  have hw_deriv (j : Fin n) : HasDerivWithinAt (fun u => W u 0 j) (w' j) (Ici 0) t := by
    have h0 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW 0) j
    exact h0.congr_deriv (by
      rw [Matrix.of_symm_apply, k1_rhsW_apply hAT (Matrix.of (W t)) hM j]
      rfl)
  let m' : ℝ := τ⁻¹ * (S / m ^ 2 - m)
  have hm_deriv : HasDerivWithinAt (fun u => M u 0 0) m' (Ici 0) t := by
    have h0 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM 0) 0
    exact h0.congr_deriv (by
      rw [Matrix.of_symm_apply, k1_rhsM_apply hAT (Matrix.of (W t)) hM]
      rfl)
  have hdot_deriv := dot_self_deriv hw_deriv
  have hS_deriv := quad_self_deriv hAT hw_deriv
  have hT_deriv := hS_deriv.rpow_const (p := (1 : ℝ) / 3) (Or.inl hS_pos.ne')
  have hterm1 := (hm_deriv.const_mul (3 : ℝ)).mul hT_deriv
  have hterm2 := (hm_deriv.pow 2).const_mul (3 / 2 : ℝ)
  apply ((hterm1.sub hterm2).sub hdot_deriv).congr_deriv
  -- Simplify `w' ⬝ᵥ w` and `w' ⬝ᵥ (A *ᵥ w)`
  have hw'w : 2 * (w' ⬝ᵥ w) = (4 / m) * T ^ 3 - 4 * B ^ 2 := by
    rw [hT3, hB_sq]
    have hcalc : w' ⬝ᵥ w = 2 * m⁻¹ * S - 2 * (w ⬝ᵥ w) := by
      simp only [w', S, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hcalc]
    field_simp [hm_pos.ne']
    ring
  have hw'Aw : 2 * (w' ⬝ᵥ (A *ᵥ w)) = (4 / m) * X - 4 * T ^ 3 := by
    rw [hT3]
    have hcalc : w' ⬝ᵥ (A *ᵥ w) = 2 * m⁻¹ * X - 2 * S := by
      simp only [w', X, S, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hcalc]
    field_simp [hm_pos.ne']
    ring
  change 3 * m' * T + 3 * m * (2 * (w' ⬝ᵥ (A *ᵥ w)) * ((1 : ℝ) / 3) * S ^ ((1 : ℝ) / 3 - 1)) -
      (3 / 2 : ℝ) * (((2 : ℕ) : ℝ) * m ^ (2 - 1) * m') - 2 * (w' ⬝ᵥ w) =
    (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
      ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T)
  rw [hw'Aw, hw'w, hS_rpow_neg]
  rw [← k1_lyapunov_alg_identity hτ.ne' hm_pos.ne' hT_pos.ne' hB_pos.ne']
  dsimp only [m']
  rw [← hT3]
  norm_num
  field_simp [hτ.ne', hm_pos.ne', hT_pos.ne']
  ring

/-- Nonnegativity of the exact `k = 1` Lyapunov derivative for all `0 < τ ≤ 9 / 4`
(in particular all `0 < τ ≤ 1 / 2`), independent of the condition number of `A`. -/
theorem k1_F3_deriv_nonneg {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ 9 / 4)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {w : Fin n → ℝ} (hw : w ≠ 0) {m : ℝ} (hm : 0 < m) :
    let S := w ⬝ᵥ (A *ᵥ w)
    let T := S ^ ((1 : ℝ) / 3)
    let B := Real.sqrt (w ⬝ᵥ w)
    let X := (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
    0 ≤ (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
      ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) := by
  intro S T B X
  have hS_pos : 0 < S := by
    simpa only [S, star_trivial] using hA.dotProduct_mulVec_pos hw
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hS_pos _
  have hB2_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hT3 : T ^ 3 = S := by
    dsimp only [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
    norm_num
  have hCS : T ^ 6 ≤ B ^ 2 * X := by
    have h6 : T ^ 6 = S ^ 2 := by
      calc T ^ 6 = (T ^ 3) ^ 2 := by ring
        _ = S ^ 2 := by rw [hT3]
    rw [h6, Real.sq_sqrt hB2_pos.le]
    exact dotProduct_sq_le w (A *ᵥ w)
  exact k1_lyapunov_alg_nonneg hτ hτ_le hm hT_pos hB_pos hCS

/-- Global monotonicity of `F3(W(t) 0, M(t) 0 0)` on `[0, ∞)` for ANY `k = 1` solution
with `W 0 0 ≠ 0`, `A.PosDef`, and `0 < τ ≤ 9 / 4` (in particular all `0 < τ ≤ 1 / 2`). -/
theorem k1_F3_monotoneOn {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ 9 / 4)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (sol : IsSolution τ A W M) (hw0 : W 0 0 ≠ 0) :
    MonotoneOn (fun u => F3 A (W u 0) (M u 0 0)) (Ici 0) := by
  apply monotone_of_deriv_on_Ici
    (g := fun u =>
      let w := W u 0
      let m := M u 0 0
      let S := w ⬝ᵥ (A *ᵥ w)
      let T := S ^ ((1 : ℝ) / 3)
      let B := Real.sqrt (w ⬝ᵥ w)
      let X := (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
      (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
        ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T))
  · intro u hu
    exact k1_F3_hasDerivWithinAt hτ hA sol hu (k1_w_ne_zero hA sol hw0 hu)
  · intro u hu
    have hMu : (Matrix.of (M u)).PosDef := (sol u hu).1
    exact k1_F3_deriv_nonneg hτ hτ_le hA (k1_w_ne_zero hA sol hw0 hu)
      (k1_posDef_entry_pos hMu)

/-- Exact zero-dissipation characterization for `k = 1`: when `0 < τ < 9 / 4`, `A.PosDef`,
`w ≠ 0`, and `m > 0`, the exact `F3` dissipation vanishes if and only if `(w, m)` is an
equilibrium (`A *ᵥ w = m • w` and `w ⬝ᵥ w = m²`, equivalently `rhsW = 0 ∧ rhsM = 0`). -/
theorem k1_F3_deriv_eq_zero_iff {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 9 / 4)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {w : Fin n → ℝ} (hw : w ≠ 0) {m : ℝ} (hm : 0 < m) :
    let S := w ⬝ᵥ (A *ᵥ w)
    let T := S ^ ((1 : ℝ) / 3)
    let B := Real.sqrt (w ⬝ᵥ w)
    let X := (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
    ((4 / T ^ 2) * (X - T ^ 6 / B ^ 2) + 4 * (B - T ^ 2 / B) ^ 2 +
      ((m - T) ^ 2 / (τ * m ^ 2)) * (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) = 0) ↔
      (A *ᵥ w = m • w ∧ w ⬝ᵥ w = m ^ 2) := by
  intro S T B X
  have hS_pos : 0 < S := by
    simpa only [S, star_trivial] using hA.dotProduct_mulVec_pos hw
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hS_pos _
  have hB2_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hB_sq : B ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hB2_pos.le
  have hT3 : T ^ 3 = S := by
    dsimp only [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
    norm_num
  have hCS : T ^ 6 ≤ B ^ 2 * X := by
    have h6 : T ^ 6 = S ^ 2 := by
      calc T ^ 6 = (T ^ 3) ^ 2 := by ring
        _ = S ^ 2 := by rw [hT3]
    rw [h6, hB_sq]
    exact dotProduct_sq_le w (A *ᵥ w)
  constructor
  · intro hzero
    have h1_nn : 0 ≤ (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) := by
      apply mul_nonneg (by positivity)
      rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < B ^ 2)]
      linarith
    have h2_nn : 0 ≤ 4 * (B - T ^ 2 / B) ^ 2 := by positivity
    have hquad_pos : 0 < 3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T := by
      have hq : 3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T =
          3 * (m - T) ^ 2 + (9 - 4 * τ) * m * T := by ring
      rw [hq]
      have h9 : 0 < 9 - 4 * τ := by linarith
      have hmt : 0 < (9 - 4 * τ) * m * T := by positivity
      linarith [sq_nonneg (m - T)]
    have h3_nn : 0 ≤ ((m - T) ^ 2 / (τ * m ^ 2)) *
        (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) :=
      mul_nonneg (by positivity) hquad_pos.le
    have h1_eq : (4 / T ^ 2) * (X - T ^ 6 / B ^ 2) = 0 := by linarith
    have h2_eq : 4 * (B - T ^ 2 / B) ^ 2 = 0 := by linarith
    have h3_eq : ((m - T) ^ 2 / (τ * m ^ 2)) *
        (3 * (m ^ 2 + m * T + T ^ 2) - 4 * τ * m * T) = 0 := by linarith
    have hmT : m = T := by
      have hfac : (m - T) ^ 2 / (τ * m ^ 2) = 0 :=
        (mul_eq_zero.mp h3_eq).resolve_right hquad_pos.ne'
      have hsq : (m - T) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hfac).resolve_right (by positivity)
      linarith [sq_eq_zero_iff.mp hsq]
    have hBT : B ^ 2 = T ^ 2 := by
      have hsq : (B - T ^ 2 / B) ^ 2 = 0 := by linarith
      have hsub : B - T ^ 2 / B = 0 := sq_eq_zero_iff.mp hsq
      have heq : B = T ^ 2 / B := by linarith
      have hmul : B * B = T ^ 2 := (eq_div_iff hB_pos.ne').mp heq
      nlinarith
    have hX_eq : X = T ^ 4 := by
      have hsub : X - T ^ 6 / B ^ 2 = 0 :=
        (mul_eq_zero.mp h1_eq).resolve_left (by positivity)
      rw [hBT] at hsub
      have hdiv : T ^ 6 / T ^ 2 = T ^ 4 := by
        field_simp [hT_pos.ne']
      linarith
    have hww : w ⬝ᵥ w = m ^ 2 := by rw [← hB_sq, hBT, hmT]
    have hS_eq : S = m ^ 3 := by rw [← hT3, hmT]
    have hdiff_sq : (A *ᵥ w - m • w) ⬝ᵥ (A *ᵥ w - m • w) = 0 := by
      have hexp : (A *ᵥ w - m • w) ⬝ᵥ (A *ᵥ w - m • w) =
          X - 2 * m * S + m ^ 2 * (w ⬝ᵥ w) := by
        simp only [X, S, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm (A *ᵥ w) w]
        ring
      rw [hexp, hX_eq, hS_eq, hww, hmT]
      ring
    have hAw : A *ᵥ w = m • w := by
      ext j
      have hj : ((A *ᵥ w - m • w) j) * ((A *ᵥ w - m • w) j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp hdiff_sq
          j (Finset.mem_univ j)
      have h0 : (A *ᵥ w - m • w) j = 0 := mul_self_eq_zero.mp hj
      simpa [Pi.sub_apply, sub_eq_zero] using h0
    exact ⟨hAw, hww⟩
  · rintro ⟨hAw, hww⟩
    have hS_eq : S = m ^ 3 := by
      dsimp only [S]
      rw [hAw, dotProduct_smul, smul_eq_mul, hww]
      ring
    have hT_eq : T = m := by
      have h3 : T ^ 3 = m ^ 3 := by rw [hT3, hS_eq]
      have hfac : (T - m) * (T ^ 2 + T * m + m ^ 2) = 0 := by linarith
      have hpos : 0 < T ^ 2 + T * m + m ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
    have hB_eq : B = m := by
      dsimp only [B]
      rw [hww, Real.sqrt_sq hm.le]
    have hX_eq : X = m ^ 4 := by
      dsimp only [X]
      rw [hAw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hww]
      ring
    rw [hT_eq, hB_eq, hX_eq]
    field_simp [hτ.ne', hm.ne']
    ring

end HebbianUniformBounds
