import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-!
# Global Quartic Coercivity, Barbalat-MVT Lemma, and Interior Omega-Limit Equilibria

Directly from `OMA.S_aist_hebbian_antihebbian_global_stability.IsSolution`, for ALL `k n : ℕ`,
ALL `A : Matrix (Fin n) (Fin n) ℝ` with `A.PosDef`, and ALL `0 < τ < 1 / 2`:

1. **Global quartic Lyapunov function `V_tau`**:
   `V_tau τ A W M = (1/2) tr(M W A Wᵀ) - (1/2) tr(M² W Wᵀ) + (1/8) tr(M⁴) - (1/(4(1-2τ))) ‖W Wᵀ - M²‖_F²`
   is monotone nondecreasing on `[0, ∞)` with derivative
   `V_tau_deriv τ A W M = (1/2) ‖M W'‖_F² + (τ/2) tr(M' M M' M) + (2/(1-2τ)) ‖W Wᵀ - M²‖_F² ≥ 0`,
   which vanishes iff `rhsW A W M = 0 ∧ rhsM τ A W M = 0`.
2. **Explicit global coercivity and finite limit**:
   Directly from the cone identity `V_tau_eq_cone_form` and elementary Frobenius-square bounds,
   `V_tau` satisfies a uniform coercive upper bound yielding:
   - `V_tau_bounded_above` and `V_tau_tendsto_limit` (`V_tau(t) → Vlim` as `t → ∞`),
   - `solution_uniform_frobSq_bounds`, `solution_uniform_entry_bounds`, and
     `solution_uniform_poly_rhs_bounds` (uniform bounds on `W(t)`, `M(t)`, `M(t) W'(t)`, and
     `M(t) M'(t) M(t)` for all `t ≥ 0`),
   - `exists_omega_limit_point` (nonemptiness of the omega-limit set by Bolzano-Weierstrass).
3. **Elementary Barbalat-MVT interior omega-limit theorem**:
   - `omega_limit_posDef_is_equilibrium`: EVERY cluster point `(Wst, Mst)` along `t_seq → ∞`
     with `(Matrix.of Mst).PosDef` satisfies
     `rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0`,
     `rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0`, and
     `((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1`.
   - `tendsto_posDef_is_equilibrium`: immediate corollary for convergent trajectories with
     positive definite limit `Mst`.
   - `uniform_lower_bound_omega_limit_is_equilibrium` and
     `uniform_lower_bound_exists_equilibrium_omega_limit`: if `M(t) ≥ ε I` uniformly on `[0, ∞)`
     for some `ε > 0`, then the omega-limit set is nonempty and EVERY omega-limit point is
     positive definite and an equilibrium with orthonormal filters.
-/

namespace HebbianBarbalatEquilibria

open Matrix Set Filter Topology
open scoped MatrixOrder
open OMA.S_aist_hebbian_antihebbian_global_stability

/-! ### Part 1: Frobenius norm squared and exact quartic Lyapunov function `V_tau` -/

/-- Squared Frobenius norm of a real matrix, defined via trace `tr(X * Xᵀ)`. -/
def frobSq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  (X * Xᵀ).trace

theorem frobSq_eq_sum {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq X = ∑ i : Fin a, ∑ j : Fin b, (X i j) ^ 2 := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frobSq_nonneg {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobSq X := by
  rw [frobSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem frobSq_eq_zero_iff {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq X = 0 ↔ X = 0 := by
  rw [frobSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (X i j)).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (X i j)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

theorem frobSq_symm {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ} (hX : Xᵀ = X) :
    frobSq X = (X * X).trace := by
  simp only [frobSq, hX]

theorem frobSq_transpose {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq Xᵀ = frobSq X := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.sum_comm]
  rfl

theorem frobSq_smul {a b : ℕ} (c : ℝ) (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq (c • X) = c ^ 2 * frobSq X := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

theorem frobSq_add_le {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) :
    frobSq (X + Y) ≤ 2 * frobSq X + 2 * frobSq Y := by
  rw [frobSq_eq_sum, frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro j _
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (X i j - Y i j)]

theorem frobSq_sub_le {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) :
    frobSq (X - Y) ≤ 2 * frobSq X + 2 * frobSq Y := by
  have h : X - Y = X + (-1 : ℝ) • Y := by
    ext i j; simp [sub_eq_add_neg]
  rw [h]
  calc frobSq (X + (-1 : ℝ) • Y)
      ≤ 2 * frobSq X + 2 * frobSq ((-1 : ℝ) • Y) := frobSq_add_le X ((-1 : ℝ) • Y)
    _ = 2 * frobSq X + 2 * frobSq Y := by rw [frobSq_smul]; ring

theorem frobSq_mul_le {a b c : ℕ}
    (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ) :
    frobSq (X * Y) ≤ frobSq X * frobSq Y := by
  rw [frobSq_eq_sum, frobSq_eq_sum, frobSq_eq_sum]
  have hY : (∑ l : Fin b, ∑ j : Fin c, (Y l j) ^ 2) =
      ∑ j : Fin c, ∑ l : Fin b, (Y l j) ^ 2 := Finset.sum_comm
  rw [hY, Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  simp only [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => X i l) (fun l => Y l j)

theorem sq_entry_le_frobSq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    (X i j) ^ 2 ≤ frobSq X := by
  rw [frobSq_eq_sum]
  exact le_trans
    (Finset.single_le_sum (fun j' _ => sq_nonneg (X i j')) (Finset.mem_univ j))
    (Finset.single_le_sum
      (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (X i' j')) (Finset.mem_univ i))

theorem abs_entry_le_frobSq_add_one {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ)
    (i : Fin a) (j : Fin b) :
    |X i j| ≤ frobSq X + 1 := by
  have h1 := sq_entry_le_frobSq X i j
  have h2 : |X i j| ≤ (X i j) ^ 2 + 1 := by
    nlinarith [sq_abs (X i j), sq_nonneg (|X i j| - 1 / 2)]
  linarith

theorem frobSq_one (k : ℕ) : frobSq (1 : Matrix (Fin k) (Fin k) ℝ) = (k : ℝ) := by
  simp [frobSq]

/-- Weighted Young inequality for traces of symmetric matrices:
`d * tr(X * Y) ≤ c * frobSq X + (d² / (4 * c)) * frobSq Y` for all `c > 0`. -/
theorem mul_trace_symm_le {k : ℕ} {X Y : Matrix (Fin k) (Fin k) ℝ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    d * (X * Y).trace ≤ c * frobSq X + (d ^ 2 / (4 * c)) * frobSq Y := by
  let Z := (2 * c) • X - d • Y
  have hZT : Zᵀ = Z := by
    simp only [Z, Matrix.transpose_sub, Matrix.transpose_smul, hX, hY]
  have hnn : 0 ≤ frobSq Z := frobSq_nonneg Z
  rw [frobSq_symm hZT] at hnn
  have hexp : (Z * Z).trace =
      4 * c ^ 2 * frobSq X - 4 * c * d * (X * Y).trace + d ^ 2 * frobSq Y := by
    have hYX : (Y * X).trace = (X * Y).trace := Matrix.trace_mul_comm Y X
    simp only [Z, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hYX, frobSq_symm hX, frobSq_symm hY]
    ring
  rw [hexp] at hnn
  have h4c : 0 < 4 * c := by positivity
  have hmul : 4 * c * (d * (X * Y).trace) ≤ 4 * c * (c * frobSq X + (d ^ 2 / (4 * c)) * frobSq Y) := by
    have hrhs : 4 * c * (c * frobSq X + (d ^ 2 / (4 * c)) * frobSq Y) =
        4 * c ^ 2 * frobSq X + d ^ 2 * frobSq Y := by
      field_simp [hc.ne']
    linarith
  exact le_of_mul_le_mul_left hmul h4c

/-- Nonnegativity of `tr(Q * M * Q * M)` for symmetric `Q` and positive definite `M`. -/
theorem trace_symm_mul_posDef_sq_nonneg {k : ℕ}
    {M Q : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hQ : Qᵀ = Q) :
    0 ≤ (Q * M * Q * M).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  have hM_eq : M = Bᵀ * B := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have htr : (Q * M * Q * M).trace = frobSq (B * Q * Bᵀ) := by
    have hsym : (B * Q * Bᵀ)ᵀ = B * Q * Bᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
    rw [frobSq_symm hsym, hM_eq]
    calc (Q * (Bᵀ * B) * Q * (Bᵀ * B)).trace
        = ((Q * Bᵀ * B * Q * Bᵀ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Q * Bᵀ * B * Q * Bᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (B * Q * Bᵀ * (B * Q * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact frobSq_nonneg _

theorem trace_symm_mul_posDef_sq_eq_zero_iff {k : ℕ}
    {M Q : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hQ : Qᵀ = Q) :
    (Q * M * Q * M).trace = 0 ↔ Q = 0 := by
  constructor
  · intro h0
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
    have hM_eq : M = Bᵀ * B := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    have hsym : (B * Q * Bᵀ)ᵀ = B * Q * Bᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
    have htr : (Q * M * Q * M).trace = frobSq (B * Q * Bᵀ) := by
      rw [frobSq_symm hsym, hM_eq]
      calc (Q * (Bᵀ * B) * Q * (Bᵀ * B)).trace
          = ((Q * Bᵀ * B * Q * Bᵀ) * B).trace := by simp only [Matrix.mul_assoc]
        _ = (B * (Q * Bᵀ * B * Q * Bᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (B * Q * Bᵀ * (B * Q * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, frobSq_eq_zero_iff] at h0
    have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have hdetB : IsUnit B.det := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_transpose] at hdetM
      exact isUnit_of_mul_isUnit_left hdetM
    have hdetBT : IsUnit (Bᵀ).det := by rwa [Matrix.det_transpose]
    have hinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdetB
    have hinvBT : Bᵀ * (Bᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Bᵀ hdetBT
    calc Q = 1 * Q * 1 := by simp
      _ = (B⁻¹ * B) * Q * (Bᵀ * (Bᵀ)⁻¹) := by rw [hinvB, hinvBT]
      _ = B⁻¹ * (B * Q * Bᵀ) * (Bᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * 0 * (Bᵀ)⁻¹ := by rw [h0]
      _ = 0 := by simp
  · rintro rfl
    simp

/-- The `τ`-independent quartic base polynomial:
`W2(W, M) = (1/2) tr(M W A Wᵀ) - (1/2) tr(M² W Wᵀ) + (1/8) tr(M⁴)`. -/
noncomputable def W2 {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace -
  (1 / 2 : ℝ) * (M * M * W * Wᵀ).trace +
  (1 / 8 : ℝ) * (M * M * M * M).trace

/-- The exact global quartic Lyapunov function for `0 < τ < 1/2`:
`V_tau(W, M) = W2(W, M) - (1 / (4 * (1 - 2 * τ))) * ‖W Wᵀ - M²‖_F²`. -/
noncomputable def V_tau {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  W2 A W M - (1 / (4 * (1 - 2 * τ))) * frobSq (W * Wᵀ - M * M)

/-- The exact dissipation rate `d/dt V_tau(W, M)` along solutions. -/
noncomputable def V_tau_deriv {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  let P := rhsW A W M
  let Q := rhsM τ A W M
  let D := W * Wᵀ - M * M
  (1 / 2 : ℝ) * frobSq (M * P) +
  (τ / 2 : ℝ) * (Q * M * Q * M).trace +
  (2 / (1 - 2 * τ)) * frobSq D

/-- Exact cone reformulation of `V_tau(W, M)` for `1 - 2 * τ ≠ 0` and symmetric `M`. -/
theorem V_tau_eq_cone_form {k n : ℕ} {τ : ℝ} (hτ : 1 - 2 * τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hMT : Mᵀ = M) :
    V_tau τ A W M =
      (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace -
      (1 / (4 * (1 - 2 * τ))) * frobSq (W * Wᵀ - (2 * τ) • (M * M)) -
      ((1 + 4 * τ) / 8 : ℝ) * frobSq (M * M) := by
  have hD_sym : (W * Wᵀ - M * M)ᵀ = W * Wᵀ - M * M := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hMT]
  have hC_sym : (W * Wᵀ - (2 * τ) • (M * M))ᵀ = W * Wᵀ - (2 * τ) • (M * M) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMT]
  have hM2_sym : (M * M)ᵀ = M * M := by simp only [Matrix.transpose_mul, hMT]
  unfold V_tau W2
  rw [frobSq_symm hD_sym, frobSq_symm hC_sym, frobSq_symm hM2_sym]
  have hcyc : (W * (Wᵀ * (M * M))).trace = (M * (M * (W * Wᵀ))).trace := by
    calc (W * (Wᵀ * (M * M))).trace
        = ((W * Wᵀ) * (M * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * M) * (W * Wᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (M * (M * (W * Wᵀ))).trace := by simp only [Matrix.mul_assoc]
  have h1 : ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)).trace =
      (W * (Wᵀ * (W * Wᵀ))).trace - 2 * (M * (M * (W * Wᵀ))).trace +
        (M * (M * (M * M))).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, hcyc]
    ring
  have h2 : ((W * Wᵀ - (2 * τ) • (M * M)) * (W * Wᵀ - (2 * τ) • (M * M))).trace =
      (W * (Wᵀ * (W * Wᵀ))).trace - 4 * τ * (M * (M * (W * Wᵀ))).trace +
        4 * τ ^ 2 * (M * (M * (M * M))).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, hcyc]
    ring
  rw [h1, h2]
  simp only [Matrix.mul_assoc]
  field_simp [hτ]
  ring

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

/-- Polynomial identity `M * rhsW A W M = 2 • (W * A - M * W)` for positive definite `M`. -/
theorem mul_rhsW_eq_poly {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M * rhsW A W M = (2 : ℝ) • (W * A - M * W) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  simp only [rhsW, Matrix.mul_smul, Matrix.mul_sub]
  have hL : M * (M⁻¹ * W * A) = W * A := by
    simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
  rw [hL]

/-- Polynomial identity `M * rhsM τ A W M * M = τ⁻¹ • (W * A * Wᵀ - M * M * M)` for `τ ≠ 0`
and positive definite `M`. -/
theorem mul_rhsM_mul_eq_poly {k n : ℕ} {τ : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M * rhsM τ A W M * M = τ⁻¹ • (W * A * Wᵀ - M * M * M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  simp only [rhsM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M = W * A * Wᵀ := by
    calc M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M
        = (M * M⁻¹) * W * A * Wᵀ * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = W * A * Wᵀ := by rw [hMMinv, hMinvM, Matrix.one_mul, Matrix.mul_one]
  rw [hL]

private theorem W2_deriv_algebraic {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    (1 / 2 : ℝ) * (Q * W * A * Wᵀ + M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
    (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ + M * M * (P * Wᵀ + W * Pᵀ)).trace +
    (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      (1 / 2 : ℝ) * frobSq (M * P) +
      (τ / 2 : ℝ) * (Q * M * Q * M).trace -
      (1 / 2 : ℝ) * ((Q * M + M * Q) * D).trace := by
  intro P Q D
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMP : M * P = (2 : ℝ) • (W * A - M * W) := mul_rhsW_eq_poly A W hM
  have hWAWT : W * A * Wᵀ = M * M * M + τ • (M * Q * M) := by
    have h1 : τ • (M * Q * M) = W * A * Wᵀ - M * M * M := by
      rw [mul_rhsM_mul_eq_poly A W hM, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    ext i j
    have hij := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h1
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  have hP1 : (M * W * A * Pᵀ).trace = (M * P * A * Wᵀ).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, hMT]
    calc (P * (A * (Wᵀ * M))).trace
        = ((P * A * Wᵀ) * M).trace := by simp only [Matrix.mul_assoc]
      _ = (M * (P * A * Wᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (M * P * A * Wᵀ).trace := by simp only [Matrix.mul_assoc]
  have hP2 : (M * M * (W * Pᵀ)).trace = (M * M * (P * Wᵀ)).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMT]
    rw [Matrix.trace_mul_comm]
  have hP_sum : (1 / 2 : ℝ) * (M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
      (1 / 2 : ℝ) * (M * M * (P * Wᵀ + W * Pᵀ)).trace = (1 / 2 : ℝ) * frobSq (M * P) := by
    have hMP_frob : frobSq (M * P) = 2 * ((M * P * A * Wᵀ).trace - (M * M * (P * Wᵀ)).trace) := by
      unfold frobSq
      have hMPT : (M * P)ᵀ = (2 : ℝ) • (A * Wᵀ - Wᵀ * M) := by
        rw [hMP]
        simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA, hMT]
      rw [hMPT, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub]
      congr 1
      have hM2 : (M * P * (Wᵀ * M)).trace = (M * M * (P * Wᵀ)).trace := by
        calc (M * P * (Wᵀ * M)).trace
            = ((M * P * Wᵀ) * M).trace := by simp only [Matrix.mul_assoc]
          _ = (M * (M * P * Wᵀ)).trace := Matrix.trace_mul_comm _ _
          _ = (M * M * (P * Wᵀ)).trace := by simp only [Matrix.mul_assoc]
      rw [hM2]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hP1, hP2, hMP_frob]
    ring
  have hM4_deriv : (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      4 * (Q * M * M * M).trace := by
    simp only [Matrix.add_mul, Matrix.trace_add]
    have c2 : (M * Q * M * M).trace = (Q * M * M * M).trace := by
      calc (M * Q * M * M).trace = (M * (Q * M * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M * M * M).trace := Matrix.trace_mul_comm _ _
    have c3 : (M * M * Q * M).trace = (Q * M * M * M).trace := by
      calc (M * M * Q * M).trace = ((M * M) * (Q * M)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * M) * (M * M)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * M * M * M).trace := by simp only [Matrix.mul_assoc]
    have c4 : (M * M * M * Q).trace = (Q * M * M * M).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [c2, c3, c4]
    ring
  have hQ_WAWT : (Q * W * A * Wᵀ).trace =
      (Q * M * M * M).trace + τ * (Q * M * Q * M).trace := by
    have h1 : Q * W * A * Wᵀ = Q * (W * A * Wᵀ) := by simp only [Matrix.mul_assoc]
    rw [h1, hWAWT, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have hQ_WWT : ((Q * M + M * Q) * W * Wᵀ).trace =
      2 * (Q * M * M * M).trace + ((Q * M + M * Q) * D).trace := by
    have hWWT : W * Wᵀ = M * M + D := by
      dsimp only [D]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    have h1 : (Q * M + M * Q) * W * Wᵀ = (Q * M + M * Q) * (W * Wᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hWWT, Matrix.mul_add, Matrix.trace_add]
    congr 1
    rw [Matrix.add_mul, Matrix.trace_add]
    have c2 : (M * Q * (M * M)).trace = (Q * M * M * M).trace := by
      calc (M * Q * (M * M)).trace = (M * (Q * M * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M * M * M).trace := Matrix.trace_mul_comm _ _
    simp only [Matrix.mul_assoc] at c2 ⊢
    rw [c2]
    ring
  have hL_split : (1 / 2 : ℝ) * (Q * W * A * Wᵀ + M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
      (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ + M * M * (P * Wᵀ + W * Pᵀ)).trace +
      (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      ((1 / 2 : ℝ) * (M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
       (1 / 2 : ℝ) * (M * M * (P * Wᵀ + W * Pᵀ)).trace) +
      ((1 / 2 : ℝ) * (Q * W * A * Wᵀ).trace -
       (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ).trace +
       (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace) := by
    simp only [Matrix.trace_add]
    ring
  rw [hL_split, hP_sum, hQ_WAWT, hQ_WWT, hM4_deriv]
  ring

private theorem W2_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt * Wtᵀ - Mt * Mt
    HasDerivWithinAt (fun u => W2 A (Matrix.of (W u)) (Matrix.of (M u)))
      ((1 / 2 : ℝ) * frobSq (Mt * P) +
       (τ / 2 : ℝ) * (Q * Mt * Q * Mt).trace -
       (1 / 2 : ℝ) * ((Q * Mt + Mt * Q) * D).trace) (Ici 0) t := by
  intro Wt Mt P Q D
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hXA (a b) : HasDerivWithinAt (fun u => (X u * A) a b) ((P * A) a b) (Ici 0) t := by
    simpa using mul_entry_deriv (U := X) (V := fun _ => A) (V' := 0) hx
      (fun i j => hasDerivWithinAt_const t (Ici 0) (A i j)) a b
  have hYXA (a b) := mul_entry_deriv (U := Y) (V := fun u => X u * A) hy hXA a b
  have h1_mat (a b) := mul_entry_deriv (U := fun u => Y u * (X u * A))
    (V := fun u => (X u)ᵀ) (V' := Pᵀ) hYXA (fun i j => hx j i) a b
  have h1 : HasDerivWithinAt (fun u => (Y u * X u * A * (X u)ᵀ).trace)
      (Q * Wt * A * Wtᵀ + Mt * P * A * Wtᵀ + Mt * Wt * A * Pᵀ).trace (Ici 0) t := by
    have ht1 := trace_deriv h1_mat
    convert ht1 using 1
    · funext u; simp only [Matrix.mul_assoc]
    · simp only [Matrix.add_mul, Matrix.mul_assoc]; rfl
  have hY2 (a b) := mul_entry_deriv (U := Y) (V := Y) hy hy a b
  have hXXT (a b) := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
    hx (fun i j => hx j i) a b
  have h2_mat (a b) := mul_entry_deriv (U := fun u => Y u * Y u)
    (V := fun u => X u * (X u)ᵀ) hY2 hXXT a b
  have h2 : HasDerivWithinAt (fun u => (Y u * Y u * X u * (X u)ᵀ).trace)
      ((Q * Mt + Mt * Q) * Wt * Wtᵀ + Mt * Mt * (P * Wtᵀ + Wt * Pᵀ)).trace (Ici 0) t := by
    have ht2 := trace_deriv h2_mat
    convert ht2 using 1
    · funext u; simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]; rfl
  have hY3 (a b) := mul_entry_deriv (U := fun u => Y u * Y u) (V := Y) hY2 hy a b
  have hY4 (a b) := mul_entry_deriv (U := fun u => Y u * Y u * Y u) (V := Y) hY3 hy a b
  have h3 := trace_deriv hY4
  have hW2 := ((h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))).add
    (h3.const_mul (1 / 8 : ℝ))
  exact hW2.congr_deriv (W2_deriv_algebraic τ hτ.ne' A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq Wt Mt hM)

private theorem defect_D_deriv_algebraic {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    (P * Wᵀ + W * Pᵀ) - (Q * M + M * Q) =
      (-4 : ℝ) • D - (1 - 2 * τ) • (Q * M + M * Q) := by
  intro P Q D
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : P * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
    simp only [P, rhsW, Matrix.smul_mul, Matrix.sub_mul]
  have h2 : W * Pᵀ = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - W * Wᵀ) := by
    simp only [P, rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
  have h3 : (2 * τ) • (Q * M) = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - M * M) := by
    simp only [Q, rhsM, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.sub_mul, hMinvM]
  have h4 : (2 * τ) • (M * Q) = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - M * M) := by
    simp only [Q, rhsM, Matrix.mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = W * A * Wᵀ * M⁻¹ := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  ext i j
  have e1 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h1
  have e2 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h2
  have e3 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h3
  have e4 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h4
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3 e4 ⊢
  dsimp only [D]
  simp only [Matrix.sub_apply]
  linarith

/-- Exact global quartic Lyapunov derivative along every `IsSolution τ A W M` (`0 < τ < 1/2`). -/
theorem V_tau_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u)))
      (V_tau_deriv τ A (Matrix.of (W t)) (Matrix.of (M t))) (Ici 0) t := by
  let Wt := Matrix.of (W t)
  let Mt := Matrix.of (M t)
  let P := rhsW A Wt Mt
  let Q := rhsM τ A Wt Mt
  let D := Wt * Wtᵀ - Mt * Mt
  have h12 : 1 - 2 * τ ≠ 0 := by linarith
  have hW2 := W2_hasDerivWithinAt hτ hA sol ht
  obtain ⟨hM, dW, dM⟩ := sol t ht
  have hMT : Mtᵀ = Mt := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let Df (u : ℝ) := X u * (X u)ᵀ - Y u * Y u
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hDf (a b) : HasDerivWithinAt (fun u => Df u a b)
      (((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) a b) (Ici 0) t := by
    have h1 := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
      hx (fun i j => hx j i) a b
    have h2 := mul_entry_deriv (U := Y) (V := Y) hy hy a b
    exact h1.sub h2
  have hDf2_mat (a b) := mul_entry_deriv (U := Df) (V := fun u => (Df u)ᵀ)
    (V' := ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ)
    hDf (fun i j => hDf j i) a b
  have hDf2 : HasDerivWithinAt (fun u => frobSq (Df u))
      ((((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) * Dᵀ +
        D * ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ)).trace (Ici 0) t :=
    trace_deriv hDf2_mat
  have hV := hW2.sub (hDf2.const_mul (1 / (4 * (1 - 2 * τ))))
  apply hV.congr_deriv
  have hD_sym : Dᵀ = D := by
    simp only [D, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hMT]
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hD' := defect_D_deriv_algebraic τ hτ.ne' A hA_sym Wt Mt hM
  have hMinvT : (Mt⁻¹)ᵀ = Mt⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD'_sym : ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ =
      (P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMT, hQT, add_comm]
  have hD2_tr : (((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) * Dᵀ +
      D * ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ).trace =
      -8 * frobSq D - 2 * (1 - 2 * τ) * ((Q * Mt + Mt * Q) * D).trace := by
    have hD'eq : P * Wtᵀ + Wt * Pᵀ - (Q * Mt + Mt * Q) =
        (-4 : ℝ) • D - (1 - 2 * τ) • (Q * Mt + Mt * Q) := hD'
    rw [hD_sym, hD'_sym, Matrix.trace_add, Matrix.trace_mul_comm D, hD'eq]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      frobSq_symm hD_sym]
    ring
  unfold V_tau_deriv
  dsimp only [Wt, Mt, P, Q, D] at hD2_tr ⊢
  rw [hD2_tr]
  field_simp [h12]
  ring

/-- Nonnegativity of `V_tau_deriv` at every `(W, M)` with `M.PosDef` (`0 < τ < 1/2`). -/
theorem V_tau_deriv_nonneg {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    0 ≤ V_tau_deriv τ A W M := by
  unfold V_tau_deriv
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hQT : (rhsM τ A W M)ᵀ = rhsM τ A W M := by
    simp only [rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : 0 ≤ (1 / 2 : ℝ) * frobSq (M * rhsW A W M) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  have h2 : 0 ≤ (τ / 2 : ℝ) * (rhsM τ A W M * M * rhsM τ A W M * M).trace :=
    mul_nonneg (by positivity) (trace_symm_mul_posDef_sq_nonneg hM hQT)
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h3 : 0 ≤ (2 / (1 - 2 * τ)) * frobSq (W * Wᵀ - M * M) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  linarith

/-- Global monotonicity of `V_tau` on `[0, ∞)` along every `IsSolution τ A W M`. -/
theorem V_tau_monotoneOn {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    MonotoneOn (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u))) (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ ht => (V_tau_hasDerivWithinAt hτ hτ_lt hA sol ht).continuousWithinAt)
    (fun _ ht => (V_tau_hasDerivWithinAt hτ hτ_lt hA sol (interior_subset ht)).mono interior_subset)
    (fun t ht => V_tau_deriv_nonneg hτ hτ_lt hA (sol t (interior_subset ht)).1)

/-- At any equilibrium `(W, M)` with `M.PosDef`, `W * Wᵀ = M * M` and the neural filters
`F = M⁻¹ * W` have orthonormal rows (`F * Fᵀ = 1`). -/
theorem equilibrium_filters_orthonormal {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (hW0 : rhsW A W M = 0) (hM0 : rhsM τ A W M = 0) :
    W * Wᵀ = M * M ∧ (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWA : M⁻¹ * W * A = W := by
    have := congrArg ((2 : ℝ)⁻¹ • ·) hW0
    exact sub_eq_zero.mp (by simpa [rhsW, smul_smul] using this)
  have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    have := congrArg (τ • ·) hM0
    exact sub_eq_zero.mp (by simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ.ne'] using this)
  have hWW_inv : W * Wᵀ * M⁻¹ = M := by rwa [hWA] at hMA
  have hWW : W * Wᵀ = M * M := by
    calc W * Wᵀ = (W * Wᵀ) * 1 := by simp
      _ = (W * Wᵀ) * (M⁻¹ * M) := by rw [hMinvM]
      _ = (W * Wᵀ * M⁻¹) * M := by simp only [Matrix.mul_assoc]
      _ = M * M := by rw [hWW_inv]
  refine ⟨hWW, ?_⟩
  calc (M⁻¹ * W) * (M⁻¹ * W)ᵀ
      = M⁻¹ * (W * Wᵀ * M⁻¹) := by
          simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [hWW_inv]
    _ = 1 := hMinvM

/-- Strict Lyapunov characterization: `V_tau_deriv τ A W M = 0` iff `(W, M)` is an equilibrium. -/
theorem V_tau_deriv_eq_zero_iff {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    V_tau_deriv τ A W M = 0 ↔ rhsW A W M = 0 ∧ rhsM τ A W M = 0 := by
  unfold V_tau_deriv
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hQT : (rhsM τ A W M)ᵀ = rhsM τ A W M := by
    simp only [rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h1 : 0 ≤ (1 / 2 : ℝ) * frobSq (M * rhsW A W M) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  have h2 : 0 ≤ (τ / 2 : ℝ) * (rhsM τ A W M * M * rhsM τ A W M * M).trace :=
    mul_nonneg (by positivity) (trace_symm_mul_posDef_sq_nonneg hM hQT)
  have h3 : 0 ≤ (2 / (1 - 2 * τ)) * frobSq (W * Wᵀ - M * M) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  constructor
  · intro h0
    have h10 : (1 / 2 : ℝ) * frobSq (M * rhsW A W M) = 0 := by linarith
    have h20 : (τ / 2 : ℝ) * (rhsM τ A W M * M * rhsM τ A W M * M).trace = 0 := by linarith
    have hMP0 : M * rhsW A W M = 0 := (frobSq_eq_zero_iff _).mp (by linarith)
    have hQ0 : rhsM τ A W M = 0 := (trace_symm_mul_posDef_sq_eq_zero_iff hM hQT).mp
      ((mul_eq_zero.mp h20).resolve_left (by positivity))
    have hP0 : rhsW A W M = 0 := by
      calc rhsW A W M = (1 : Matrix (Fin k) (Fin k) ℝ) * rhsW A W M := by simp
        _ = (M⁻¹ * M) * rhsW A W M := by rw [hMinvM]
        _ = M⁻¹ * (M * rhsW A W M) := by rw [Matrix.mul_assoc]
        _ = M⁻¹ * (0 : Matrix (Fin k) (Fin n) ℝ) := by rw [hMP0]
        _ = 0 := by simp
    exact ⟨hP0, hQ0⟩
  · rintro ⟨hP0, hQ0⟩
    have hD0 : W * Wᵀ - M * M = 0 :=
      sub_eq_zero.mpr (equilibrium_filters_orthonormal hτ hM hP0 hQ0).1
    simp only [hP0, hQ0, hD0, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
      (frobSq_eq_zero_iff 0).mpr rfl]
    ring

/-! ### Part 2: Explicit global coercivity, finite limit of `V_tau`, and uniform bounds -/

/-- Elementary upper bound constant for the quadratic form of any real matrix `A`. -/
noncomputable def quadUpperConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  1 + ∑ i : Fin n, ∑ j : Fin n, |A i j|

theorem quadUpperConst_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 < quadUpperConst A := by
  unfold quadUpperConst
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  linarith

theorem quadForm_le_quadUpperConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ quadUpperConst A * (x ⬝ᵥ x) := by
  let L := quadUpperConst A
  have hrow (i : Fin n) : ∑ j : Fin n, |A i j| ≤ L := by
    have h1 : ∑ j : Fin n, |A i j| ≤ ∑ i' : Fin n, ∑ j : Fin n, |A i' j| :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg (A i' j))
        (Finset.mem_univ i)
    dsimp only [L, quadUpperConst]
    linarith
  have hcol (j : Fin n) : ∑ i : Fin n, |A i j| ≤ L := by
    have h1 : ∑ i : Fin n, |A i j| ≤ ∑ j' : Fin n, ∑ i : Fin n, |A i j'| :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun i _ => abs_nonneg (A i j'))
        (Finset.mem_univ j)
    rw [Finset.sum_comm] at h1
    dsimp only [L, quadUpperConst]
    linarith
  have hdot : x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hpt (i j : Fin n) :
      A i j * x i * x j ≤ (1 / 2 : ℝ) * (|A i j| * (x i) ^ 2 + |A i j| * (x j) ^ 2) := by
    have h1 : A i j * x i * x j ≤ |A i j * x i * x j| := le_abs_self _
    have h2 : |A i j * x i * x j| = |A i j| * (|x i| * |x j|) := by
      rw [abs_mul, abs_mul, mul_assoc]
    have h3 : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
      nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
    have h4 : |A i j| * (|x i| * |x j|) ≤ |A i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n, |A i j| * (x i) ^ 2 ≤ L * (x ⬝ᵥ x) := by
    have heq : ∑ i : Fin n, ∑ j : Fin n, |A i j| * (x i) ^ 2 =
        ∑ i : Fin n, (∑ j : Fin n, |A i j|) * (x i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
    rw [heq, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hrow i) (mul_self_nonneg (x i))
  have hsum2 : ∑ i : Fin n, ∑ j : Fin n, |A i j| * (x j) ^ 2 ≤ L * (x ⬝ᵥ x) := by
    rw [Finset.sum_comm]
    have heq : ∑ j : Fin n, ∑ i : Fin n, |A i j| * (x j) ^ 2 =
        ∑ j : Fin n, (∑ i : Fin n, |A i j|) * (x j) ^ 2 := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
    rw [heq, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hcol j) (mul_self_nonneg (x j))
  calc x ⬝ᵥ (A *ᵥ x)
      = ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := hdot
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          (1 / 2 : ℝ) * (|A i j| * (x i) ^ 2 + |A i j| * (x j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, |A i j| * (x i) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, |A i j| * (x j) ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 2 : ℝ) * (L * (x ⬝ᵥ x) + L * (x ⬝ᵥ x)) := by linarith
    _ = L * (x ⬝ᵥ x) := by ring

/-- Trace comparison `tr(M W A Wᵀ) ≤ L * tr(M W Wᵀ)` for positive definite `M`
whenever `A ≤ L • 1` in quadratic form. -/
theorem trace_posDef_mul_W_A_WT_le {k n : ℕ} {L : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    (M * W * A * Wᵀ).trace ≤ L * (M * W * Wᵀ).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  have hM_eq : M = Bᵀ * B := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  let U : Matrix (Fin k) (Fin n) ℝ := B * W
  have hLHS : (M * W * A * Wᵀ).trace = (U * A * Uᵀ).trace := by
    calc (M * W * A * Wᵀ).trace
        = (Bᵀ * (B * W * A * Wᵀ)).trace := by rw [hM_eq]; simp only [Matrix.mul_assoc]
      _ = ((B * W * A * Wᵀ) * Bᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (U * A * Uᵀ).trace := by simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRHS : (M * W * Wᵀ).trace = (U * Uᵀ).trace := by
    calc (M * W * Wᵀ).trace
        = (Bᵀ * (B * W * Wᵀ)).trace := by rw [hM_eq]; simp only [Matrix.mul_assoc]
      _ = ((B * W * Wᵀ) * Bᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (U * Uᵀ).trace := by simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hLHS, hRHS]
  have h1 : (U * A * Uᵀ).trace = ∑ i : Fin k, (U i) ⬝ᵥ (A *ᵥ U i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl; intro i _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    ring
  have h2 : (U * Uᵀ).trace = ∑ i : Fin k, (U i) ⬝ᵥ (U i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hA_le (U i)

/-- Explicit upper bound constant for `V_tau τ A W M` and its quartic coercive remainder. -/
noncomputable def V_tau_upper_const (k : ℕ) (τ L : ℝ) : ℝ :=
  let a := 1 / (8 * (1 - 2 * τ))
  let b := (1 + 4 * τ) / 16
  let K2 := (L / 2) ^ 2 / (4 * a) + (τ * L) ^ 2 / (2 * b)
  (K2 ^ 2 / (2 * b)) * (k : ℝ)

/-- Explicit global coercive upper bound on `V_tau τ A W M` for EVERY `0 < τ < 1 / 2`,
EVERY `W`, and EVERY positive definite `M`:
`V_tau(W, M) + (1 / (8 (1 - 2 τ))) ‖W Wᵀ - 2 τ M²‖_F² + ((1 + 4 τ) / 16) ‖M²‖_F² ≤ V_tau_upper_const k τ L`. -/
theorem V_tau_coercive_upper_bound {k n : ℕ} {τ L : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    V_tau τ A W M +
      (1 / (8 * (1 - 2 * τ))) * frobSq (W * Wᵀ - (2 * τ) • (M * M)) +
      ((1 + 4 * τ) / 16 : ℝ) * frobSq (M * M) ≤ V_tau_upper_const k τ L := by
  have h12 : 0 < 1 - 2 * τ := by linarith
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  let C : Matrix (Fin k) (Fin k) ℝ := W * Wᵀ - (2 * τ) • (M * M)
  have hCT : Cᵀ = C := by
    simp only [C, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMT]
  have hM2T : (M * M)ᵀ = M * M := by simp only [Matrix.transpose_mul, hMT]
  let a : ℝ := 1 / (8 * (1 - 2 * τ))
  let b : ℝ := (1 + 4 * τ) / 16
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hcone := V_tau_eq_cone_form h12.ne' A W M hMT
  have htrA := trace_posDef_mul_W_A_WT_le hA_le W hM
  have hWWT : W * Wᵀ = C + (2 * τ) • (M * M) := by
    ext i j; simp only [C, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  have hMWWT : (M * W * Wᵀ).trace = (C * M).trace + (2 * τ) * (M * M * M).trace := by
    have h1 : M * W * Wᵀ = M * (W * Wᵀ) := by simp only [Matrix.mul_assoc]
    rw [h1, hWWT, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm M C]
    simp only [Matrix.mul_assoc]
  have h_in1 := mul_trace_symm_le hCT hMT ha (L / 2)
  have h_in2 : (τ * L) * (M * M * M).trace ≤
      (b / 2) * frobSq (M * M) + ((τ * L) ^ 2 / (2 * b)) * frobSq M := by
    have h := mul_trace_symm_le hM2T hMT (show 0 < b / 2 by positivity) (τ * L)
    have h4 : 4 * (b / 2) = 2 * b := by ring
    rw [h4] at h
    exact h
  let K2 : ℝ := (L / 2) ^ 2 / (4 * a) + (τ * L) ^ 2 / (2 * b)
  have h_in3 : K2 * frobSq M ≤ (b / 2) * frobSq (M * M) + (K2 ^ 2 / (2 * b)) * (k : ℝ) := by
    have h1T : (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 := Matrix.transpose_one
    have h := mul_trace_symm_le hM2T h1T (show 0 < b / 2 by positivity) K2
    have h4 : 4 * (b / 2) = 2 * b := by ring
    rw [h4, Matrix.mul_one, ← frobSq_symm hMT, frobSq_one] at h
    exact h
  have hhalf : (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace ≤
      (L / 2) * (C * M).trace + (τ * L) * (M * M * M).trace := by
    have hmul : (1 / 2 : ℝ) * (L * (M * W * Wᵀ).trace) =
        (L / 2) * (C * M).trace + (τ * L) * (M * M * M).trace := by
      rw [hMWWT]; ring
    linarith
  have h_in3' : ((L / 2) ^ 2 / (4 * a)) * frobSq M + ((τ * L) ^ 2 / (2 * b)) * frobSq M ≤
      (b / 2) * frobSq (M * M) + (K2 ^ 2 / (2 * b)) * (k : ℝ) := by
    have heq : K2 * frobSq M =
        ((L / 2) ^ 2 / (4 * a)) * frobSq M + ((τ * L) ^ 2 / (2 * b)) * frobSq M := by
      dsimp only [K2]; ring
    linarith
  have h2a : 1 / (4 * (1 - 2 * τ)) = 2 * a := by
    dsimp only [a]; field_simp [h12.ne']; ring
  have h2b : (1 + 4 * τ) / 8 = 2 * b := by
    dsimp only [b]; ring
  have hgoal_lhs :
      V_tau τ A W M + a * frobSq C + b * frobSq (M * M) =
        (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace - a * frobSq C - b * frobSq (M * M) := by
    rw [hcone, h2a, h2b]
    dsimp only [C]
    ring
  have hbound :
      (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace - a * frobSq C - b * frobSq (M * M) ≤
        (K2 ^ 2 / (2 * b)) * (k : ℝ) := by
    linarith
  have hmain : V_tau τ A W M + a * frobSq C + b * frobSq (M * M) ≤
      (K2 ^ 2 / (2 * b)) * (k : ℝ) := by
    linarith
  exact hmain

/-- Global uniform upper bound on `V_tau(W(t), M(t))` along every `IsSolution τ A W M`. -/
theorem V_tau_bounded_above {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ Vmax : ℝ, ∀ t : ℝ, 0 ≤ t →
      V_tau τ A (Matrix.of (W t)) (Matrix.of (M t)) ≤ Vmax := by
  refine ⟨V_tau_upper_const k τ (quadUpperConst A), fun t ht => ?_⟩
  have h12 : 0 < 1 - 2 * τ := by linarith
  have hcoerc := V_tau_coercive_upper_bound hτ hτ_lt (quadForm_le_quadUpperConst A)
    (Matrix.of (W t)) (sol t ht).1
  have h1 : 0 ≤ (1 / (8 * (1 - 2 * τ))) *
      frobSq (Matrix.of (W t) * (Matrix.of (W t))ᵀ - (2 * τ) • (Matrix.of (M t) * Matrix.of (M t))) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  have h2 : 0 ≤ ((1 + 4 * τ) / 16 : ℝ) * frobSq (Matrix.of (M t) * Matrix.of (M t)) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  linarith

/-- Along every `IsSolution τ A W M` (`0 < τ < 1 / 2`), `V_tau(W(t), M(t))` converges to a finite
limit as `t → ∞`. -/
theorem V_tau_tendsto_limit {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ Vlim : ℝ,
      Tendsto (fun t => V_tau τ A (Matrix.of (W t)) (Matrix.of (M t))) atTop (𝓝 Vlim) := by
  let f : ℝ → ℝ := fun t => V_tau τ A (Matrix.of (W t)) (Matrix.of (M t))
  have hmon : MonotoneOn f (Ici 0) := V_tau_monotoneOn hτ hτ_lt hA sol
  obtain ⟨Vmax, hbdd⟩ := V_tau_bounded_above hτ hτ_lt sol
  let S : Set ℝ := f '' Ici 0
  have hSne : S.Nonempty := ⟨f 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddAbove S := ⟨Vmax, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sSup S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hyS, hygt⟩ := exists_lt_of_lt_csSup hSne (show sSup S - ε < sSup S by linarith)
  obtain ⟨t₀, ht₀, rfl⟩ := hyS
  refine ⟨t₀, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans ht₀ ht
  have hge : f t₀ ≤ f t := hmon ht₀ ht0 ht
  have hle : f t ≤ sSup S := le_csSup hSbdd ⟨t, ht0, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Global uniform Frobenius-norm-squared bounds on `W(t)` and `M(t)` for all `t ≥ 0`,
proved directly from coercivity and monotonicity of `V_tau`. -/
theorem solution_uniform_frobSq_bounds {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ C_W C_M : ℝ, 0 ≤ C_W ∧ 0 ≤ C_M ∧ ∀ t : ℝ, 0 ≤ t →
      frobSq (Matrix.of (W t)) ≤ C_W ∧ frobSq (Matrix.of (M t)) ≤ C_M := by
  have h12 : 0 < 1 - 2 * τ := by linarith
  let a : ℝ := 1 / (8 * (1 - 2 * τ))
  let b : ℝ := (1 + 4 * τ) / 16
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let Vmax : ℝ := V_tau_upper_const k τ (quadUpperConst A)
  let V0 : ℝ := V_tau τ A (Matrix.of (W 0)) (Matrix.of (M 0))
  let R : ℝ := max (Vmax - V0) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let C_M2 : ℝ := R / b
  let C_C : ℝ := R / a
  let C_M : ℝ := (C_M2 + (k : ℝ)) / 2
  let C_W : ℝ := (2 * C_C + 2 * (2 * τ) ^ 2 * C_M2 + (k : ℝ)) / 2
  have hCM_nn : 0 ≤ C_M := by positivity
  have hCW_nn : 0 ≤ C_W := by positivity
  refine ⟨C_W, C_M, hCW_nn, hCM_nn, fun t ht => ?_⟩
  have hMt : (Matrix.of (M t)).PosDef := (sol t ht).1
  have hMT : (Matrix.of (M t))ᵀ = Matrix.of (M t) :=
    (Matrix.isHermitian_iff_isSymm.mp hMt.isHermitian).eq
  have hmon : V0 ≤ V_tau τ A (Matrix.of (W t)) (Matrix.of (M t)) :=
    V_tau_monotoneOn hτ hτ_lt hA sol (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have hcoerc := V_tau_coercive_upper_bound hτ hτ_lt (quadForm_le_quadUpperConst A)
    (Matrix.of (W t)) hMt
  let Wt := Matrix.of (W t)
  let Mt := Matrix.of (M t)
  let Ct := Wt * Wtᵀ - (2 * τ) • (Mt * Mt)
  have hC_bound : frobSq Ct ≤ C_C := by
    have h1 : a * frobSq Ct ≤ Vmax - V0 := by
      have h2 : 0 ≤ b * frobSq (Mt * Mt) := mul_nonneg hb.le (frobSq_nonneg _)
      dsimp only [a, b, Vmax, V0, Wt, Mt, Ct] at hcoerc hmon h2 ⊢
      linarith
    have h2 : a * frobSq Ct ≤ R := le_trans h1 (le_max_left _ _)
    exact (le_div_iff₀' ha).mpr h2
  have hM2_bound : frobSq (Mt * Mt) ≤ C_M2 := by
    have h1 : b * frobSq (Mt * Mt) ≤ Vmax - V0 := by
      have h2 : 0 ≤ a * frobSq Ct := mul_nonneg ha.le (frobSq_nonneg _)
      dsimp only [a, b, Vmax, V0, Wt, Mt, Ct] at hcoerc hmon h2 ⊢
      linarith
    have h2 : b * frobSq (Mt * Mt) ≤ R := le_trans h1 (le_max_left _ _)
    exact (le_div_iff₀' hb).mpr h2
  have h1T : (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 := Matrix.transpose_one
  have hM_bound : frobSq Mt ≤ C_M := by
    have hMT' : Mtᵀ = Mt := hMT
    have hM2T : (Mt * Mt)ᵀ = Mt * Mt := by simp only [Matrix.transpose_mul, hMT']
    have h := mul_trace_symm_le hM2T h1T (show (0 : ℝ) < 1 / 2 by norm_num) 1
    rw [one_mul, Matrix.mul_one, ← frobSq_symm hMT', frobSq_one] at h
    dsimp only [C_M]
    linarith
  have hW_bound : frobSq Wt ≤ C_W := by
    have hWWT_eq : Wt * Wtᵀ = Ct + (2 * τ) • (Mt * Mt) := by
      ext i j; simp only [Ct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    have hWWT_frob : frobSq (Wt * Wtᵀ) ≤ 2 * frobSq Ct + 2 * (2 * τ) ^ 2 * frobSq (Mt * Mt) := by
      rw [hWWT_eq]
      calc frobSq (Ct + (2 * τ) • (Mt * Mt))
          ≤ 2 * frobSq Ct + 2 * frobSq ((2 * τ) • (Mt * Mt)) := frobSq_add_le _ _
        _ = 2 * frobSq Ct + 2 * (2 * τ) ^ 2 * frobSq (Mt * Mt) := by rw [frobSq_smul]; ring
    have hWWT_T : (Wt * Wtᵀ)ᵀ = Wt * Wtᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    have h := mul_trace_symm_le hWWT_T h1T (show (0 : ℝ) < 1 / 2 by norm_num) 1
    rw [one_mul, Matrix.mul_one, frobSq_one] at h
    have htr : (Wt * Wtᵀ).trace = frobSq Wt := rfl
    rw [htr] at h
    have hsq_nn : 0 ≤ (2 * τ) ^ 2 := sq_nonneg _
    dsimp only [C_W]
    nlinarith
  exact ⟨hW_bound, hM_bound⟩

/-- Global uniform bounds on `W(t)`, `M(t)`, and the polynomial combinations
`M(t) * rhsW(t)` and `M(t) * rhsM(t) * M(t)` for all `t ≥ 0`. -/
theorem solution_uniform_poly_rhs_bounds {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ C_W C_M C_MW C_MQM : ℝ, ∀ t : ℝ, 0 ≤ t →
      frobSq (Matrix.of (W t)) ≤ C_W ∧
      frobSq (Matrix.of (M t)) ≤ C_M ∧
      frobSq (Matrix.of (M t) * rhsW A (Matrix.of (W t)) (Matrix.of (M t))) ≤ C_MW ∧
      frobSq (Matrix.of (M t) * rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)) *
        Matrix.of (M t)) ≤ C_MQM := by
  obtain ⟨C_W, C_M, hCW, hCM, hbd⟩ := solution_uniform_frobSq_bounds hτ hτ_lt hA sol
  let C_MW := 8 * C_W * frobSq A + 8 * C_M * C_W
  let C_MQM := 2 * (τ⁻¹) ^ 2 * (C_W * frobSq A * C_W + C_M * C_M * C_M)
  refine ⟨C_W, C_M, C_MW, C_MQM, fun t ht => ?_⟩
  obtain ⟨hWt, hMt⟩ := hbd t ht
  have hMpos : (Matrix.of (M t)).PosDef := (sol t ht).1
  let Wt := Matrix.of (W t)
  let Mt := Matrix.of (M t)
  have hA_nn : 0 ≤ frobSq A := frobSq_nonneg A
  have hW_nn : 0 ≤ frobSq Wt := frobSq_nonneg Wt
  have hM_nn : 0 ≤ frobSq Mt := frobSq_nonneg Mt
  have hMW_le : frobSq (Mt * rhsW A Wt Mt) ≤ C_MW := by
    rw [mul_rhsW_eq_poly A Wt hMpos, frobSq_smul]
    have h1 := frobSq_sub_le (Wt * A) (Mt * Wt)
    have h2 : frobSq (Wt * A) ≤ C_W * frobSq A :=
      le_trans (frobSq_mul_le Wt A) (mul_le_mul_of_nonneg_right hWt hA_nn)
    have h3 : frobSq (Mt * Wt) ≤ C_M * C_W :=
      le_trans (frobSq_mul_le Mt Wt)
        (mul_le_mul hMt hWt hW_nn hCM)
    dsimp only [C_MW]
    nlinarith
  have hMQM_le : frobSq (Mt * rhsM τ A Wt Mt * Mt) ≤ C_MQM := by
    rw [mul_rhsM_mul_eq_poly A Wt hMpos, frobSq_smul]
    have h1 := frobSq_sub_le (Wt * A * Wtᵀ) (Mt * Mt * Mt)
    have h2 : frobSq (Wt * A * Wtᵀ) ≤ C_W * frobSq A * C_W := by
      have ha1 : frobSq (Wt * A) ≤ C_W * frobSq A :=
        le_trans (frobSq_mul_le Wt A) (mul_le_mul_of_nonneg_right hWt hA_nn)
      have ha2 : frobSq (Wt * A * Wtᵀ) ≤ frobSq (Wt * A) * frobSq Wt := by
        simpa only [frobSq_transpose] using frobSq_mul_le (Wt * A) Wtᵀ
      exact le_trans ha2 (mul_le_mul ha1 hWt hW_nn (mul_nonneg hCW hA_nn))
    have h3 : frobSq (Mt * Mt * Mt) ≤ C_M * C_M * C_M := by
      have hm1 : frobSq (Mt * Mt) ≤ C_M * C_M :=
        le_trans (frobSq_mul_le Mt Mt) (mul_le_mul hMt hMt hM_nn hCM)
      have hm2 : frobSq (Mt * Mt * Mt) ≤ frobSq (Mt * Mt) * frobSq Mt :=
        frobSq_mul_le (Mt * Mt) Mt
      exact le_trans hm2 (mul_le_mul hm1 hMt hM_nn (mul_nonneg hCM hCM))
    have hinv_nn : 0 ≤ (τ⁻¹) ^ 2 := sq_nonneg _
    dsimp only [C_MQM]
    nlinarith
  exact ⟨hWt, hMt, hMW_le, hMQM_le⟩

/-- Global uniform entrywise bound on `(W(t), M(t))` for all `t ≥ 0`. -/
theorem solution_uniform_entry_bounds {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ i j, |W t i j| ≤ R) ∧ (∀ i j, |M t i j| ≤ R) := by
  obtain ⟨C_W, C_M, hCW, hCM, hbd⟩ := solution_uniform_frobSq_bounds hτ hτ_lt hA sol
  let R := max C_W C_M + 1
  refine ⟨R, by linarith [le_max_left C_W C_M], fun t ht => ?_⟩
  obtain ⟨hWt, hMt⟩ := hbd t ht
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := abs_entry_le_frobSq_add_one (Matrix.of (W t)) i j
    simp only [Matrix.of_apply] at h
    have hmax : C_W ≤ max C_W C_M := le_max_left C_W C_M
    dsimp only [R]
    linarith
  · have h := abs_entry_le_frobSq_add_one (Matrix.of (M t)) i j
    simp only [Matrix.of_apply] at h
    have hmax : C_M ≤ max C_W C_M := le_max_right C_W C_M
    dsimp only [R]
    linarith

/-- Nonemptiness of the omega-limit set: every solution has at least one cluster point
`(Wst, Mst)` along a diverging sequence `t_seq → ∞`. -/
theorem exists_omega_limit_point {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ (t_seq : ℕ → ℝ) (Wst : Fin k → Fin n → ℝ) (Mst : Fin k → Fin k → ℝ),
      Tendsto t_seq atTop atTop ∧
      Tendsto (fun m => (W (t_seq m), M (t_seq m))) atTop (𝓝 (Wst, Mst)) := by
  obtain ⟨R, _, hbd⟩ := solution_uniform_entry_bounds hτ hτ_lt hA sol
  let KW : Set (Fin k → Fin n → ℝ) :=
    Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin n => Icc (-R) R
  let KM : Set (Fin k → Fin k → ℝ) :=
    Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k => Icc (-R) R
  have hK_compact : IsCompact (KW ×ˢ KM) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  let x : ℕ → (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) :=
    fun m => (W (m : ℝ), M (m : ℝ))
  have hx_mem : ∀ m : ℕ, x m ∈ KW ×ˢ KM := by
    intro m
    obtain ⟨hW, hM⟩ := hbd (m : ℝ) (Nat.cast_nonneg m)
    exact ⟨fun i _ j _ => abs_le.mp (hW i j), fun i _ j _ => abs_le.mp (hM i j)⟩
  obtain ⟨⟨Wst, Mst⟩, _, φ, hφ_mono, hφ_conv⟩ := hK_compact.tendsto_subseq hx_mem
  refine ⟨fun m => (φ m : ℝ), Wst, Mst, ?_, hφ_conv⟩
  exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop

/-! ### Part 3: Continuity of `M⁻¹`, `rhsW`, `rhsM`, and `V_tau_deriv` at invertible `Mst` -/

private theorem continuous_entry {a b : ℕ} (i : Fin a) (j : Fin b) :
    Continuous (fun X : Fin a → Fin b → ℝ => X i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuousAt_finset_sum' {X ι : Type*} [TopologicalSpace X] {x₀ : X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_matrix_det {k : ℕ} :
    Continuous (fun M : Fin k → Fin k → ℝ => (Matrix.of M).det) := by
  have h : (fun M : Fin k → Fin k → ℝ => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [h]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_entry (σ i) i)

private theorem continuous_matrix_adjugate_entry {k : ℕ} (i j : Fin k) :
    Continuous (fun M : Fin k → Fin k → ℝ => (Matrix.of M).adjugate i j) := by
  have h' : (fun M : Fin k → Fin k → ℝ => (Matrix.of M).adjugate i j) =
      fun M => (Matrix.of fun r c => if r = j then Pi.single i (1 : ℝ) c else M r c).det := by
    funext M
    rw [Matrix.adjugate_apply]
    congr 1
    ext r c
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp [hr]
  rw [h']
  refine continuous_matrix_det.comp (continuous_pi fun r => continuous_pi fun c => ?_)
  by_cases hr : r = j
  · subst hr; simpa using continuous_const
  · simpa [hr] using continuous_entry r c

private theorem continuousAt_matrix_inv_entry {k : ℕ} {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) (i j : Fin k) :
    ContinuousAt (fun M : Fin k → Fin k → ℝ => (Matrix.of M)⁻¹ i j) Mst := by
  have h : (fun M : Fin k → Fin k → ℝ => (Matrix.of M)⁻¹ i j) =
      fun M => (Matrix.of M).det⁻¹ * (Matrix.of M).adjugate i j := by
    funext M
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h]
  exact (continuous_matrix_det.continuousAt.inv₀ hdet).mul
    (continuous_matrix_adjugate_entry i j).continuousAt

private theorem continuousAt_matrix_mul_entry {a b c : ℕ} {X : Type*} [TopologicalSpace X]
    {x₀ : X} {U : X → Matrix (Fin a) (Fin b) ℝ} {V : X → Matrix (Fin b) (Fin c) ℝ}
    (hU : ∀ i l, ContinuousAt (fun x => U x i l) x₀)
    (hV : ∀ l j, ContinuousAt (fun x => V x l j) x₀)
    (i : Fin a) (j : Fin c) :
    ContinuousAt (fun x => (U x * V x) i j) x₀ := by
  simp only [Matrix.mul_apply]
  exact continuousAt_finset_sum' _ fun l _ => (hU i l).mul (hV l j)

private theorem continuousAt_fst_entry {k n : ℕ}
    (Wst : Fin k → Fin n → ℝ) (Mst : Fin k → Fin k → ℝ) (r : Fin k) (c : Fin n) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) => (Matrix.of p.1) r c)
      (Wst, Mst) :=
  ((continuous_entry r c).comp continuous_fst).continuousAt

private theorem continuousAt_snd_entry {k n : ℕ}
    (Wst : Fin k → Fin n → ℝ) (Mst : Fin k → Fin k → ℝ) (r c : Fin k) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) => (Matrix.of p.2) r c)
      (Wst, Mst) :=
  ((continuous_entry r c).comp continuous_snd).continuousAt

private theorem continuousAt_snd_inv_entry {k n : ℕ}
    (Wst : Fin k → Fin n → ℝ) {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) (r c : Fin k) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) => (Matrix.of p.2)⁻¹ r c)
      (Wst, Mst) :=
  ContinuousAt.comp (g := fun M : Fin k → Fin k → ℝ => (Matrix.of M)⁻¹ r c)
    (f := Prod.snd) (continuousAt_matrix_inv_entry hdet r c) continuous_snd.continuousAt

private theorem continuousAt_rhsW_entry {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) (i : Fin k) (j : Fin n) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      rhsW A (Matrix.of p.1) (Matrix.of p.2) i j) (Wst, Mst) := by
  have hW := continuousAt_fst_entry Wst Mst
  have hMinv := continuousAt_snd_inv_entry Wst hdet
  have hMinvW := continuousAt_matrix_mul_entry hMinv hW
  have hMinvWA := continuousAt_matrix_mul_entry hMinvW
    (fun r c => continuousAt_const (y := A r c))
  simp only [rhsW, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact continuousAt_const.mul ((hMinvWA i j).sub (hW i j))

private theorem continuousAt_rhsM_entry {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) (i j : Fin k) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      rhsM τ A (Matrix.of p.1) (Matrix.of p.2) i j) (Wst, Mst) := by
  have hW := continuousAt_fst_entry Wst Mst
  have hM := continuousAt_snd_entry Wst Mst
  have hMinv := continuousAt_snd_inv_entry Wst hdet
  have h1 := continuousAt_matrix_mul_entry hMinv hW
  have h2 := continuousAt_matrix_mul_entry h1 (fun r c => continuousAt_const (y := A r c))
  have h3 := continuousAt_matrix_mul_entry h2 (fun r c => hW c r)
  have h4 := continuousAt_matrix_mul_entry h3 hMinv
  simp only [rhsM, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact continuousAt_const.mul ((h4 i j).sub (hM i j))

private theorem continuousAt_rhs_pair {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      (Matrix.of.symm (rhsW A (Matrix.of p.1) (Matrix.of p.2)),
       Matrix.of.symm (rhsM τ A (Matrix.of p.1) (Matrix.of p.2)))) (Wst, Mst) := by
  refine ContinuousAt.prodMk ?_ ?_
  · rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact continuousAt_rhsW_entry A hdet i j
  · rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact continuousAt_rhsM_entry τ A hdet i j

private theorem continuousAt_V_tau_deriv {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hdet : (Matrix.of Mst).det ≠ 0) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      V_tau_deriv τ A (Matrix.of p.1) (Matrix.of p.2)) (Wst, Mst) := by
  have hW := continuousAt_fst_entry Wst Mst
  have hM := continuousAt_snd_entry Wst Mst
  have hP := continuousAt_rhsW_entry A (Wst := Wst) hdet
  have hQ := continuousAt_rhsM_entry τ A (Wst := Wst) hdet
  have hMP := continuousAt_matrix_mul_entry hM hP
  have hQM := continuousAt_matrix_mul_entry hQ hM
  have hQMQ := continuousAt_matrix_mul_entry hQM hQ
  have hQMQM := continuousAt_matrix_mul_entry hQMQ hM
  have hWWT := continuousAt_matrix_mul_entry hW (fun r c => hW c r)
  have hMM := continuousAt_matrix_mul_entry hM hM
  have hD : ∀ r c, ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      (Matrix.of p.1 * (Matrix.of p.1)ᵀ - Matrix.of p.2 * Matrix.of p.2) r c) (Wst, Mst) :=
    fun r c => (hWWT r c).sub (hMM r c)
  have hFrobMP : ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      frobSq (Matrix.of p.2 * rhsW A (Matrix.of p.1) (Matrix.of p.2))) (Wst, Mst) := by
    simp_rw [frobSq_eq_sum]
    exact continuousAt_finset_sum' _ fun i _ =>
      continuousAt_finset_sum' _ fun j _ => (hMP i j).pow 2
  have hTrQMQM : ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      (rhsM τ A (Matrix.of p.1) (Matrix.of p.2) * Matrix.of p.2 *
        rhsM τ A (Matrix.of p.1) (Matrix.of p.2) * Matrix.of p.2).trace) (Wst, Mst) := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousAt_finset_sum' _ fun i _ => hQMQM i i
  have hFrobD : ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      frobSq (Matrix.of p.1 * (Matrix.of p.1)ᵀ - Matrix.of p.2 * Matrix.of p.2)) (Wst, Mst) := by
    simp_rw [frobSq_eq_sum]
    exact continuousAt_finset_sum' _ fun i _ =>
      continuousAt_finset_sum' _ fun j _ => (hD i j).pow 2
  unfold V_tau_deriv
  exact ((continuousAt_const.mul hFrobMP).add (continuousAt_const.mul hTrQMQM)).add
    (continuousAt_const.mul hFrobD)

/-! ### Part 4: Elementary Escape-Time Lemma and Interior Omega-Limit Equilibrium Theorems -/

/-- Elementary escape-time lemma via 1D Mean Value Theorem:
if the RHS norm is bounded by `K > 0` on the open ball `B(p₀, r)` and a solution starts inside
`B(p₀, r / 2)` at `t₀ ≥ 0`, then it stays inside `B(p₀, r)` on `[t₀, t₀ + r / (4 * K)]`. -/
private theorem stay_in_ball_of_rhs_bound {k n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    (p₀ : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ))
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hF_bdd : ∀ p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ),
      dist p p₀ < r →
        ‖(Matrix.of.symm (rhsW A (Matrix.of p.1) (Matrix.of p.2)),
          Matrix.of.symm (rhsM τ A (Matrix.of p.1) (Matrix.of p.2)))‖ ≤ K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hstart : dist (W t₀, M t₀) p₀ < r / 2) :
    ∀ t ∈ Icc t₀ (t₀ + r / (4 * K)), dist (W t, M t) p₀ < r := by
  let x : ℝ → (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) := fun t => (W t, M t)
  let δ : ℝ := r / (4 * K)
  have hδ : 0 < δ := by positivity
  have hx_contOn : ContinuousOn x (Icc t₀ (t₀ + δ)) := by
    intro t ht
    have ht_nn : 0 ≤ t := le_trans ht₀ ht.1
    obtain ⟨_, dW, dM⟩ := sol t ht_nn
    exact (dW.continuousWithinAt.prodMk dM.continuousWithinAt).mono
      (fun u hu => le_trans ht₀ hu.1)
  have hdist_contOn : ContinuousOn (fun t => dist (x t) p₀) (Icc t₀ (t₀ + δ)) :=
    (continuous_id.dist continuous_const).comp_continuousOn hx_contOn
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_ge⟩ := hnot
  let S : Set ℝ := Icc t₀ (t₀ + δ) ∩ (fun t => dist (x t) p₀) ⁻¹' Ici (3 * r / 4)
  have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_mem, by
    change 3 * r / 4 ≤ dist (W t_bad, M t_bad) p₀
    linarith⟩
  have hS_closed : IsClosed S :=
    hdist_contOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨t₀, fun u hu => hu.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_le : t₀ ≤ tStar := htStar_mem.1.1
  have htStar_le : tStar ≤ t₀ + δ := htStar_mem.1.2
  have hdist_ge : 3 * r / 4 ≤ dist (x tStar) p₀ := htStar_mem.2
  have ht₀_lt : t₀ < tStar := by
    rcases eq_or_lt_of_le ht₀_le with hEq | hLt
    · rw [← hEq] at hdist_ge
      dsimp only [x] at hdist_ge
      linarith
    · exact hLt
  have hinside : ∀ s ∈ Ioo t₀ tStar, dist (x s) p₀ < r := by
    intro s hs
    have hs_not : s ∉ S := by
      intro hsS
      have hle : tStar ≤ s := csInf_le hS_bdd hsS
      linarith [hs.2]
    have hs_Icc : s ∈ Icc t₀ (t₀ + δ) := ⟨hs.1.le, le_trans hs.2.le htStar_le⟩
    have hlt : dist (x s) p₀ < 3 * r / 4 := by
      by_contra hge
      push Not at hge
      exact hs_not ⟨hs_Icc, hge⟩
    linarith
  have hstep_nn : 0 ≤ K * (tStar - t₀) := mul_nonneg hK.le (sub_nonneg.mpr ht₀_le)
  have hW_dist : dist (W tStar) (W t₀) ≤ K * (tStar - t₀) := by
    rw [dist_pi_le_iff hstep_nn]
    intro i
    rw [dist_pi_le_iff hstep_nn]
    intro j
    have hcont_ij : ContinuousOn (fun s => W s i j) (Icc t₀ tStar) := by
      intro s hs
      have hs_nn : 0 ≤ s := le_trans ht₀ hs.1
      have hds := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol s hs_nn).2.1 i) j
      exact hds.continuousWithinAt.mono (fun u hu => le_trans ht₀ hu.1)
    have hderiv_ij : ∀ s ∈ Ioo t₀ tStar,
        HasDerivAt (fun u => W u i j)
          (rhsW A (Matrix.of (W s)) (Matrix.of (M s)) i j) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
      have hds := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol s hs_pos.le).2.1 i) j
      exact hds.hasDerivAt (Ici_mem_nhds hs_pos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => W s i j)
      (fun s => rhsW A (Matrix.of (W s)) (Matrix.of (M s)) i j) ht₀_lt hcont_ij hderiv_ij
    have hFc : ‖(Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))),
        Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))))‖ ≤ K :=
      hF_bdd (x c) (hinside c hc)
    have hcij : |rhsW A (Matrix.of (W c)) (Matrix.of (M c)) i j| ≤ K := by
      have h1 : ‖rhsW A (Matrix.of (W c)) (Matrix.of (M c)) i j‖ ≤
          ‖Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))) i‖ :=
        norm_le_pi_norm (Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))) i) j
      have h2 : ‖Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))) i‖ ≤
          ‖Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c)))‖ :=
        norm_le_pi_norm (Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c)))) i
      have h3 : ‖Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c)))‖ ≤
          ‖(Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))),
            Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))))‖ :=
        le_max_left _ _
      rw [Real.norm_eq_abs] at h1
      linarith
    have hdiff : W tStar i j - W t₀ i j =
        rhsW A (Matrix.of (W c)) (Matrix.of (M c)) i j * (tStar - t₀) := by
      have hne : tStar - t₀ ≠ 0 := sub_ne_zero.mpr ht₀_lt.ne'
      field_simp [hne] at hslope
      linarith
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (sub_pos.mpr ht₀_lt)]
    exact mul_le_mul_of_nonneg_right hcij (sub_nonneg.mpr ht₀_le)
  have hM_dist : dist (M tStar) (M t₀) ≤ K * (tStar - t₀) := by
    rw [dist_pi_le_iff hstep_nn]
    intro i
    rw [dist_pi_le_iff hstep_nn]
    intro j
    have hcont_ij : ContinuousOn (fun s => M s i j) (Icc t₀ tStar) := by
      intro s hs
      have hs_nn : 0 ≤ s := le_trans ht₀ hs.1
      have hds := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol s hs_nn).2.2 i) j
      exact hds.continuousWithinAt.mono (fun u hu => le_trans ht₀ hu.1)
    have hderiv_ij : ∀ s ∈ Ioo t₀ tStar,
        HasDerivAt (fun u => M u i j)
          (rhsM τ A (Matrix.of (W s)) (Matrix.of (M s)) i j) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
      have hds := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol s hs_pos.le).2.2 i) j
      exact hds.hasDerivAt (Ici_mem_nhds hs_pos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => M s i j)
      (fun s => rhsM τ A (Matrix.of (W s)) (Matrix.of (M s)) i j) ht₀_lt hcont_ij hderiv_ij
    have hFc : ‖(Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))),
        Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))))‖ ≤ K :=
      hF_bdd (x c) (hinside c hc)
    have hcij : |rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)) i j| ≤ K := by
      have h1 : ‖rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)) i j‖ ≤
          ‖Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))) i‖ :=
        norm_le_pi_norm (Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))) i) j
      have h2 : ‖Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))) i‖ ≤
          ‖Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)))‖ :=
        norm_le_pi_norm (Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)))) i
      have h3 : ‖Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)))‖ ≤
          ‖(Matrix.of.symm (rhsW A (Matrix.of (W c)) (Matrix.of (M c))),
            Matrix.of.symm (rhsM τ A (Matrix.of (W c)) (Matrix.of (M c))))‖ :=
        le_max_right _ _
      rw [Real.norm_eq_abs] at h1
      linarith
    have hdiff : M tStar i j - M t₀ i j =
        rhsM τ A (Matrix.of (W c)) (Matrix.of (M c)) i j * (tStar - t₀) := by
      have hne : tStar - t₀ ≠ 0 := sub_ne_zero.mpr ht₀_lt.ne'
      field_simp [hne] at hslope
      linarith
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (sub_pos.mpr ht₀_lt)]
    exact mul_le_mul_of_nonneg_right hcij (sub_nonneg.mpr ht₀_le)
  have hprod_dist : dist (x tStar) (x t₀) ≤ K * (tStar - t₀) := by
    rw [Prod.dist_eq]
    exact max_le hW_dist hM_dist
  have hK_delta : K * (tStar - t₀) ≤ r / 4 := by
    have hle : K * (tStar - t₀) ≤ K * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hK.le
    have hval : K * δ = r / 4 := by
      dsimp only [δ]
      field_simp [hK.ne']
    linarith
  have htri : dist (x tStar) p₀ ≤ dist (x tStar) (x t₀) + dist (x t₀) p₀ :=
    dist_triangle (x tStar) (x t₀) p₀
  linarith

/-- MAIN THEOREM: For ALL `k n : ℕ`, ALL `0 < τ < 1 / 2`, ALL `A.PosDef`, ALL `IsSolution τ A W M`,
and ANY omega-limit point `(Wst, Mst)` along a diverging sequence `t_seq → ∞` with
`(Matrix.of Mst).PosDef`, `(Wst, Mst)` is an equilibrium with orthonormal neural filters. -/
theorem omega_limit_posDef_is_equilibrium {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hMst : (Matrix.of Mst).PosDef)
    (hcluster : ∃ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop ∧
      Tendsto (fun m => (W (t_seq m), M (t_seq m))) atTop (𝓝 (Wst, Mst))) :
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 := by
  obtain ⟨t_seq, ht_top, hconv⟩ := hcluster
  have hderiv_zero : V_tau_deriv τ A (Matrix.of Wst) (Matrix.of Mst) = 0 := by
    have hnn := V_tau_deriv_nonneg hτ hτ_lt hA (W := Matrix.of Wst) hMst
    by_contra hne
    have hd₀ : 0 < V_tau_deriv τ A (Matrix.of Wst) (Matrix.of Mst) :=
      lt_of_le_of_ne hnn (Ne.symm hne)
    let d₀ : ℝ := V_tau_deriv τ A (Matrix.of Wst) (Matrix.of Mst)
    let p₀ : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) := (Wst, Mst)
    let F : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) →
        (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) :=
      fun p => (Matrix.of.symm (rhsW A (Matrix.of p.1) (Matrix.of p.2)),
        Matrix.of.symm (rhsM τ A (Matrix.of p.1) (Matrix.of p.2)))
    let G : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) → ℝ :=
      fun p => V_tau_deriv τ A (Matrix.of p.1) (Matrix.of p.2)
    have hdet : (Matrix.of Mst).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hMst.isUnit).ne_zero
    have hF_cont : ContinuousAt F p₀ := continuousAt_rhs_pair τ A hdet
    have hG_cont : ContinuousAt G p₀ := continuousAt_V_tau_deriv τ A hdet
    obtain ⟨r₁, hr₁, hF_ball⟩ := Metric.continuousAt_iff.mp hF_cont 1 zero_lt_one
    obtain ⟨r₂, hr₂, hG_ball⟩ := Metric.continuousAt_iff.mp hG_cont (d₀ / 2) (by positivity)
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let K : ℝ := ‖F p₀‖ + 1
    have hK : 0 < K := by linarith [norm_nonneg (F p₀)]
    have hF_bdd : ∀ p, dist p p₀ < r → ‖F p‖ ≤ K := by
      intro p hp
      have h1 : dist (F p) (F p₀) < 1 := hF_ball (lt_of_lt_of_le hp (min_le_left _ _))
      have h2 : ‖F p‖ - ‖F p₀‖ ≤ ‖F p - F p₀‖ := norm_sub_norm_le (F p) (F p₀)
      rw [dist_eq_norm] at h1
      dsimp only [K]
      linarith
    have hG_lb : ∀ p, dist p p₀ < r → d₀ / 2 ≤ G p := by
      intro p hp
      have h1 : dist (G p) d₀ < d₀ / 2 := hG_ball (lt_of_lt_of_le hp (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    let δ : ℝ := r / (4 * K)
    have hδ : 0 < δ := by positivity
    let v : ℝ → ℝ := fun t => V_tau τ A (Matrix.of (W t)) (Matrix.of (M t))
    obtain ⟨Vlim, hVlim⟩ := V_tau_tendsto_limit hτ hτ_lt hA sol
    have ht_plus_top : Tendsto (fun m => t_seq m + δ) atTop atTop :=
      ht_top.atTop_add tendsto_const_nhds
    have hv1 : Tendsto (fun m => v (t_seq m)) atTop (𝓝 Vlim) := hVlim.comp ht_top
    have hv2 : Tendsto (fun m => v (t_seq m + δ)) atTop (𝓝 Vlim) := hVlim.comp ht_plus_top
    have hv_diff : Tendsto (fun m => v (t_seq m + δ) - v (t_seq m)) atTop (𝓝 0) := by
      simpa only [sub_self] using hv2.sub hv1
    have hev1 : ∀ᶠ m in atTop, 0 ≤ t_seq m :=
      ht_top.eventually (eventually_ge_atTop (0 : ℝ))
    have hev2 : ∀ᶠ m in atTop, dist (W (t_seq m), M (t_seq m)) p₀ < r / 2 :=
      hconv.eventually (Metric.ball_mem_nhds p₀ (by positivity))
    have hev3 : ∀ᶠ m in atTop, v (t_seq m + δ) - v (t_seq m) < δ * (d₀ / 2) :=
      hv_diff.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨m, hm_nn, hm_ball, hm_diff⟩ := (hev1.and (hev2.and hev3)).exists
    have hstay : ∀ t ∈ Icc (t_seq m) (t_seq m + δ), dist (W t, M t) p₀ < r :=
      stay_in_ball_of_rhs_bound sol p₀ hr hK hF_bdd hm_nn hm_ball
    have hv_contOn : ContinuousOn v (Icc (t_seq m) (t_seq m + δ)) := by
      intro s hs
      have hs_nn : 0 ≤ s := le_trans hm_nn hs.1
      exact (V_tau_hasDerivWithinAt hτ hτ_lt hA sol hs_nn).continuousWithinAt.mono
        (fun u hu => le_trans hm_nn hu.1)
    have hv_deriv : ∀ s ∈ Ioo (t_seq m) (t_seq m + δ), HasDerivAt v (G (W s, M s)) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt hm_nn hs.1
      exact (V_tau_hasDerivWithinAt hτ hτ_lt hA sol hs_pos.le).hasDerivAt (Ici_mem_nhds hs_pos)
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope v (fun s => G (W s, M s))
      (show t_seq m < t_seq m + δ by linarith) hv_contOn hv_deriv
    have hGξ : d₀ / 2 ≤ G (W ξ, M ξ) :=
      hG_lb (W ξ, M ξ) (hstay ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩)
    have hdiff_eq : v (t_seq m + δ) - v (t_seq m) = δ * G (W ξ, M ξ) := by
      have hsub : (t_seq m + δ) - t_seq m = δ := by ring
      rw [hsub] at hξ_slope
      field_simp [hδ.ne'] at hξ_slope
      linarith
    have hlb : δ * (d₀ / 2) ≤ v (t_seq m + δ) - v (t_seq m) := by
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_left hGξ hδ.le
    linarith
  obtain ⟨hW0, hM0⟩ := (V_tau_deriv_eq_zero_iff hτ hτ_lt hA hMst).mp hderiv_zero
  exact ⟨hW0, hM0, (equilibrium_filters_orthonormal hτ hMst hW0 hM0).2⟩

/-- Corollary: any convergent solution with positive definite limit `Mst` converges to an
equilibrium with orthonormal neural filters. -/
theorem tendsto_posDef_is_equilibrium {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hMst : (Matrix.of Mst).PosDef)
    (hconv : Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst))) :
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 :=
  omega_limit_posDef_is_equilibrium hτ hτ_lt hA sol hMst
    ⟨fun m : ℕ => (m : ℝ), tendsto_natCast_atTop_atTop,
      hconv.comp tendsto_natCast_atTop_atTop⟩

/-- If `M(t) ≥ ε I` uniformly on `[0, ∞)` for some `ε > 0`, then EVERY cluster point `(Wst, Mst)`
has `(Matrix.of Mst).PosDef` and is an equilibrium with orthonormal filters. -/
theorem uniform_lower_bound_omega_limit_is_equilibrium {k n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {ε : ℝ} (hε : 0 < ε)
    (hM_lb : ∀ t : ℝ, 0 ≤ t → ∀ v : Fin k → ℝ,
      ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v))
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hcluster : ∃ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop ∧
      Tendsto (fun m => (W (t_seq m), M (t_seq m))) atTop (𝓝 (Wst, Mst))) :
    (Matrix.of Mst).PosDef ∧
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 := by
  obtain ⟨t_seq, ht_top, hconv⟩ := hcluster
  have hMconv : Tendsto (fun m => M (t_seq m)) atTop (𝓝 Mst) :=
    continuous_snd.continuousAt.tendsto.comp hconv
  have hMst_symm : (Matrix.of Mst).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : Tendsto (fun m => M (t_seq m) j i) atTop (𝓝 (Mst j i)) :=
      (continuous_entry j i).continuousAt.tendsto.comp hMconv
    have h2 : Tendsto (fun m => M (t_seq m) i j) atTop (𝓝 (Mst i j)) :=
      (continuous_entry i j).continuousAt.tendsto.comp hMconv
    have hev : ∀ᶠ m in atTop, M (t_seq m) j i = M (t_seq m) i j := by
      filter_upwards [ht_top.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
      have hsym := (Matrix.isHermitian_iff_isSymm.mp (sol (t_seq m) hm).1.isHermitian).eq
      simpa only [Matrix.transpose_apply, Matrix.of_apply] using
        congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) hsym
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have hMst_posDef : (Matrix.of Mst).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMst_symm, fun v hv => ?_⟩
    have hv_pos : 0 < v ⬝ᵥ v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have hquad_cont : Continuous (fun X : Fin k → Fin k → ℝ => v ⬝ᵥ (Matrix.of X *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_entry i j).mul continuous_const)
    have hquad_tendsto : Tendsto (fun m => v ⬝ᵥ (Matrix.of (M (t_seq m)) *ᵥ v))
        atTop (𝓝 (v ⬝ᵥ (Matrix.of Mst *ᵥ v))) :=
      hquad_cont.continuousAt.tendsto.comp hMconv
    have hev : ∀ᶠ m in atTop, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M (t_seq m)) *ᵥ v) := by
      filter_upwards [ht_top.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
      exact hM_lb (t_seq m) hm v
    have hlim_ge : ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of Mst *ᵥ v) :=
      ge_of_tendsto hquad_tendsto hev
    have hmul_pos : 0 < ε * (v ⬝ᵥ v) := mul_pos hε hv_pos
    simpa only [star_trivial] using lt_of_lt_of_le hmul_pos hlim_ge
  exact ⟨hMst_posDef,
    omega_limit_posDef_is_equilibrium hτ hτ_lt hA sol hMst_posDef ⟨t_seq, ht_top, hconv⟩⟩

/-- If `M(t) ≥ ε I` uniformly on `[0, ∞)` for some `ε > 0`, then there exists at least one
omega-limit point `(Wst, Mst)`, and it is positive definite and an equilibrium with orthonormal
filters. -/
theorem uniform_lower_bound_exists_equilibrium_omega_limit {k n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {ε : ℝ} (hε : 0 < ε)
    (hM_lb : ∀ t : ℝ, 0 ≤ t → ∀ v : Fin k → ℝ,
      ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)) :
    ∃ (t_seq : ℕ → ℝ) (Wst : Fin k → Fin n → ℝ) (Mst : Fin k → Fin k → ℝ),
      Tendsto t_seq atTop atTop ∧
      Tendsto (fun m => (W (t_seq m), M (t_seq m))) atTop (𝓝 (Wst, Mst)) ∧
      (Matrix.of Mst).PosDef ∧
      rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
      rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
      ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 := by
  obtain ⟨t_seq, Wst, Mst, ht_top, hconv⟩ := exists_omega_limit_point hτ hτ_lt hA sol
  obtain ⟨hMst, hW0, hM0, horth⟩ :=
    uniform_lower_bound_omega_limit_is_equilibrium hτ hτ_lt hA sol hε hM_lb
      ⟨t_seq, ht_top, hconv⟩
  exact ⟨t_seq, Wst, Mst, ht_top, hconv, hMst, hW0, hM0, horth⟩

end HebbianBarbalatEquilibria
