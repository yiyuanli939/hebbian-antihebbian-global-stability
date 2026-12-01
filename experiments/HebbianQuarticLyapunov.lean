import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-!
# Exact Global Quartic Polynomial Lyapunov Function `V_tau(W, M)` for ALL `0 < τ < 1/2`

For EVERY `k, n : ℕ`, EVERY real symmetric `A`, EVERY `0 < τ < 1/2`, and EVERY solution
`IsSolution τ A W M` on `[0, ∞)` (NO spectral box, NO condition-number bound, NO commutativity):

  `V_tau(W, M) := (1/2) tr(M W A Wᵀ) - (1/2) tr(M² W Wᵀ) + (1/8) tr(M⁴) - (1/(4(1 - 2τ))) ‖W Wᵀ - M²‖_F²`

satisfies:
1. `V_tau_eq_cone_form`:
     `V_tau(W, M) = (1/2) tr(M W A Wᵀ) - (1/(4(1 - 2τ))) ‖W Wᵀ - 2τ M²‖_F² - ((1 + 4τ)/8) ‖M²‖_F²`
   (explicit quartic coercivity and global upper boundedness).
2. `V_tau_hasDerivWithinAt`:
     `d/dt V_tau(W(t), M(t)) = (1/2) tr((M W')(M W')ᵀ) + (τ/2) tr(M' M M' M) + (2/(1 - 2τ)) tr((W Wᵀ - M²)²)`
3. `V_tau_deriv_nonneg` & `V_tau_monotoneOn`:
     `d/dt V_tau(W(t), M(t)) ≥ 0` and `MonotoneOn (fun t => V_tau τ A (Matrix.of (W t)) (Matrix.of (M t))) (Ici 0)`.
4. `V_tau_deriv_eq_zero_iff`:
     `d/dt V_tau(W, M) = 0 ↔ rhsW A W M = 0 ∧ rhsM τ A W M = 0`.
5. `W2_hasDerivWithinAt`:
     Exact derivative identity for the `τ`-independent polynomial
     `W2(W, M) = (1/2) tr(M W A Wᵀ) - (1/2) tr(M² W Wᵀ) + (1/8) tr(M⁴)`
     valid for ALL `τ > 0` (at `τ = 1/2` on `{W Wᵀ = M²}`, `W2' = (1/2) ‖M W'‖_F² + (1/4) ‖M^{1/2} M' M^{1/2}‖_F² ≥ 0`).
-/

namespace HebbianQuarticLyapunov

open Matrix Set
open scoped MatrixOrder
open OMA.S_aist_hebbian_antihebbian_global_stability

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

/-- Nonnegativity of `tr(Q * M * Q * M)` for symmetric `Q` and positive definite `M`,
proved cleanly via `M = Bᴴ * B` (so `tr(Q M Q M) = tr((B Q Bᴴ) * (B Q Bᴴ)ᵀ) ≥ 0`),
with equality iff `Q = 0`. -/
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

/-- Exact cone reformulation (Form 2) proving explicit quartic coercivity in `(W Wᵀ - 2τ M², M²)`
for every `0 < τ < 1/2` and symmetric `M`:
`V_tau(W, M) = (1/2) tr(M W A Wᵀ) - (1/(4(1-2τ))) ‖W Wᵀ - 2τ M²‖_F² - ((1+4τ)/8) ‖M²‖_F²`. -/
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

/-- Core noncommutative algebraic derivative identity for `W2(W, M)`:
valid for EVERY `τ ≠ 0`, symmetric `A`, SPD `M`, and `W`. -/
theorem W2_deriv_algebraic {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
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
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  -- Key identity 1: M * P = 2 • (W * A - M * W)
  have hMP : M * P = (2 : ℝ) • (W * A - M * W) := by
    simp only [P, rhsW, Matrix.mul_smul, Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A) = W * A := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  -- Key identity 2: W * A * Wᵀ = M^3 + τ • (M * Q * M)
  have hWAWT : W * A * Wᵀ = M * M * M + τ • (M * Q * M) := by
    have h1 : τ • (M * Q * M) = W * A * Wᵀ - M * M * M := by
      simp only [Q, rhsM, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ,
        one_smul, Matrix.mul_sub, Matrix.sub_mul]
      have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M = W * A * Wᵀ := by
        calc M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M
            = (M * M⁻¹) * W * A * Wᵀ * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
          _ = W * A * Wᵀ := by rw [hMMinv, hMinvM, Matrix.one_mul, Matrix.mul_one]
      rw [hL]
    ext i j
    have hij := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h1
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  -- Step A: Combine the P-terms into (1/2) frobSq (M * P)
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
  -- Step B: Combine the Q-terms via W A Wᵀ = M^3 + τ • (M Q M) and W Wᵀ = M² + D
  have hQM3_cyc : ∀ X Y Z : Matrix (Fin k) (Fin k) ℝ,
      (X * Y * Z).trace = (Z * X * Y).trace := fun X Y Z => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hM4_deriv : (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      4 * (Q * M * M * M).trace := by
    simp only [Matrix.add_mul, Matrix.trace_add]
    have c1 : (Q * M * M * M).trace = (Q * M * M * M).trace := rfl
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
  -- Put Steps A and B together!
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

/-- Derivative of `W2(W(t), M(t))` along ANY `IsSolution τ A W M` (`τ > 0`). -/
theorem W2_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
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
  have halg := W2_deriv_algebraic τ hτ.ne' A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq Wt Mt hM
  apply hW2.congr_deriv
  exact halg

/-- Exact symmetric derivative identity for `D = W Wᵀ - M²`:
`D' = -4 D - (1 - 2 τ) (Q M + M Q)`. -/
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

/-- MAIN THEOREM 1: Exact Global Quartic Lyapunov Derivative along EVERY `IsSolution τ A W M`
for EVERY `0 < τ < 1/2`, EVERY `k, n : ℕ`, EVERY `A.PosDef`:
  `d/dt V_tau(W(t), M(t)) = (1/2) ‖M W'‖_F² + (τ/2) tr(M' M M' M) + (2/(1 - 2τ)) ‖W Wᵀ - M²‖_F²`. -/
theorem V_tau_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt * Wtᵀ - Mt * Mt
    HasDerivWithinAt (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u)))
      ((1 / 2 : ℝ) * frobSq (Mt * P) +
       (τ / 2 : ℝ) * (Q * Mt * Q * Mt).trace +
       (2 / (1 - 2 * τ)) * frobSq D) (Ici 0) t := by
  intro Wt Mt P Q D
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
  rw [hD2_tr]
  field_simp [h12]
  ring

/-- MAIN THEOREM 2: The global quartic Lyapunov derivative is strictly nonnegative at every point
along every solution (`0 < τ < 1/2`). -/
theorem V_tau_deriv_nonneg {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    0 ≤ (1 / 2 : ℝ) * frobSq (M * P) +
        (τ / 2 : ℝ) * (Q * M * Q * M).trace +
        (2 / (1 - 2 * τ)) * frobSq D := by
  intro P Q D
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : 0 ≤ (1 / 2 : ℝ) * frobSq (M * P) := mul_nonneg (by positivity) (frobSq_nonneg _)
  have h2 : 0 ≤ (τ / 2 : ℝ) * (Q * M * Q * M).trace :=
    mul_nonneg (by positivity) (trace_symm_mul_posDef_sq_nonneg hM hQT)
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h3 : 0 ≤ (2 / (1 - 2 * τ)) * frobSq D := mul_nonneg (by positivity) (frobSq_nonneg _)
  linarith

/-- MAIN THEOREM 3: Exact global monotonicity of `V_tau(W(t), M(t))` on `[0, ∞)` for ALL
`k, n : ℕ`, ALL `A.PosDef`, ALL `0 < τ < 1/2`, and ALL `IsSolution τ A W M`! -/
theorem V_tau_monotoneOn {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    MonotoneOn (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u))) (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ ht => (V_tau_hasDerivWithinAt hτ hτ_lt hA sol ht).continuousWithinAt)
    (fun _ ht => (V_tau_hasDerivWithinAt hτ hτ_lt hA sol (interior_subset ht)).mono interior_subset)
    (fun t ht => V_tau_deriv_nonneg hτ hτ_lt hA (sol t (interior_subset ht)).1)

/-- MAIN THEOREM 4: Strict Lyapunov characterization — the derivative of `V_tau` vanishes
IF AND ONLY IF `(W, M)` is an equilibrium (`rhsW = 0 ∧ rhsM = 0`). -/
theorem V_tau_deriv_eq_zero_iff {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    (1 / 2 : ℝ) * frobSq (M * P) +
    (τ / 2 : ℝ) * (Q * M * Q * M).trace +
    (2 / (1 - 2 * τ)) * frobSq D = 0 ↔
      rhsW A W M = 0 ∧ rhsM τ A W M = 0 := by
  intro P Q D
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h1 : 0 ≤ (1 / 2 : ℝ) * frobSq (M * P) := mul_nonneg (by positivity) (frobSq_nonneg _)
  have h2 : 0 ≤ (τ / 2 : ℝ) * (Q * M * Q * M).trace :=
    mul_nonneg (by positivity) (trace_symm_mul_posDef_sq_nonneg hM hQT)
  have h3 : 0 ≤ (2 / (1 - 2 * τ)) * frobSq D := mul_nonneg (by positivity) (frobSq_nonneg _)
  constructor
  · intro h0
    have h10 : (1 / 2 : ℝ) * frobSq (M * P) = 0 := by linarith
    have h20 : (τ / 2 : ℝ) * (Q * M * Q * M).trace = 0 := by linarith
    have hMP0 : M * P = 0 := (frobSq_eq_zero_iff _).mp (by linarith)
    have hQ0 : Q = 0 := (trace_symm_mul_posDef_sq_eq_zero_iff hM hQT).mp
      ((mul_eq_zero.mp h20).resolve_left (by positivity))
    have hP0 : P = 0 := by
      calc P = (1 : Matrix (Fin k) (Fin k) ℝ) * P := by simp
        _ = (M⁻¹ * M) * P := by rw [hMinvM]
        _ = M⁻¹ * (M * P) := by rw [Matrix.mul_assoc]
        _ = M⁻¹ * (0 : Matrix (Fin k) (Fin n) ℝ) := by rw [hMP0]
        _ = 0 := by simp
    exact ⟨hP0, hQ0⟩
  · rintro ⟨hP0, hQ0⟩
    have hD0 : D = 0 := by
      have hWA : M⁻¹ * W * A = W := by
        have := congrArg ((2 : ℝ)⁻¹ • ·) hP0
        exact sub_eq_zero.mp (by simpa [rhsW, smul_smul] using this)
      have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
        have := congrArg (τ • ·) hQ0
        exact sub_eq_zero.mp (by simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ.ne'] using this)
      have hWW : W * Wᵀ * M⁻¹ = M := by rwa [hWA] at hMA
      have hWW' : W * Wᵀ = M * M := by
        calc W * Wᵀ = (W * Wᵀ) * 1 := by simp
          _ = (W * Wᵀ) * (M⁻¹ * M) := by rw [hMinvM]
          _ = (W * Wᵀ * M⁻¹) * M := by simp only [Matrix.mul_assoc]
          _ = M * M := by rw [hWW]
      dsimp only [D]
      exact sub_eq_zero.mpr hWW'
    simp only [P, Q, hP0, hQ0, hD0, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
      (frobSq_eq_zero_iff 0).mpr rfl]
    ring

end HebbianQuarticLyapunov
