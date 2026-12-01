import HebbianQuarticLyapunov
import CodexCollapseFastTime

/-!
# Orthogonal Block Dissipation, Constant-Projector Superexponential Decay, and Single-Scale Limit

Formalization of the core algebraic and dynamical breakthroughs from Sections 4 and 5 of
`HebbianCollapseGeneralK.md`:

1. **Exact Orthogonal Block Dissipation Identity (Section 4, Lemma 4.1)**:
   For `0 < τ < 1/2`, `A.PosDef`, `B.PosDef`, `D.PosDef`, and block matrices
   `W_blk = Matrix.fromRows X Y`, `M_blk = Matrix.fromBlocks B 0 0 D`:
   - `block_dissipation_identity`:
     `D_tau τ A W_blk M_blk = D_tau τ A X B + D_tau τ A Y D + (1 / τ) * tr(B⁻¹ X A Yᵀ D⁻¹ Y A Xᵀ) + (4 / (1 - 2τ)) * frobSq (X * Yᵀ)`
   - `D_tau_conj_orth`: exact orthogonal conjugation invariance for `Q * Qᵀ = 1`
   - `block_cross_term_nonneg`: nonnegativity of the cross trace via `B⁻¹ = P_Bᵀ * P_B`, `D⁻¹ = P_Dᵀ * P_D`
   - `active_dissipation_le_total` and `active_dissipation_le_total_conj_orth`:
     monotonicity `D_tau τ A X B ≤ D_tau τ A W M`.

2. **Exact Constant-Projector Signed-Energy Superexponential Decay (Section 5)**:
   Using constant projectors `P_+ = 1 - Proj`, `P_- = Proj`, `J_κ = P_+ - κ • P_-` (`κ ∈ {1/2, 1}`),
   `Z(t) = Y(t) * A^{1/2}`, and `CodexCollapseFastTime.signed_energy_capture`, proves
   `frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t))` for `t ≥ T₁` (and all `t ≥ T₀`).

3. **Single-Scale Positive-Definite Limit of `e^{t/τ} D(t)` (Section 5)**:
   From `τ * D'(t) = f(t) * A * f(t)ᵀ - D(t)` and superexponential (or exponential-tail) decay
   of `f(t)`, proves that `t ↦ Real.exp (t / τ) • D t` converges to `D_∞.PosDef`,
   `d(t) := (D t).trace → 0`, and `P(t) := (d t)⁻¹ • D t → (D_∞.trace)⁻¹ • D_∞` (`PosDef`, trace 1).
   Combined with Part 2, `section5_superexp_and_single_scale_limit` yields Proposition 5.1 end-to-end.
-/

namespace HebbianBlockDissipation

open Matrix Set Filter
open scoped MatrixOrder Topology
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianQuarticLyapunov

/-! ### Section 1. Exact Orthogonal Block Dissipation Identity (Lemma 4.1) -/

/-- Generic `W`-vector-field `2 • (M⁻¹ * W * A - W)` over arbitrary finite index types. -/
noncomputable def rhsWG {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) : Matrix ι κ ℝ :=
  (2 : ℝ) • (M⁻¹ * W * A - W)

/-- Generic `M`-vector-field `τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)` over arbitrary finite index types. -/
noncomputable def rhsMG {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (τ : ℝ) (A : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)

/-- Exact quartic Lyapunov dissipation functional `D_tau`, defined over arbitrary finite row/column
index types so it applies identically to `Fin k` and to block index types `Fin r ⊕ Fin q`. -/
noncomputable def D_tau {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (τ : ℝ) (A : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ).trace +
  (τ / 2 : ℝ) * (rhsMG τ A W M * M * rhsMG τ A W M * M).trace +
  (2 / (1 - 2 * τ)) * ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)ᵀ).trace

/-- On `Fin k × Fin n`, `D_tau` coincides with the exact dissipation formula in
`HebbianQuarticLyapunov.V_tau_hasDerivWithinAt`. -/
theorem D_tau_eq_frobSq {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    D_tau τ A W M =
      (1 / 2 : ℝ) * frobSq (M * rhsW A W M) +
      (τ / 2 : ℝ) * (rhsM τ A W M * M * rhsM τ A W M * M).trace +
      (2 / (1 - 2 * τ)) * frobSq (W * Wᵀ - M * M) := rfl

/-- Along every `IsSolution τ A W M` (`0 < τ < 1/2`), `d/dt V_tau(W(t), M(t)) = D_tau τ A W(t) M(t)`. -/
theorem V_tau_hasDerivWithinAt_eq_D_tau {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u)))
      (D_tau τ A (Matrix.of (W t)) (Matrix.of (M t))) (Ici 0) t :=
  V_tau_hasDerivWithinAt hτ hτ_lt hA sol ht

/-- Nonnegativity of `D_tau` for `0 < τ < 1/2`, `A.PosDef`, `M.PosDef`. -/
theorem D_tau_nonneg {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    0 ≤ D_tau τ A W M :=
  V_tau_deriv_nonneg hτ hτ_lt hA hM

private theorem inv_conj_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q M : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) (hM : IsUnit M.det) :
    (Q * M * Qᵀ)⁻¹ = Q * M⁻¹ * Qᵀ := by
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  apply Matrix.inv_eq_right_inv
  calc (Q * M * Qᵀ) * (Q * M⁻¹ * Qᵀ)
      = Q * M * (Qᵀ * Q) * M⁻¹ * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (M * M⁻¹) * Qᵀ := by rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Q * Qᵀ := by rw [Matrix.mul_nonsing_inv M hM]; simp only [Matrix.mul_one]
    _ = 1 := hQ

/-- Exact orthogonal conjugation invariance of `D_tau`: for any orthogonal `Q` (`Q * Qᵀ = 1`)
and positive definite `M`, `D_tau τ A (Q * W) (Q * M * Qᵀ) = D_tau τ A W M`. -/
theorem D_tau_conj_orth {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (τ : ℝ) (A : Matrix κ κ ℝ) (W : Matrix ι κ ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {Q : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) :
    D_tau τ A (Q * W) (Q * M * Qᵀ) = D_tau τ A W M := by
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hinv : (Q * M * Qᵀ)⁻¹ = Q * M⁻¹ * Qᵀ := inv_conj_orth hQ hdetM
  have hrW : rhsWG A (Q * W) (Q * M * Qᵀ) = Q * rhsWG A W M := by
    simp only [rhsWG, hinv, Matrix.mul_smul, Matrix.mul_sub]
    congr 2
    calc (Q * M⁻¹ * Qᵀ) * (Q * W) * A
        = Q * M⁻¹ * (Qᵀ * Q) * W * A := by simp only [Matrix.mul_assoc]
      _ = Q * (M⁻¹ * W * A) := by rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hMrW : (Q * M * Qᵀ) * rhsWG A (Q * W) (Q * M * Qᵀ) = Q * (M * rhsWG A W M) := by
    rw [hrW]
    calc (Q * M * Qᵀ) * (Q * rhsWG A W M)
        = Q * M * (Qᵀ * Q) * rhsWG A W M := by simp only [Matrix.mul_assoc]
      _ = Q * (M * rhsWG A W M) := by rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hrM : rhsMG τ A (Q * W) (Q * M * Qᵀ) = Q * rhsMG τ A W M * Qᵀ := by
    simp only [rhsMG, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.transpose_mul]
    congr 2
    calc (Q * M⁻¹ * Qᵀ) * (Q * W) * A * (Wᵀ * Qᵀ) * (Q * M⁻¹ * Qᵀ)
        = Q * M⁻¹ * (Qᵀ * Q) * W * A * Wᵀ * (Qᵀ * Q) * M⁻¹ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (M⁻¹ * W * A * Wᵀ * M⁻¹) * Qᵀ := by
          rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hD : (Q * W) * (Q * W)ᵀ - (Q * M * Qᵀ) * (Q * M * Qᵀ) = Q * (W * Wᵀ - M * M) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc (Q * M * Qᵀ) * (Q * M * Qᵀ)
          = Q * M * (Qᵀ * Q) * M * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (M * M) * Qᵀ := by rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr1 : ((Q * (M * rhsWG A W M)) * (Q * (M * rhsWG A W M))ᵀ).trace =
      ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ).trace := by
    rw [Matrix.transpose_mul]
    calc (Q * (M * rhsWG A W M) * ((M * rhsWG A W M)ᵀ * Qᵀ)).trace
        = ((Q * ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ)) * Qᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Qᵀ * (Q * ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Qᵀ * Q) * ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ).trace := by rw [hQTQ, Matrix.one_mul]
  have htr2 : ((Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ) *
      (Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ)).trace =
      (rhsMG τ A W M * M * rhsMG τ A W M * M).trace := by
    have hmul : (Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ) *
        (Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ) =
        Q * (rhsMG τ A W M * M * rhsMG τ A W M * M) * Qᵀ := by
      calc (Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ) *
            (Q * rhsMG τ A W M * Qᵀ) * (Q * M * Qᵀ)
          = Q * rhsMG τ A W M * (Qᵀ * Q) * M * (Qᵀ * Q) * rhsMG τ A W M * (Qᵀ * Q) * M * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (rhsMG τ A W M * M * rhsMG τ A W M * M) * Qᵀ := by
              rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  have htr3 : ((Q * (W * Wᵀ - M * M) * Qᵀ) * (Q * (W * Wᵀ - M * M) * Qᵀ)ᵀ).trace =
      ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)ᵀ).trace := by
    have hmul : (Q * (W * Wᵀ - M * M) * Qᵀ) * (Q * (W * Wᵀ - M * M) * Qᵀ)ᵀ =
        Q * ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)ᵀ) * Qᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Q * (W * Wᵀ - M * M) * Qᵀ * (Q * ((W * Wᵀ - M * M)ᵀ * Qᵀ))
          = Q * (W * Wᵀ - M * M) * (Qᵀ * Q) * (W * Wᵀ - M * M)ᵀ * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)ᵀ) * Qᵀ := by
              rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  unfold D_tau
  rw [hMrW, hrM, hD, htr1, htr2, htr3]

private theorem submatrix_mul_equiv {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    (e : ι ≃ ι') (X : Matrix μ ι ℝ) (Y : Matrix ι κ ℝ) :
    X.submatrix id e.symm * Y.submatrix e.symm id = X * Y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp e.symm (fun k => X i k * Y k j)

private theorem submatrix_mul_left_equiv {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    (e : ι ≃ ι') (X : Matrix ι κ ℝ) (Y : Matrix κ μ ℝ) :
    X.submatrix e.symm id * Y = (X * Y).submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

private theorem submatrix_mul_right_equiv {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    (e : ι ≃ ι') (X : Matrix μ κ ℝ) (Y : Matrix κ ι ℝ) :
    X * Y.submatrix id e.symm = (X * Y).submatrix id e.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

private theorem submatrix_mul_both_equiv {ι ι' κ : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (X : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    X.submatrix e.symm e.symm * Y.submatrix e.symm id = (X * Y).submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp e.symm (fun k => X (e.symm i) k * Y k j)

private theorem submatrix_mul_sq_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (X Y : Matrix ι ι ℝ) :
    X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm = (X * Y).submatrix e.symm e.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => X (e.symm i) k * Y k (e.symm j))

private theorem submatrix_one_equiv {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') : (1 : Matrix ι ι ℝ).submatrix e.symm e.symm = 1 := by
  ext i j
  simp [Matrix.one_apply]

private theorem submatrix_inv_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') {M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    (M.submatrix e.symm e.symm)⁻¹ = M⁻¹.submatrix e.symm e.symm := by
  apply Matrix.inv_eq_right_inv
  rw [submatrix_mul_sq_equiv, Matrix.mul_nonsing_inv M hM, submatrix_one_equiv]

private theorem trace_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (X : Matrix ι ι ℝ) :
    (X.submatrix e.symm e.symm).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => X k k)

/-- Exact reindexing invariance of `D_tau` under any equivalence `e : ι ≃ ι'` of row indices. -/
theorem D_tau_reindex {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] (e : ι ≃ ι') (τ : ℝ) (A : Matrix κ κ ℝ) (W : Matrix ι κ ℝ)
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    D_tau τ A (W.submatrix e.symm id) (M.submatrix e.symm e.symm) = D_tau τ A W M := by
  have hinv : (M.submatrix e.symm e.symm)⁻¹ = M⁻¹.submatrix e.symm e.symm :=
    submatrix_inv_equiv e hM
  have hrW : rhsWG A (W.submatrix e.symm id) (M.submatrix e.symm e.symm) =
      (rhsWG A W M).submatrix e.symm id := by
    simp only [rhsWG, hinv, submatrix_mul_both_equiv, submatrix_mul_left_equiv]
    ext i j; simp
  have hMrW : M.submatrix e.symm e.symm *
      rhsWG A (W.submatrix e.symm id) (M.submatrix e.symm e.symm) =
      (M * rhsWG A W M).submatrix e.symm id := by
    rw [hrW, submatrix_mul_both_equiv]
  have hrM : rhsMG τ A (W.submatrix e.symm id) (M.submatrix e.symm e.symm) =
      (rhsMG τ A W M).submatrix e.symm e.symm := by
    have hWT : (W.submatrix e.symm id)ᵀ = Wᵀ.submatrix id e.symm := by ext i j; rfl
    simp only [rhsMG, hinv, hWT, submatrix_mul_both_equiv, submatrix_mul_left_equiv,
      submatrix_mul_right_equiv, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp,
      submatrix_mul_sq_equiv]
    ext i j; simp
  have hD : W.submatrix e.symm id * (W.submatrix e.symm id)ᵀ -
      M.submatrix e.symm e.symm * M.submatrix e.symm e.symm =
      (W * Wᵀ - M * M).submatrix e.symm e.symm := by
    have hWW : W.submatrix e.symm id * (W.submatrix e.symm id)ᵀ =
        (W * Wᵀ).submatrix e.symm e.symm := by
      ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [hWW, submatrix_mul_sq_equiv]
    ext i j; simp
  have h1 : ((M * rhsWG A W M).submatrix e.symm id *
      ((M * rhsWG A W M).submatrix e.symm id)ᵀ).trace =
      ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ).trace := by
    have hprod : (M * rhsWG A W M).submatrix e.symm id *
        ((M * rhsWG A W M).submatrix e.symm id)ᵀ =
        ((M * rhsWG A W M) * (M * rhsWG A W M)ᵀ).submatrix e.symm e.symm := by
      ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [hprod, trace_submatrix_equiv]
  have h2 : ((rhsMG τ A W M).submatrix e.symm e.symm * M.submatrix e.symm e.symm *
      (rhsMG τ A W M).submatrix e.symm e.symm * M.submatrix e.symm e.symm).trace =
      (rhsMG τ A W M * M * rhsMG τ A W M * M).trace := by
    simp only [submatrix_mul_sq_equiv, trace_submatrix_equiv]
  have h3 : ((W * Wᵀ - M * M).submatrix e.symm e.symm *
      ((W * Wᵀ - M * M).submatrix e.symm e.symm)ᵀ).trace =
      ((W * Wᵀ - M * M) * (W * Wᵀ - M * M)ᵀ).trace := by
    have hT : ((W * Wᵀ - M * M).submatrix e.symm e.symm)ᵀ =
        (W * Wᵀ - M * M)ᵀ.submatrix e.symm e.symm := by ext i j; rfl
    rw [hT, submatrix_mul_sq_equiv, trace_submatrix_equiv]
  unfold D_tau
  rw [hMrW, hrM, hD, h1, h2, h3]

private theorem trace_fromBlocks_eq {r q : ℕ}
    (P₁₁ : Matrix (Fin r) (Fin r) ℝ) (P₁₂ : Matrix (Fin r) (Fin q) ℝ)
    (P₂₁ : Matrix (Fin q) (Fin r) ℝ) (P₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    (Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂).trace = P₁₁.trace + P₂₂.trace := by
  simp [Matrix.trace, Matrix.diag]

private theorem inv_fromBlocks_diag {r q : ℕ}
    {B : Matrix (Fin r) (Fin r) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hB : IsUnit B.det) (hD : IsUnit D.det) :
    (Matrix.fromBlocks B 0 0 D)⁻¹ = Matrix.fromBlocks B⁻¹ 0 0 D⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_nonsing_inv B hB, Matrix.mul_nonsing_inv D hD, Matrix.fromBlocks_one]

/-- MAIN THEOREM 1 (Lemma 4.1 of `HebbianCollapseGeneralK.md`):
Exact orthogonal block dissipation decomposition identity. -/
theorem block_dissipation_identity {r q n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef)
    {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosDef)
    (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ) :
    D_tau τ A (Matrix.fromRows X Y) (Matrix.fromBlocks B 0 0 D) =
      D_tau τ A X B + D_tau τ A Y D +
      (1 / τ) * (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace +
      (4 / (1 - 2 * τ)) * frobSq (X * Yᵀ) := by
  have _ := hτ_lt
  have _ := hA
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdetB
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdetB
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hdetD
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdetD
  let Wblk := Matrix.fromRows X Y
  let Mblk := Matrix.fromBlocks B 0 0 D
  have hMinv : Mblk⁻¹ = Matrix.fromBlocks B⁻¹ 0 0 D⁻¹ := inv_fromBlocks_diag hdetB hdetD
  -- Term 1: Mblk * rhsWG A Wblk Mblk = fromRows (B * rhsWG A X B) (D * rhsWG A Y D)
  have hMblk_inv_mul : Mblk * Mblk⁻¹ = 1 := by
    rw [hMinv, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hBBinv, hDDinv,
      Matrix.fromBlocks_one]
  have hMrW : Mblk * rhsWG A Wblk Mblk =
      Matrix.fromRows (B * rhsWG A X B) (D * rhsWG A Y D) := by
    have hL : Mblk * rhsWG A Wblk Mblk = (2 : ℝ) • (Wblk * A - Mblk * Wblk) := by
      simp only [rhsWG, Matrix.mul_smul, Matrix.mul_sub]
      have : Mblk * (Mblk⁻¹ * Wblk * A) = Wblk * A := by
        simp only [← Matrix.mul_assoc, hMblk_inv_mul, Matrix.one_mul]
      rw [this]
    have hLB : B * rhsWG A X B = (2 : ℝ) • (X * A - B * X) := by
      simp only [rhsWG, Matrix.mul_smul, Matrix.mul_sub]
      have : B * (B⁻¹ * X * A) = X * A := by
        simp only [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]
      rw [this]
    have hLD : D * rhsWG A Y D = (2 : ℝ) • (Y * A - D * Y) := by
      simp only [rhsWG, Matrix.mul_smul, Matrix.mul_sub]
      have : D * (D⁻¹ * Y * A) = Y * A := by
        simp only [← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
      rw [this]
    rw [hL, hLB, hLD]
    have hWA : Wblk * A = Matrix.fromRows (X * A) (Y * A) := Matrix.fromRows_mul X Y A
    have hMW : Mblk * Wblk = Matrix.fromRows (B * X) (D * Y) := by
      rw [Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.zero_mul, add_zero, zero_add]
    rw [hWA, hMW]
    ext i j
    cases i <;> simp
  have hterm1 : ((Mblk * rhsWG A Wblk Mblk) * (Mblk * rhsWG A Wblk Mblk)ᵀ).trace =
      ((B * rhsWG A X B) * (B * rhsWG A X B)ᵀ).trace +
      ((D * rhsWG A Y D) * (D * rhsWG A Y D)ᵀ).trace := by
    rw [hMrW, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, trace_fromBlocks_eq]
  -- Term 2: rhsMG * Mblk block decomposition
  have hQM : rhsMG τ A Wblk Mblk * Mblk =
      Matrix.fromBlocks (rhsMG τ A X B * B) (τ⁻¹ • (B⁻¹ * X * A * Yᵀ))
        (τ⁻¹ • (D⁻¹ * Y * A * Xᵀ)) (rhsMG τ A Y D * D) := by
    have hMblk_mul_inv : Mblk⁻¹ * Mblk = 1 := by
      rw [hMinv, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hBinvB, hDinvD,
        Matrix.fromBlocks_one]
    have hblk_eq : rhsMG τ A Wblk Mblk * Mblk = τ⁻¹ • (Mblk⁻¹ * Wblk * A * Wblkᵀ - Mblk * Mblk) := by
      simp only [rhsMG, Matrix.smul_mul, Matrix.sub_mul]
      congr 2
      calc Mblk⁻¹ * Wblk * A * Wblkᵀ * Mblk⁻¹ * Mblk
          = Mblk⁻¹ * Wblk * A * Wblkᵀ * (Mblk⁻¹ * Mblk) := by simp only [Matrix.mul_assoc]
        _ = Mblk⁻¹ * Wblk * A * Wblkᵀ := by rw [hMblk_mul_inv, Matrix.mul_one]
    have hB_eq : rhsMG τ A X B * B = τ⁻¹ • (B⁻¹ * X * A * Xᵀ - B * B) := by
      simp only [rhsMG, Matrix.smul_mul, Matrix.sub_mul]
      congr 2
      calc B⁻¹ * X * A * Xᵀ * B⁻¹ * B
          = B⁻¹ * X * A * Xᵀ * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * X * A * Xᵀ := by rw [hBinvB, Matrix.mul_one]
    have hD_eq : rhsMG τ A Y D * D = τ⁻¹ • (D⁻¹ * Y * A * Yᵀ - D * D) := by
      simp only [rhsMG, Matrix.smul_mul, Matrix.sub_mul]
      congr 2
      calc D⁻¹ * Y * A * Yᵀ * D⁻¹ * D
          = D⁻¹ * Y * A * Yᵀ * (D⁻¹ * D) := by simp only [Matrix.mul_assoc]
        _ = D⁻¹ * Y * A * Yᵀ := by rw [hDinvD, Matrix.mul_one]
    have hMinvW : Mblk⁻¹ * Wblk = Matrix.fromRows (B⁻¹ * X) (D⁻¹ * Y) := by
      rw [hMinv, Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.zero_mul, add_zero, zero_add]
    have hMinvWAWT : Mblk⁻¹ * Wblk * A * Wblkᵀ =
        Matrix.fromBlocks (B⁻¹ * X * A * Xᵀ) (B⁻¹ * X * A * Yᵀ)
          (D⁻¹ * Y * A * Xᵀ) (D⁻¹ * Y * A * Yᵀ) := by
      rw [hMinvW, Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    have hM2 : Mblk * Mblk = Matrix.fromBlocks (B * B) 0 0 (D * D) := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hblk_eq, hB_eq, hD_eq, hMinvWAWT, hM2]
    ext i j
    cases i <;> cases j <;> simp
  have hterm2 : (rhsMG τ A Wblk Mblk * Mblk * rhsMG τ A Wblk Mblk * Mblk).trace =
      (rhsMG τ A X B * B * rhsMG τ A X B * B).trace +
      (rhsMG τ A Y D * D * rhsMG τ A Y D * D).trace +
      (2 * τ⁻¹ * τ⁻¹) * (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace := by
    have hassoc : rhsMG τ A Wblk Mblk * Mblk * rhsMG τ A Wblk Mblk * Mblk =
        (rhsMG τ A Wblk Mblk * Mblk) * (rhsMG τ A Wblk Mblk * Mblk) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hQM, Matrix.fromBlocks_multiply, trace_fromBlocks_eq, Matrix.trace_add,
      Matrix.trace_add]
    have hcross_comm : ((τ⁻¹ • (D⁻¹ * Y * A * Xᵀ)) * (τ⁻¹ • (B⁻¹ * X * A * Yᵀ))).trace =
        ((τ⁻¹ • (B⁻¹ * X * A * Yᵀ)) * (τ⁻¹ • (D⁻¹ * Y * A * Xᵀ))).trace :=
      Matrix.trace_mul_comm _ _
    rw [hcross_comm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  -- Term 3: Wblk * Wblkᵀ - Mblk * Mblk block decomposition
  have hDiff : Wblk * Wblkᵀ - Mblk * Mblk =
      Matrix.fromBlocks (X * Xᵀ - B * B) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ - D * D) := by
    have hWWT : Wblk * Wblkᵀ = Matrix.fromBlocks (X * Xᵀ) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ) := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    have hM2 : Mblk * Mblk = Matrix.fromBlocks (B * B) 0 0 (D * D) := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hWWT, hM2]
    ext i j
    cases i <;> cases j <;> simp
  have hterm3 : ((Wblk * Wblkᵀ - Mblk * Mblk) * (Wblk * Wblkᵀ - Mblk * Mblk)ᵀ).trace =
      ((X * Xᵀ - B * B) * (X * Xᵀ - B * B)ᵀ).trace +
      ((Y * Yᵀ - D * D) * (Y * Yᵀ - D * D)ᵀ).trace +
      2 * frobSq (X * Yᵀ) := by
    rw [hDiff, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, trace_fromBlocks_eq,
      Matrix.trace_add, Matrix.trace_add]
    have hYX : (Y * Xᵀ * (Y * Xᵀ)ᵀ).trace = frobSq (X * Yᵀ) := by
      unfold frobSq
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Matrix.trace_mul_comm]
    have hXY : (X * Yᵀ * (X * Yᵀ)ᵀ).trace = frobSq (X * Yᵀ) := rfl
    rw [hYX, hXY]
    ring
  -- Combine all three terms
  unfold D_tau
  change (1 / 2 : ℝ) * ((Mblk * rhsWG A Wblk Mblk) * (Mblk * rhsWG A Wblk Mblk)ᵀ).trace +
    (τ / 2 : ℝ) * (rhsMG τ A Wblk Mblk * Mblk * rhsMG τ A Wblk Mblk * Mblk).trace +
    (2 / (1 - 2 * τ)) * ((Wblk * Wblkᵀ - Mblk * Mblk) * (Wblk * Wblkᵀ - Mblk * Mblk)ᵀ).trace = _
  rw [hterm1, hterm2, hterm3]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  field_simp [hτ_ne]
  ring

private theorem posDef_fromBlocks_diag {r q : ℕ}
    {B : Matrix (Fin r) (Fin r) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hB : B.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks B 0 0 D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).eq]
  · let v₁ : Fin r → ℝ := v ∘ Sum.inl
    let v₂ : Fin q → ℝ := v ∘ Sum.inr
    have hquad : star v ⬝ᵥ (Matrix.fromBlocks B 0 0 D *ᵥ v) =
        star v₁ ⬝ᵥ (B *ᵥ v₁) + star v₂ ⬝ᵥ (D *ᵥ v₂) := by
      have hv_eq : v = Sum.elim v₁ v₂ := by ext x; cases x <;> rfl
      conv_lhs => rw [hv_eq]
      rw [Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, star_trivial,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hquad]
    by_cases h1 : v₁ = 0
    · have h2 : v₂ ≠ 0 := by
        intro h2
        apply hv
        ext x
        cases x with
        | inl i => exact congrFun h1 i
        | inr j => exact congrFun h2 j
      have hp1 : 0 ≤ star v₁ ⬝ᵥ (B *ᵥ v₁) := hB.posSemidef.dotProduct_mulVec_nonneg v₁
      have hp2 : 0 < star v₂ ⬝ᵥ (D *ᵥ v₂) := hD.dotProduct_mulVec_pos h2
      linarith
    · have hp1 : 0 < star v₁ ⬝ᵥ (B *ᵥ v₁) := hB.dotProduct_mulVec_pos h1
      have hp2 : 0 ≤ star v₂ ⬝ᵥ (D *ᵥ v₂) := hD.posSemidef.dotProduct_mulVec_nonneg v₂
      linarith

/-- Exact block dissipation identity conjugated by any orthogonal matrix `Q` on `Fin (r + q)`. -/
theorem block_dissipation_identity_conj_orth {r q n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef)
    {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosDef)
    (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ)
    {Q : Matrix (Fin (r + q)) (Fin (r + q)) ℝ} (hQ : Q * Qᵀ = 1) :
    let Wblk := (Matrix.fromRows X Y).submatrix finSumFinEquiv.symm id
    let Mblk := (Matrix.fromBlocks B 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    D_tau τ A (Q * Wblk) (Q * Mblk * Qᵀ) =
      D_tau τ A X B + D_tau τ A Y D +
      (1 / τ) * (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace +
      (4 / (1 - 2 * τ)) * frobSq (X * Yᵀ) := by
  intro Wblk Mblk
  have hBD : (Matrix.fromBlocks B 0 0 D).PosDef := posDef_fromBlocks_diag hB hD
  have hMblk_pos : Mblk.PosDef := hBD.submatrix finSumFinEquiv.symm.injective
  have hdetBD : IsUnit (Matrix.fromBlocks B 0 0 D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hBD.isUnit
  rw [D_tau_conj_orth τ A Wblk hMblk_pos hQ,
    D_tau_reindex finSumFinEquiv τ A (Matrix.fromRows X Y) hdetBD,
    block_dissipation_identity hτ hτ_lt hA hB hD X Y]

/-- Nonnegativity of the off-diagonal dissipation cross term:
`tr(B⁻¹ (X A Yᵀ) D⁻¹ (Y A Xᵀ)) = frobSq (P_B * (X * A * Yᵀ) * P_Dᵀ) ≥ 0`
using Cholesky/square-root factorizations `B⁻¹ = P_Bᵀ * P_B` and `D⁻¹ = P_Dᵀ * P_D`. -/
theorem block_cross_term_nonneg {r q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef)
    {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosDef)
    (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ) :
    0 ≤ (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace := by
  have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  obtain ⟨PB, hPB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.inv.posSemidef.nonneg
  obtain ⟨PD, hPD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.inv.posSemidef.nonneg
  have hBinv : B⁻¹ = PBᵀ * PB := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hPB
  have hDinv : D⁻¹ = PDᵀ * PD := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hPD
  let C : Matrix (Fin r) (Fin q) ℝ := X * A * Yᵀ
  have hCT : Cᵀ = Y * A * Xᵀ := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hAT, Matrix.mul_assoc]
  have htr : (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace = frobSq (PB * C * PDᵀ) := by
    unfold frobSq
    rw [← hCT, hBinv, hDinv]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (PBᵀ * PB * C * (PDᵀ * PD) * Cᵀ).trace
        = (PBᵀ * (PB * C * PDᵀ * (PD * Cᵀ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((PB * C * PDᵀ * (PD * Cᵀ)) * PBᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (PB * C * PDᵀ * (PD * (Cᵀ * PBᵀ))).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact frobSq_nonneg _

/-- Key monotonicity corollary (Lemma 4.1, equation (4.2)):
the active block dissipation is bounded above by the full dissipation. -/
theorem active_dissipation_le_total {r q n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef)
    {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosDef)
    (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ) :
    D_tau τ A X B ≤ D_tau τ A (Matrix.fromRows X Y) (Matrix.fromBlocks B 0 0 D) := by
  rw [block_dissipation_identity hτ hτ_lt hA hB hD X Y]
  have h1 : 0 ≤ D_tau τ A Y D := D_tau_nonneg hτ hτ_lt hA hD
  have h2 : 0 ≤ (1 / τ) * (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace :=
    mul_nonneg (by positivity) (block_cross_term_nonneg hA hB hD X Y)
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h3 : 0 ≤ (4 / (1 - 2 * τ)) * frobSq (X * Yᵀ) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  linarith

/-- Orthogonal-frame monotonicity corollary on `Fin (r + q)`:
for any orthogonal frame `Q` (`Q * Qᵀ = 1`), `D_tau τ A X B ≤ D_tau τ A W M`. -/
theorem active_dissipation_le_total_conj_orth {r q n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef)
    {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosDef)
    (X : Matrix (Fin r) (Fin n) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ)
    {Q : Matrix (Fin (r + q)) (Fin (r + q)) ℝ} (hQ : Q * Qᵀ = 1) :
    let Wblk := (Matrix.fromRows X Y).submatrix finSumFinEquiv.symm id
    let Mblk := (Matrix.fromBlocks B 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    D_tau τ A X B ≤ D_tau τ A (Q * Wblk) (Q * Mblk * Qᵀ) := by
  intro Wblk Mblk
  rw [block_dissipation_identity_conj_orth hτ hτ_lt hA hB hD X Y hQ]
  have h1 : 0 ≤ D_tau τ A Y D := D_tau_nonneg hτ hτ_lt hA hD
  have h2 : 0 ≤ (1 / τ) * (B⁻¹ * (X * A * Yᵀ) * D⁻¹ * (Y * A * Xᵀ)).trace :=
    mul_nonneg (by positivity) (block_cross_term_nonneg hA hB hD X Y)
  have h12 : 0 < 1 - 2 * τ := by linarith
  have h3 : 0 ≤ (4 / (1 - 2 * τ)) * frobSq (X * Yᵀ) :=
    mul_nonneg (by positivity) (frobSq_nonneg _)
  linarith

/-! ### Section 2. Constant-Projector Signed-Energy Superexponential Decay (Section 5) -/

private theorem posDef_exists_spectral_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ ℓ h : ℝ, 0 < ℓ ∧ 0 < h ∧ (A - ℓ • 1).PosSemidef ∧ (h • 1 - A).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i; exact Fin.elim0 i, fun x => ?_⟩
      simp
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i; exact Fin.elim0 i, fun x => ?_⟩
      simp
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let eig := hA.isHermitian.eigenvalues
    let ℓ := Finset.univ.inf' Finset.univ_nonempty eig
    let h := Finset.univ.sup' Finset.univ_nonempty eig
    have hℓ_pos : 0 < ℓ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hA.eigenvalues_pos i
    have hh_pos : 0 < h :=
      lt_of_lt_of_le (hA.eigenvalues_pos ⟨0, Nat.pos_of_ne_zero hn⟩)
        (Finset.le_sup' eig (Finset.mem_univ _))
    have hU : (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have hspec := hA.isHermitian.spectral_theorem
    have hlow : (A - ℓ • 1).PosSemidef := by
      let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
      have heq : A - ℓ • 1 = U * Matrix.diagonal (fun i => eig i - ℓ) * Uᴴ := by
        have h1 : A = U * Matrix.diagonal (RCLike.ofReal ∘ eig) * Uᴴ := by
          simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
        have h2 : ℓ • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => ℓ) * Uᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin n => ℓ) = ℓ • (1 : Matrix (Fin n) (Fin n) ℝ) by
            ext i j; by_cases hij : i = j <;> simp [hij]]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          have hU' : U * Uᴴ = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose] using hU
          rw [hU']
        rw [h1, h2]
        have hdiag : Matrix.diagonal (fun i => eig i - ℓ) =
            Matrix.diagonal (RCLike.ofReal ∘ eig) - Matrix.diagonal (fun _ => ℓ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
      exact sub_nonneg.mpr (Finset.inf'_le eig (Finset.mem_univ i))
    have hhigh : (h • 1 - A).PosSemidef := by
      let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
      have heq : h • 1 - A = U * Matrix.diagonal (fun i => h - eig i) * Uᴴ := by
        have h1 : A = U * Matrix.diagonal (RCLike.ofReal ∘ eig) * Uᴴ := by
          simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
        have h2 : h • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => h) * Uᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin n => h) = h • (1 : Matrix (Fin n) (Fin n) ℝ) by
            ext i j; by_cases hij : i = j <;> simp [hij]]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          have hU' : U * Uᴴ = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose] using hU
          rw [hU']
        rw [h1, h2]
        have hdiag : Matrix.diagonal (fun i => h - eig i) =
            Matrix.diagonal (fun _ => h) - Matrix.diagonal (RCLike.ofReal ∘ eig) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
      exact sub_nonneg.mpr (Finset.le_sup' eig (Finset.mem_univ i))
    exact ⟨ℓ, h, hℓ_pos, hh_pos, hlow, hhigh⟩

/-- Every positive semidefinite matrix satisfies `D ⪯ (tr D) • 1`. -/
theorem posSemidef_trace_smul_one_sub {q : ℕ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hD : D.PosSemidef) : (D.trace • (1 : Matrix (Fin q) (Fin q) ℝ) - D).PosSemidef := by
  let eig := hD.isHermitian.eigenvalues
  let U : Matrix (Fin q) (Fin q) ℝ := hD.isHermitian.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hD.isHermitian.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal eig * Uᴴ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hD.isHermitian.spectral_theorem
  have htr : D.trace = ∑ i : Fin q, eig i := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle]
    have hU' : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hD.isHermitian.eigenvectorUnitary
    rw [hU', Matrix.one_mul, Matrix.trace_diagonal]
  have heq : D.trace • 1 - D = U * Matrix.diagonal (fun i => D.trace - eig i) * Uᴴ := by
    have h2 : D.trace • (1 : Matrix (Fin q) (Fin q) ℝ) =
        U * Matrix.diagonal (fun _ => D.trace) * Uᴴ := by
      rw [show Matrix.diagonal (fun _ : Fin q => D.trace) =
          D.trace • (1 : Matrix (Fin q) (Fin q) ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    have hdiag : Matrix.diagonal (fun i => D.trace - eig i) =
        Matrix.diagonal (fun _ => D.trace) - Matrix.diagonal eig := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc D.trace • 1 - D
        = U * Matrix.diagonal (fun _ => D.trace) * Uᴴ - U * Matrix.diagonal eig * Uᴴ := by
            rw [h2]; conv_lhs => arg 2; rw [hspec]
      _ = U * (Matrix.diagonal (fun _ => D.trace) - Matrix.diagonal eig) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => D.trace - eig i) * Uᴴ := by rw [← hdiag]
  rw [heq]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  rw [htr, sub_nonneg]
  exact Finset.single_le_sum (fun j _ => hD.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem cfc_sqrt_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hpsd : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_left (by rw [hsq]; exact hA.isUnit))

private theorem posDef_inv_lower_bound {q : ℕ} {D : Matrix (Fin q) (Fin q) ℝ} {M : ℝ}
    (hD : D.PosDef) (hM : 0 < M) (hbound : (M • (1 : Matrix (Fin q) (Fin q) ℝ) - D).PosSemidef) :
    (D⁻¹ - M⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef := by
  let P := CFC.sqrt D
  have hP_pos : P.PosDef := cfc_sqrt_posDef hD
  have hP_sq : P * P = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pos.isUnit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hPinvH : (P⁻¹)ᴴ = P⁻¹ := hP_pos.inv.isHermitian.eq
  have hPinv_sq : P⁻¹ * P⁻¹ = D⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    calc (P⁻¹ * P⁻¹) * D = (P⁻¹ * P⁻¹) * (P * P) := by rw [hP_sq]
      _ = P⁻¹ * (P⁻¹ * P) * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * P := by rw [hPinvP, Matrix.mul_one, hPinvP]
      _ = 1 := hPinvP
  have hconj : ((P⁻¹)ᴴ * (M • (1 : Matrix (Fin q) (Fin q) ℝ) - D) * P⁻¹).PosSemidef :=
    hbound.conjTranspose_mul_mul_same P⁻¹
  have hsimp : (P⁻¹)ᴴ * (M • (1 : Matrix (Fin q) (Fin q) ℝ) - D) * P⁻¹ = M • D⁻¹ - 1 := by
    rw [hPinvH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hPinv_sq]
    congr 1
    calc P⁻¹ * D * P⁻¹ = P⁻¹ * (P * P) * P⁻¹ := by rw [hP_sq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPinvP, hPPinv, Matrix.mul_one]
  rw [hsimp] at hconj
  have hsmul : (M⁻¹ • (M • D⁻¹ - (1 : Matrix (Fin q) (Fin q) ℝ))).PosSemidef :=
    hconj.smul (inv_nonneg.mpr hM.le)
  have heq : M⁻¹ • (M • D⁻¹ - (1 : Matrix (Fin q) (Fin q) ℝ)) = D⁻¹ - M⁻¹ • 1 := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
  rwa [heq] at hsmul

private theorem posDef_inv_upper_bound {q : ℕ} {D : Matrix (Fin q) (Fin q) ℝ} {m : ℝ}
    (hD : D.PosDef) (hm : 0 < m) (hbound : (D - m • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef) :
    (m⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ) - D⁻¹).PosSemidef := by
  let P := CFC.sqrt D
  have hP_pos : P.PosDef := cfc_sqrt_posDef hD
  have hP_sq : P * P = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pos.isUnit
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hPinvH : (P⁻¹)ᴴ = P⁻¹ := hP_pos.inv.isHermitian.eq
  have hPinv_sq : P⁻¹ * P⁻¹ = D⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    calc (P⁻¹ * P⁻¹) * D = (P⁻¹ * P⁻¹) * (P * P) := by rw [hP_sq]
      _ = P⁻¹ * (P⁻¹ * P) * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * P := by rw [hPinvP, Matrix.mul_one, hPinvP]
      _ = 1 := hPinvP
  have hconj : ((P⁻¹)ᴴ * (D - m • (1 : Matrix (Fin q) (Fin q) ℝ)) * P⁻¹).PosSemidef :=
    hbound.conjTranspose_mul_mul_same P⁻¹
  have hsimp : (P⁻¹)ᴴ * (D - m • (1 : Matrix (Fin q) (Fin q) ℝ)) * P⁻¹ = 1 - m • D⁻¹ := by
    rw [hPinvH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hPinv_sq]
    congr 1
    calc P⁻¹ * D * P⁻¹ = P⁻¹ * (P * P) * P⁻¹ := by rw [hP_sq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPinvP, hPPinv, Matrix.mul_one]
  rw [hsimp] at hconj
  have hsmul : (m⁻¹ • ((1 : Matrix (Fin q) (Fin q) ℝ) - m • D⁻¹)).PosSemidef :=
    hconj.smul (inv_nonneg.mpr hm.le)
  have heq : m⁻¹ • ((1 : Matrix (Fin q) (Fin q) ℝ) - m • D⁻¹) = m⁻¹ • 1 - D⁻¹ := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
  rwa [heq] at hsmul

private theorem posSemidef_sq_upper_bound {q : ℕ} {X : Matrix (Fin q) (Fin q) ℝ} {M : ℝ}
    (hX : X.PosSemidef) (hbound : (M • (1 : Matrix (Fin q) (Fin q) ℝ) - X).PosSemidef) :
    ((M ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) - X * X).PosSemidef := by
  let eig := hX.isHermitian.eigenvalues
  let U : Matrix (Fin q) (Fin q) ℝ := hX.isHermitian.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hspec : X = U * diagonal eig * Uᴴ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hX.isHermitian.spectral_theorem
  have heig_le : ∀ i : Fin q, eig i ≤ M := by
    intro i
    have hdiag_psd : (diagonal (fun j => M - eig j)).PosSemidef := by
      have heq : Uᴴ * (M • (1 : Matrix (Fin q) (Fin q) ℝ) - X) * U =
          diagonal (fun j => M - eig j) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
        conv_lhs => rw [hspec]
        have hmid : Uᴴ * (U * diagonal eig * Uᴴ) * U = diagonal eig := by
          calc Uᴴ * (U * diagonal eig * Uᴴ) * U
              = (Uᴴ * U) * diagonal eig * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = diagonal eig := by rw [hU', Matrix.one_mul, Matrix.mul_one]
        rw [hmid]
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [← heq]
      exact hbound.conjTranspose_mul_mul_same U
    have hi := Matrix.posSemidef_diagonal_iff.mp hdiag_psd i
    linarith
  have hX2 : X * X = U * diagonal (fun i => eig i ^ 2) * Uᴴ := by
    conv_lhs => rw [hspec]
    calc U * diagonal eig * Uᴴ * (U * diagonal eig * Uᴴ)
        = U * (diagonal eig * (Uᴴ * U) * diagonal eig) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal eig * diagonal eig) * Uᴴ := by rw [hU', Matrix.mul_one]
      _ = U * diagonal (fun i => eig i ^ 2) * Uᴴ := by
          congr 2; ext a b; by_cases hab : a = b <;> simp [hab, sq]
  have heq : (M ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) - X * X =
      U * Matrix.diagonal (fun i => M ^ 2 - eig i ^ 2) * Uᴴ := by
    have h2 : (M ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) =
        U * Matrix.diagonal (fun _ => M ^ 2) * Uᴴ := by
      rw [show Matrix.diagonal (fun _ : Fin q => M ^ 2) =
          (M ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    rw [h2, hX2]
    have hdiag : Matrix.diagonal (fun i => M ^ 2 - eig i ^ 2) =
        Matrix.diagonal (fun _ => M ^ 2) - Matrix.diagonal (fun i => eig i ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  have h0 := hX.eigenvalues_nonneg i
  have h1 := heig_le i
  nlinarith

private theorem psd_product_trace_nonneg {k : ℕ} {B H : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosSemidef) (hH : H.PosSemidef) : 0 ≤ (H * B).trace := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same L).trace_nonneg

private theorem weighted_posSemidef_trace {q n : ℕ} (Z : Matrix (Fin q) (Fin n) ℝ)
    (H : Matrix (Fin q) (Fin q) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hH : H.PosSemidef)
    (hδ : (H - δ • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef)
    (hM : (M - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (γ * δ) * frobSq Z ≤ (H * (Z * M * Zᵀ)).trace := by
  have h₁ := psd_product_trace_nonneg (hM.mul_mul_conjTranspose_same Z) hH
  have h₂ := psd_product_trace_nonneg (Matrix.posSemidef_self_mul_conjTranspose Z) hδ
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul] at h₁ h₂
  unfold frobSq
  nlinarith only [h₁, mul_nonneg hγ h₂]

private theorem fast_directional_trace_general {q n : ℕ} (H : Matrix (Fin q) (Fin q) ℝ)
    (S J : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin q) (Fin n) ℝ)
    (hH : Hᵀ = H) :
    ((H * Z * S) * J * Zᵀ + Z * J * (H * Z * S)ᵀ).trace =
      (H * (Z * (S * J + J * Sᵀ) * Zᵀ)).trace := by
  simp only [Matrix.transpose_mul, hH, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  have hcyc : (Z * J * (Sᵀ * (Zᵀ * H))).trace = (H * (Z * J * Sᵀ * Zᵀ)).trace := by
    rw [Matrix.trace_mul_comm H]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.mul_assoc]

private theorem symm_perturbation_posSemidef {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    {c ε : ℝ} (hE : Eᵀ = E) (hε : 0 ≤ ε) (hbound : ∀ i j, |E i j| ≤ ε)
    (hc : (n : ℝ) * ε ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hEij : E j i = E i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hE
    by_cases hij : i = j <;> simp [hij, eq_comm, hEij]
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hquad : -((n : ℝ) * ε * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (E *ᵥ x) := by
      have hterm : ∀ i j : Fin n,
          -(ε * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤ x i * (E i j * x j) := by
        intro i j
        have habs : |x i * (E i j * x j)| ≤ ε * ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          have h1 : |x i * (E i j * x j)| = |E i j| * (|x i| * |x j|) := by
            rw [abs_mul, abs_mul]; ring
          have h2 : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
            have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
            have ha : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
            have hb : |x j| ^ 2 = (x j) ^ 2 := sq_abs _
            nlinarith
          have h3 : |E i j| * (|x i| * |x j|) ≤ ε * (((x i) ^ 2 + (x j) ^ 2) / 2) :=
            mul_le_mul (hbound i j) h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hε
          linarith
        exact neg_le_of_abs_le habs
      have hsum : ∑ i : Fin n, ∑ j : Fin n, -(ε * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, x i * (E i j * x j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      have hRHS : ∑ i : Fin n, ∑ j : Fin n, x i * (E i j * x j) = x ⬝ᵥ (E *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hLHS : ∑ i : Fin n, ∑ j : Fin n, -(ε * ((x i) ^ 2 + (x j) ^ 2) / 2) =
          -((n : ℝ) * ε * (x ⬝ᵥ x)) := by
        have hsplit : ∀ i : Fin n,
            ∑ j : Fin n, -(ε * ((x i) ^ 2 + (x j) ^ 2) / 2) =
              -(ε / 2) * ((n : ℝ) * (x i) ^ 2 + ∑ j : Fin n, (x j) ^ 2) := by
          intro i
          have hstep : ∑ j : Fin n, -(ε * ((x i) ^ 2 + (x j) ^ 2) / 2) =
              ∑ j : Fin n, (-(ε / 2) * (x i) ^ 2 + -(ε / 2) * (x j) ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
        simp_rw [hsplit]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdot : ∑ i : Fin n, (x i) ^ 2 = x ⬝ᵥ x := by
          simp only [dotProduct, sq]
        rw [hdot]
        ring
      linarith
    have hdot_nn : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    nlinarith

private theorem frob_trace_cauchy {q n : ℕ} {α : ℝ} (hα : 0 < α)
    (U V : Matrix (Fin q) (Fin n) ℝ) :
    2 * |(U * Vᵀ).trace| ≤ α * frobSq U + α⁻¹ * frobSq V := by
  have hplus : 0 ≤ frobSq (α • U + V) := frobSq_nonneg _
  have hminus : 0 ≤ frobSq (α • U - V) := frobSq_nonneg _
  have hUV : (V * Uᵀ).trace = (U * Vᵀ).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hp_exp : frobSq (α • U + V) =
      α ^ 2 * frobSq U + 2 * α * (U * Vᵀ).trace + frobSq V := by
    unfold frobSq
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hUV]
    ring
  have hm_exp : frobSq (α • U - V) =
      α ^ 2 * frobSq U - 2 * α * (U * Vᵀ).trace + frobSq V := by
    unfold frobSq
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hUV]
    ring
  rw [hp_exp] at hplus
  rw [hm_exp] at hminus
  have h1 : α * (α * frobSq U + α⁻¹ * frobSq V - 2 * (U * Vᵀ).trace) ≥ 0 := by
    have : α * (α * frobSq U + α⁻¹ * frobSq V - 2 * (U * Vᵀ).trace) =
        α ^ 2 * frobSq U - 2 * α * (U * Vᵀ).trace + frobSq V := by
      field_simp [hα.ne']; ring
    linarith
  have h2 : α * (α * frobSq U + α⁻¹ * frobSq V + 2 * (U * Vᵀ).trace) ≥ 0 := by
    have : α * (α * frobSq U + α⁻¹ * frobSq V + 2 * (U * Vᵀ).trace) =
        α ^ 2 * frobSq U + 2 * α * (U * Vᵀ).trace + frobSq V := by
      field_simp [hα.ne']; ring
    linarith
  have h1' : 0 ≤ α * frobSq U + α⁻¹ * frobSq V - 2 * (U * Vᵀ).trace :=
    nonneg_of_mul_nonneg_right h1 hα
  have h2' : 0 ≤ α * frobSq U + α⁻¹ * frobSq V + 2 * (U * Vᵀ).trace :=
    nonneg_of_mul_nonneg_right h2 hα
  rcases abs_cases (U * Vᵀ).trace with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

private theorem entry_mul_deriv_within {l m n : ℕ} {s : Set ℝ} {t : ℝ}
    {X : ℝ → Matrix (Fin l) (Fin m) ℝ} {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {X' : Matrix (Fin l) (Fin m) ℝ} {Y' : Matrix (Fin m) (Fin n) ℝ}
    (hx : ∀ i j, HasDerivWithinAt (fun u => X u i j) (X' i j) s t)
    (hy : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t)
    (i : Fin l) (j : Fin n) :
    HasDerivWithinAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun z _ => (hx i z).mul (hy z j)

private theorem entry_mul_deriv_at {l m n : ℕ} {t : ℝ}
    {X : ℝ → Matrix (Fin l) (Fin m) ℝ} {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {X' : Matrix (Fin l) (Fin m) ℝ} {Y' : Matrix (Fin m) (Fin n) ℝ}
    (hx : ∀ i j, HasDerivAt (fun u => X u i j) (X' i j) t)
    (hy : ∀ i j, HasDerivAt (fun u => Y u i j) (Y' i j) t)
    (i : Fin l) (j : Fin n) :
    HasDerivAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun z _ => (hx i z).mul (hy z j)

private theorem constant_projector_anticommutator_posSemidef {n : ℕ} {τ ℓ κ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2) (hℓ : 0 < ℓ) (hκ : 1 / 2 ≤ κ)
    {A Proj : Matrix (Fin n) (Fin n) ℝ} (hA_low : (A - ℓ • 1).PosSemidef)
    (hProj_sym : Projᵀ = Proj) (hProj_idem : Proj * Proj = Proj) (hProj_comm : A * Proj = Proj * A) :
    let S_star : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • A - τ⁻¹ • (A * Proj)
    let J : Matrix (Fin n) (Fin n) ℝ := (1 - Proj) - κ • Proj
    let c₂ : ℝ := ℓ * min 2 ((2 * τ)⁻¹ - 1)
    (S_star * J + J * S_star - (2 * c₂) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  intro S_star J c₂
  let Pp : Matrix (Fin n) (Fin n) ℝ := 1 - Proj
  let Pm : Matrix (Fin n) (Fin n) ℝ := Proj
  have hPp_sym : Ppᵀ = Pp := by simp [Pp, hProj_sym]
  have hPm_sym : Pmᵀ = Pm := hProj_sym
  have hPp_idem : Pp * Pp = Pp := by
    simp [Pp, Matrix.sub_mul, Matrix.mul_sub, hProj_idem]
  have hPm_idem : Pm * Pm = Pm := hProj_idem
  have hPp_Pm : Pp * Pm = 0 := by simp [Pp, Pm, Matrix.sub_mul, hProj_idem]
  have hPm_Pp : Pm * Pp = 0 := by simp [Pp, Pm, Matrix.mul_sub, hProj_idem]
  have hPp_comm : A * Pp = Pp * A := by
    simp [Pp, Matrix.mul_sub, Matrix.sub_mul, hProj_comm]
  have hS_form : S_star = (2 : ℝ) • (A * Pp) - (τ⁻¹ - 2) • (A * Pm) := by
    simp only [S_star, Pp, Pm, Matrix.mul_sub, Matrix.mul_one]
    ext i j; simp; ring
  have hJ_form : J = Pp - κ • Pm := rfl
  have hSJ : S_star * J = (2 : ℝ) • (A * Pp) + (κ * (τ⁻¹ - 2)) • (A * Pm) := by
    rw [hS_form, hJ_form]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      hPp_idem, hPm_idem, hPp_Pm, hPm_Pp, Matrix.mul_zero, smul_zero, sub_zero, zero_sub,
      smul_neg, sub_neg_eq_add, smul_smul]
  have hJS : J * S_star = (2 : ℝ) • (A * Pp) + (κ * (τ⁻¹ - 2)) • (A * Pm) := by
    rw [hS_form, hJ_form]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    have h1 : Pp * (A * Pp) = A * Pp := by
      rw [← Matrix.mul_assoc, ← hPp_comm, Matrix.mul_assoc, hPp_idem]
    have h2 : Pp * (A * Pm) = 0 := by
      rw [← Matrix.mul_assoc, ← hPp_comm, Matrix.mul_assoc, hPp_Pm, Matrix.mul_zero]
    have h3 : Pm * (A * Pp) = 0 := by
      rw [← Matrix.mul_assoc, ← hProj_comm, Matrix.mul_assoc, hPm_Pp, Matrix.mul_zero]
    have h4 : Pm * (A * Pm) = A * Pm := by
      rw [← Matrix.mul_assoc, ← hProj_comm, Matrix.mul_assoc, hPm_idem]
    rw [h1, h2, h3, h4]
    simp only [smul_zero, sub_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_smul]
    rw [mul_comm (τ⁻¹ - 2) κ]
  have hAPp_low : (A * Pp - ℓ • Pp).PosSemidef := by
    have heq : A * Pp - ℓ • Pp = Ppᴴ * (A - ℓ • 1) * Pp := by
      calc A * Pp - ℓ • Pp
          = A * (Pp * Pp) - ℓ • (Pp * Pp) := by rw [hPp_idem]
        _ = Pp * A * Pp - Pp * (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pp := by
            rw [← Matrix.mul_assoc, hPp_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Pp * (A - ℓ • 1) * Pp := by
            rw [Matrix.mul_sub Pp A (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ)),
              Matrix.sub_mul (Pp * A) (Pp * (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ))) Pp]
        _ = Ppᴴ * (A - ℓ • 1) * Pp := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPp_sym]
    rw [heq]
    exact hA_low.conjTranspose_mul_mul_same Pp
  have hAPm_low : (A * Pm - ℓ • Pm).PosSemidef := by
    have heq : A * Pm - ℓ • Pm = Pmᴴ * (A - ℓ • 1) * Pm := by
      calc A * Pm - ℓ • Pm
          = A * (Pm * Pm) - ℓ • (Pm * Pm) := by rw [hPm_idem]
        _ = Pm * A * Pm - Pm * (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pm := by
            rw [← Matrix.mul_assoc, hProj_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Pm * (A - ℓ • 1) * Pm := by
            rw [Matrix.mul_sub Pm A (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ)),
              Matrix.sub_mul (Pm * A) (Pm * (ℓ • (1 : Matrix (Fin n) (Fin n) ℝ))) Pm]
        _ = Pmᴴ * (A - ℓ • 1) * Pm := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPm_sym]
    rw [heq]
    exact hA_low.conjTranspose_mul_mul_same Pm
  have hPp_psd : Pp.PosSemidef := by
    have heq : Pp = Ppᴴ * Pp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPp_sym, hPp_idem]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self Pp
  have hPm_psd : Pm.PosSemidef := by
    have heq : Pm = Pmᴴ * Pm := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPm_sym, hPm_idem]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self Pm
  have hinv_gt : 0 < τ⁻¹ - 2 := by
    have h2 : 2 < τ⁻¹ := by
      rw [← mul_lt_mul_iff_right₀ hτ, mul_inv_cancel₀ hτ.ne']
      linarith
    linarith
  have hcoeff1 : 0 ≤ 4 * ℓ - 2 * c₂ := by
    have hmin : min 2 ((2 * τ)⁻¹ - 1) ≤ 2 := min_le_left _ _
    dsimp only [c₂]
    nlinarith
  have hcoeff2 : 0 ≤ 2 * κ * (τ⁻¹ - 2) := by positivity
  have hcoeff3 : 0 ≤ 2 * κ * (τ⁻¹ - 2) * ℓ - 2 * c₂ := by
    have hmin : min 2 ((2 * τ)⁻¹ - 1) ≤ (2 * τ)⁻¹ - 1 := min_le_right _ _
    have heq_tau : 2 * ((2 * τ)⁻¹ - 1) = τ⁻¹ - 2 := by
      have hτne : τ ≠ 0 := hτ.ne'
      field_simp [hτne]
    have hκ_mul : τ⁻¹ - 2 ≤ 2 * κ * (τ⁻¹ - 2) := by nlinarith
    dsimp only [c₂]
    nlinarith
  have hdecomp : S_star * J + J * S_star - (2 * c₂) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (4 : ℝ) • (A * Pp - ℓ • Pp) + (4 * ℓ - 2 * c₂) • Pp +
      ((2 * κ * (τ⁻¹ - 2)) • (A * Pm - ℓ • Pm) + (2 * κ * (τ⁻¹ - 2) * ℓ - 2 * c₂) • Pm) := by
    rw [hSJ, hJS]
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  rw [hdecomp]
  exact ((hAPp_low.smul (by positivity)).add (hPp_psd.smul hcoeff1)).add
    ((hAPm_low.smul hcoeff2).add (hPm_psd.smul hcoeff3))

/-- MAIN THEOREM 2 (Section 5 of `HebbianCollapseGeneralK.md`):
Exact constant-projector signed-energy superexponential decay for `Y(t)` under the Loewner
operator-norm decay bound `D(t) ⪯ C_D e^{-2t} I_q`. -/
theorem constant_projector_superexp_decay {q n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A Proj : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hProj_sym : Projᵀ = Proj) (hProj_idem : Proj * Proj = Proj) (hProj_comm : A * Proj = Proj * A)
    {T₀ C_D C_R M_Y : ℝ} (hC_D : 0 < C_D) (hC_R : 0 ≤ C_R)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ}
    {Y : ℝ → Matrix (Fin q) (Fin n) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₀, (D t).PosDef)
    (hD_le : ∀ t ≥ T₀, ((C_D * Real.exp (-2 * t)) • (1 : Matrix (Fin q) (Fin q) ℝ) - D t).PosSemidef)
    (hY_deriv : ∀ t ≥ T₀, ∀ i j,
      HasDerivWithinAt (fun u => Y u i j) (((D t)⁻¹ * Y t * L t + R t) i j) (Ici T₀) t)
    (hR_bound : ∀ t ≥ T₀, frobSq (R t) ≤ C_R ^ 2 * frobSq (Y t))
    (hY_bound : ∀ t ≥ T₀, frobSq (Y t) ≤ M_Y)
    (hL_lim : Tendsto L atTop (𝓝 ((2 : ℝ) • A - τ⁻¹ • (A * Proj)))) :
    ∃ T₁ ≥ T₀, ∃ C > 0, ∃ c > 0, ∀ t ≥ T₁,
      frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t)) := by
  obtain ⟨ℓ, h, hℓ_pos, hh_pos, hA_low, hA_high⟩ := posDef_exists_spectral_bounds hA
  -- Step 1: Symmetric positive definite square root A_sqrt = CFC.sqrt A
  let A_sqrt : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hAs_pos : A_sqrt.PosDef := cfc_sqrt_posDef hA
  have hAs_sq : A_sqrt * A_sqrt = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hAs_sym : A_sqrtᵀ = A_sqrt := (Matrix.isHermitian_iff_isSymm.mp hAs_pos.isHermitian).eq
  have hAs_det : IsUnit A_sqrt.det := (Matrix.isUnit_iff_isUnit_det A_sqrt).mp hAs_pos.isUnit
  have hAs_inv_mul : A_sqrt⁻¹ * A_sqrt = 1 := Matrix.nonsing_inv_mul A_sqrt hAs_det
  have hAs_mul_inv : A_sqrt * A_sqrt⁻¹ = 1 := Matrix.mul_nonsing_inv A_sqrt hAs_det
  have hAs_comm_Proj : A_sqrt * Proj = Proj * A_sqrt := by
    have hcomm : Commute A Proj := hProj_comm
    have hcfc : Commute (cfc NNReal.sqrt A) Proj := hcomm.cfc_nnreal NNReal.sqrt
    simpa [A_sqrt, CFC.sqrt_eq_cfc] using hcfc.eq
  -- Step 2: Transformed variables Z = Y * A^{1/2}, S = A^{-1/2} * L * A^{1/2}, R1 = R * A^{1/2}
  let Z (t : ℝ) : Matrix (Fin q) (Fin n) ℝ := Y t * A_sqrt
  let S (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := A_sqrt⁻¹ * L t * A_sqrt
  let R1 (t : ℝ) : Matrix (Fin q) (Fin n) ℝ := R t * A_sqrt
  let L_star : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • A - τ⁻¹ • (A * Proj)
  have hS_star : A_sqrt⁻¹ * L_star * A_sqrt = L_star := by
    have h1 : A_sqrt⁻¹ * A * A_sqrt = A := by
      calc A_sqrt⁻¹ * A * A_sqrt = A_sqrt⁻¹ * (A_sqrt * A_sqrt) * A_sqrt := by rw [hAs_sq]
        _ = (A_sqrt⁻¹ * A_sqrt) * (A_sqrt * A_sqrt) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hAs_inv_mul, Matrix.one_mul, hAs_sq]
    have h2 : A_sqrt⁻¹ * (A * Proj) * A_sqrt = A * Proj := by
      calc A_sqrt⁻¹ * (A * Proj) * A_sqrt
          = A_sqrt⁻¹ * A * (Proj * A_sqrt) := by simp only [Matrix.mul_assoc]
        _ = A_sqrt⁻¹ * A * (A_sqrt * Proj) := by rw [hAs_comm_Proj]
        _ = (A_sqrt⁻¹ * A * A_sqrt) * Proj := by simp only [Matrix.mul_assoc]
        _ = A * Proj := by rw [h1]
    simp only [L_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  have hS_lim : Tendsto S atTop (𝓝 L_star) := by
    rw [← hS_star]
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => A_sqrt⁻¹ * X * A_sqrt) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (hcont.tendsto L_star).comp hL_lim
  -- Frobenius norm equivalence for Z = Y * A^{1/2} and R1 = R * A^{1/2}
  have hfrob_Z : ∀ t, frobSq (Z t) = (Y t * A * (Y t)ᵀ).trace := by
    intro t
    unfold frobSq
    simp only [Z, Matrix.transpose_mul, hAs_sym]
    calc (Y t * A_sqrt * (A_sqrt * (Y t)ᵀ)).trace
        = (Y t * (A_sqrt * A_sqrt) * (Y t)ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Y t * A * (Y t)ᵀ).trace := by rw [hAs_sq]
  have hZ_lower : ∀ t, ℓ * frobSq (Y t) ≤ frobSq (Z t) := by
    intro t
    have hnn : 0 ≤ (Y t * (A - ℓ • 1) * (Y t)ᵀ).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA_low.mul_mul_conjTranspose_same (Y t)).trace_nonneg
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
    rw [hfrob_Z t]
    unfold frobSq
    linarith
  have hZ_upper : ∀ t, frobSq (Z t) ≤ h * frobSq (Y t) := by
    intro t
    have hnn : 0 ≤ (Y t * (h • 1 - A) * (Y t)ᵀ).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA_high.mul_mul_conjTranspose_same (Y t)).trace_nonneg
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
    rw [hfrob_Z t]
    unfold frobSq
    linarith
  let C_R1 : ℝ := Real.sqrt (h / ℓ) * C_R
  have hC_R1_nn : 0 ≤ C_R1 := mul_nonneg (Real.sqrt_nonneg _) hC_R
  have hR1_bound : ∀ t ≥ T₀, frobSq (R1 t) ≤ C_R1 ^ 2 * frobSq (Z t) := by
    intro t ht
    have h1 : frobSq (R1 t) = (R t * A * (R t)ᵀ).trace := by
      unfold frobSq
      simp only [R1, Matrix.transpose_mul, hAs_sym]
      calc (R t * A_sqrt * (A_sqrt * (R t)ᵀ)).trace
          = (R t * (A_sqrt * A_sqrt) * (R t)ᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (R t * A * (R t)ᵀ).trace := by rw [hAs_sq]
    have h2 : frobSq (R1 t) ≤ h * frobSq (R t) := by
      have hnn : 0 ≤ (R t * (h • 1 - A) * (R t)ᵀ).trace := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hA_high.mul_mul_conjTranspose_same (R t)).trace_nonneg
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
      rw [h1]
      unfold frobSq
      linarith
    have h3 : C_R1 ^ 2 = (h / ℓ) * C_R ^ 2 := by
      dsimp only [C_R1]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hh_pos.le hℓ_pos.le)]
    have h4 : h * frobSq (R t) ≤ h * (C_R ^ 2 * frobSq (Y t)) :=
      mul_le_mul_of_nonneg_left (hR_bound t ht) hh_pos.le
    have h5 : frobSq (Y t) ≤ ℓ⁻¹ * frobSq (Z t) := by
      rw [← mul_le_mul_iff_right₀ hℓ_pos, ← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul]
      exact hZ_lower t
    have h6 : h * (C_R ^ 2 * frobSq (Y t)) ≤ (h / ℓ) * C_R ^ 2 * frobSq (Z t) := by
      have hmul : C_R ^ 2 * frobSq (Y t) ≤ C_R ^ 2 * (ℓ⁻¹ * frobSq (Z t)) :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_left hmul hh_pos.le
      calc h * (C_R ^ 2 * frobSq (Y t)) ≤ h * (C_R ^ 2 * (ℓ⁻¹ * frobSq (Z t))) := hmul2
        _ = (h / ℓ) * C_R ^ 2 * frobSq (Z t) := by ring
    rw [h3]
    linarith
  -- Step 3: Constant projectors P_+, P_-, J_half, J_one and anticommutator positivity
  let Pp : Matrix (Fin n) (Fin n) ℝ := 1 - Proj
  let Pm : Matrix (Fin n) (Fin n) ℝ := Proj
  let J (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ := Pp - κ • Pm
  have hPp_sym : Ppᵀ = Pp := by simp [Pp, hProj_sym]
  have hPm_sym : Pmᵀ = Pm := hProj_sym
  have hPp_idem : Pp * Pp = Pp := by simp [Pp, Matrix.sub_mul, Matrix.mul_sub, hProj_idem]
  have hPm_idem : Pm * Pm = Pm := hProj_idem
  have hJ_sym : ∀ κ, (J κ)ᵀ = J κ := fun κ => by
    simp [J, Pp, Pm, hProj_sym]
  let c₂ : ℝ := ℓ * min 2 ((2 * τ)⁻¹ - 1)
  have hc₂_pos : 0 < c₂ := by
    have htau_inv : 0 < (2 * τ)⁻¹ - 1 := by
      have h1 : 2 * τ < 1 := by linarith
      have h2 : 1 < (2 * τ)⁻¹ := (one_lt_inv₀ (by linarith)).mpr h1
      linarith
    exact mul_pos hℓ_pos (lt_min (by norm_num) htau_inv)
  have hL_star_sym : L_starᵀ = L_star := by
    have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
    simp only [L_star, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      hAT, hProj_sym, hProj_comm]
  have hanti_lim : ∀ κ : ℝ,
      Tendsto (fun t => S t * J κ + J κ * (S t)ᵀ) atTop (𝓝 (L_star * J κ + J κ * L_star)) := by
    intro κ
    have hST : Tendsto (fun t => (S t)ᵀ) atTop (𝓝 L_star) := by
      rw [← hL_star_sym]
      exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS_lim j) i
    have h1 : Tendsto (fun t => S t * J κ) atTop (𝓝 (L_star * J κ)) :=
      ((continuous_id.matrix_mul continuous_const).tendsto L_star).comp hS_lim
    have h2 : Tendsto (fun t => J κ * (S t)ᵀ) atTop (𝓝 (J κ * L_star)) :=
      ((continuous_const.matrix_mul continuous_id).tendsto L_star).comp hST
    exact h1.add h2
  -- Find T_half and T_one such that S(t) J_κ + J_κ S(t)ᵀ ≥ c₂ • 1 for t ≥ max T_half T_one
  have hev_anti : ∀ κ : ℝ, 1 / 2 ≤ κ →
      ∀ᶠ t in atTop, (S t * J κ + J κ * (S t)ᵀ - c₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    intro κ hκ
    have hlim_psd := constant_projector_anticommutator_posSemidef hτ hτ_lt hℓ_pos hκ hA_low
      hProj_sym hProj_idem hProj_comm
    let ε : ℝ := c₂ / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hc₂_pos (by positivity)
    have hnε : (n : ℝ) * ε ≤ c₂ := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      nlinarith
    have hE_lim : Tendsto (fun t => (S t * J κ + J κ * (S t)ᵀ) - (L_star * J κ + J κ * L_star))
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (hanti_lim κ).sub (tendsto_const_nhds (x := L_star * J κ + J κ * L_star))
    have hcoord : ∀ p : Fin n × Fin n,
        ∀ᶠ t in atTop, |((S t * J κ + J κ * (S t)ᵀ) - (L_star * J κ + J κ * L_star)) p.1 p.2| ≤ ε := by
      intro p
      have hp : Tendsto (fun t => ((S t * J κ + J κ * (S t)ᵀ) - (L_star * J κ + J κ * L_star)) p.1 p.2)
          atTop (𝓝 0) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hE_lim p.1) p.2
      have hball : Metric.closedBall (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hε_pos
      filter_upwards [hp.eventually hball] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
    let E := (S t * J κ + J κ * (S t)ᵀ) - (L_star * J κ + J κ * L_star)
    have hEsym : Eᵀ = E := by
      simp only [E, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hJ_sym κ, hL_star_sym]
      ext i j; simp; ring
    have hpert : (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) + E).PosSemidef :=
      symm_perturbation_posSemidef hEsym hε_pos.le (fun i j => ht (i, j)) hnε
    have hsum : S t * J κ + J κ * (S t)ᵀ - c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (L_star * J κ + J κ * L_star - (2 * c₂) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) + E) := by
      ext i j; simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsum]
    exact hlim_psd.add hpert
  obtain ⟨T_half, hT_half⟩ := Filter.eventually_atTop.mp (hev_anti (1 / 2) (le_refl _))
  obtain ⟨T_one, hT_one⟩ := Filter.eventually_atTop.mp (hev_anti 1 (by norm_num))
  -- Step 4: Choose T₁ > T₀ large enough for fast term to dominate 2 * C_R1
  let c₃ : ℝ := c₂ / (2 * C_D)
  have hc₃_pos : 0 < c₃ := div_pos hc₂_pos (by positivity)
  let T_dom : ℝ := (1 / 2 : ℝ) * Real.log (max 1 (4 * C_R1 * C_D / c₂))
  let T₁ : ℝ := max (T₀ + 1) (max (max T_half T_one) T_dom)
  have hT₁_ge_T₀ : T₀ ≤ T₁ := by
    have : T₀ + 1 ≤ T₁ := le_max_left _ _
    linarith
  have hT₁_gt_T₀ : T₀ < T₁ := by
    have : T₀ + 1 ≤ T₁ := le_max_left _ _
    linarith
  -- Step 5: Set a(t) = frobSq (Z t * P_+), b(t) = frobSq (Z t * P_-) and apply signed_energy_capture
  let a (t : ℝ) : ℝ := frobSq (Z t * Pp)
  let b (t : ℝ) : ℝ := frobSq (Z t * Pm)
  have hab_sum : ∀ t, a t + b t = frobSq (Z t) := by
    intro t
    dsimp only [a, b]
    unfold frobSq
    simp only [Matrix.transpose_mul, hPp_sym, hPm_sym]
    have h1 : (Z t * Pp * (Pp * (Z t)ᵀ)).trace = (Z t * Pp * (Z t)ᵀ).trace := by
      have : Z t * Pp * (Pp * (Z t)ᵀ) = Z t * (Pp * Pp) * (Z t)ᵀ := by simp only [Matrix.mul_assoc]
      rw [this, hPp_idem]
    have h2 : (Z t * Pm * (Pm * (Z t)ᵀ)).trace = (Z t * Pm * (Z t)ᵀ).trace := by
      have : Z t * Pm * (Pm * (Z t)ᵀ) = Z t * (Pm * Pm) * (Z t)ᵀ := by simp only [Matrix.mul_assoc]
      rw [this, hPm_idem]
    rw [h1, h2, ← Matrix.trace_add]
    have hadd : Z t * Pp * (Z t)ᵀ + Z t * Pm * (Z t)ᵀ = Z t * (Pp + Pm) * (Z t)ᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    have hPsum : Pp + Pm = 1 := sub_add_cancel 1 Proj
    rw [hadd, hPsum, Matrix.mul_one]
  have hab_J : ∀ κ t, a t - κ * b t = (Z t * J κ * (Z t)ᵀ).trace := by
    intro κ t
    dsimp only [a, b, J]
    unfold frobSq
    simp only [Matrix.transpose_mul, hPp_sym, hPm_sym, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h1 : (Z t * Pp * (Pp * (Z t)ᵀ)).trace = (Z t * Pp * (Z t)ᵀ).trace := by
      have : Z t * Pp * (Pp * (Z t)ᵀ) = Z t * (Pp * Pp) * (Z t)ᵀ := by simp only [Matrix.mul_assoc]
      rw [this, hPp_idem]
    have h2 : (Z t * Pm * (Pm * (Z t)ᵀ)).trace = (Z t * Pm * (Z t)ᵀ).trace := by
      have : Z t * Pm * (Pm * (Z t)ᵀ) = Z t * (Pm * Pm) * (Z t)ᵀ := by simp only [Matrix.mul_assoc]
      rw [this, hPm_idem]
    rw [h1, h2]
  -- Derivative of Z on [T₁, ∞)
  have hZ_deriv : ∀ t ≥ T₁, ∀ i j,
      HasDerivAt (fun u => Z u i j) (((D t)⁻¹ * Z t * S t + R1 t) i j) t := by
    intro t ht i j
    have ht₀ : T₀ ≤ t := le_trans hT₁_ge_T₀ ht
    have hY_at : ∀ a' b', HasDerivAt (fun u => Y u a' b') (((D t)⁻¹ * Y t * L t + R t) a' b') t :=
      fun a' b' => (hY_deriv t ht₀ a' b').hasDerivAt (Ici_mem_nhds (lt_of_lt_of_le hT₁_gt_T₀ ht))
    have hraw := entry_mul_deriv_at (X := Y) (Y := fun _ => A_sqrt)
      (X' := (D t)⁻¹ * Y t * L t + R t) (Y' := 0)
      hY_at (fun a' b' => hasDerivAt_const t (A_sqrt a' b')) i j
    apply hraw.congr_deriv
    have hmat : ((D t)⁻¹ * Y t * L t + R t) * A_sqrt +
        Y t * (0 : Matrix (Fin n) (Fin n) ℝ) = (D t)⁻¹ * Z t * S t + R1 t := by
      simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Z, S, R1]
      congr 1
      calc (D t)⁻¹ * Y t * L t * A_sqrt
          = (D t)⁻¹ * Y t * (1 : Matrix (Fin n) (Fin n) ℝ) * L t * A_sqrt := by
              simp only [Matrix.mul_one]
        _ = (D t)⁻¹ * Y t * (A_sqrt * A_sqrt⁻¹) * L t * A_sqrt := by rw [hAs_mul_inv]
        _ = (D t)⁻¹ * (Y t * A_sqrt) * (A_sqrt⁻¹ * L t * A_sqrt) := by simp only [Matrix.mul_assoc]
    exact congrArg (fun M : Matrix (Fin q) (Fin n) ℝ => M i j) hmat
  -- Derivative and lower bound for V_κ(t) = (Z t * J κ * (Z t)ᵀ).trace
  let vderiv (κ : ℝ) (t : ℝ) : ℝ :=
    ((D t)⁻¹ * (Z t * (S t * J κ + J κ * (S t)ᵀ) * (Z t)ᵀ)).trace +
    (R1 t * J κ * (Z t)ᵀ + Z t * J κ * (R1 t)ᵀ).trace
  have hV_deriv : ∀ κ, ∀ t ≥ T₁,
      HasDerivAt (fun u => (Z u * J κ * (Z u)ᵀ).trace) (vderiv κ t) t := by
    intro κ t ht
    have ht₀ : T₀ ≤ t := le_trans hT₁_ge_T₀ ht
    have hZ_d := hZ_deriv t ht
    have hZJ : ∀ i j, HasDerivAt (fun u => (Z u * J κ) i j)
        ((((D t)⁻¹ * Z t * S t + R1 t) * J κ) i j) t := fun i j => by
      simpa [Matrix.mul_zero, add_zero] using
        entry_mul_deriv_at (X := Z) (Y := fun _ => J κ)
          (X' := (D t)⁻¹ * Z t * S t + R1 t) (Y' := 0)
          hZ_d (fun a' b' => hasDerivAt_const t (J κ a' b')) i j
    have hZT : ∀ i j, HasDerivAt (fun u => (Z u)ᵀ i j)
        (((D t)⁻¹ * Z t * S t + R1 t)ᵀ i j) t := fun i j => hZ_d j i
    have hprod := entry_mul_deriv_at (X := fun u => Z u * J κ) (Y := fun u => (Z u)ᵀ) hZJ hZT
    have htr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hprod i i)
    apply htr.congr_deriv
    change (((D t)⁻¹ * Z t * S t + R1 t) * J κ * (Z t)ᵀ +
      Z t * J κ * ((D t)⁻¹ * Z t * S t + R1 t)ᵀ).trace = vderiv κ t
    have hDinv_sym : ((D t)⁻¹)ᵀ = (D t)⁻¹ :=
      (Matrix.isHermitian_iff_isSymm.mp (hD_pos t ht₀).inv.isHermitian).eq
    dsimp only [vderiv]
    rw [← fast_directional_trace_general (D t)⁻¹ (S t) (J κ) (Z t) hDinv_sym]
    simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
    ring
  have hV_lower : ∀ κ, 0 ≤ κ → κ ≤ 1 →
      ∀ t ≥ T₁, (S t * J κ + J κ * (S t)ᵀ - c₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      c₃ * Real.exp (2 * t) * (a t + b t) ≤ vderiv κ t := by
    intro κ hκ0 hκ1 t ht hanti
    have ht₀ : T₀ ≤ t := le_trans hT₁_ge_T₀ ht
    -- Fast term lower bound
    have hM_pos : 0 < C_D * Real.exp (-2 * t) := mul_pos hC_D (Real.exp_pos _)
    have hDinv_lb : ((D t)⁻¹ - (C_D * Real.exp (-2 * t))⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef :=
      posDef_inv_lower_bound (hD_pos t ht₀) hM_pos (hD_le t ht₀)
    have hfast := weighted_posSemidef_trace (Z t) (D t)⁻¹ (S t * J κ + J κ * (S t)ᵀ)
      hc₂_pos.le (hD_pos t ht₀).inv.posSemidef hDinv_lb hanti
    have hinv_exp : (C_D * Real.exp (-2 * t))⁻¹ = C_D⁻¹ * Real.exp (2 * t) := by
      rw [mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [hinv_exp] at hfast
    -- Remainder upper bound: |(R1 J Zᵀ + Z J R1ᵀ).trace| ≤ 2 * C_R1 * frobSq (Z t)
    have hrem : |((R1 t * J κ * (Z t)ᵀ + Z t * J κ * (R1 t)ᵀ).trace)| ≤ 2 * C_R1 * frobSq (Z t) := by
      have hsym_tr : (Z t * J κ * (R1 t)ᵀ).trace = (R1 t * J κ * (Z t)ᵀ).trace := by
        rw [← Matrix.trace_transpose]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ_sym κ, Matrix.mul_assoc]
      rw [Matrix.trace_add, hsym_tr, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hR1J : frobSq (R1 t * J κ) ≤ frobSq (R1 t) := by
        have hJ2 : (1 : Matrix (Fin n) (Fin n) ℝ) - J κ * J κ = (1 - κ ^ 2) • Pm := by
          have hPp_Pm : Pp * Pm = 0 := by simp [Pp, Pm, Matrix.sub_mul, hProj_idem]
          have hPm_Pp : Pm * Pp = 0 := by simp [Pp, Pm, Matrix.mul_sub, hProj_idem]
          have hJJ : J κ * J κ = Pp + (κ ^ 2) • Pm := by
            simp only [J, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              hPp_idem, hPm_idem, hPp_Pm, hPm_Pp, smul_zero, sub_zero, zero_sub, smul_neg,
              sub_neg_eq_add, smul_smul, sq]
          rw [hJJ]
          ext i j; simp only [Pp, Pm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]; ring
        have hPm_psd : Pm.PosSemidef := by
          have : Pm = Pmᴴ * Pm := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, hProj_sym, hProj_idem]
          rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Pm
        have h1mJ2 : ((1 : Matrix (Fin n) (Fin n) ℝ) - J κ * J κ).PosSemidef := by
          rw [hJ2]
          exact hPm_psd.smul (by nlinarith)
        have hnn : 0 ≤ (R1 t * ((1 : Matrix (Fin n) (Fin n) ℝ) - J κ * J κ) * (R1 t)ᵀ).trace := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (h1mJ2.mul_mul_conjTranspose_same (R1 t)).trace_nonneg
        have hfJ : frobSq (R1 t * J κ) = (R1 t * (J κ * J κ) * (R1 t)ᵀ).trace := by
          unfold frobSq
          simp only [Matrix.transpose_mul, hJ_sym κ, Matrix.mul_assoc]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub] at hnn
        rw [hfJ]
        unfold frobSq
        linarith
      by_cases hCR1 : C_R1 = 0
      · have hR1_zero : R1 t = 0 := by
          have hle : frobSq (R1 t) ≤ 0 := by simpa [hCR1] using hR1_bound t ht₀
          exact (frobSq_eq_zero_iff _).mp (le_antisymm hle (frobSq_nonneg _))
        simp [hCR1, hR1_zero]
      · have hCR1_pos : 0 < C_R1 := lt_of_le_of_ne hC_R1_nn (Ne.symm hCR1)
        have hcs := frob_trace_cauchy (inv_pos.mpr hCR1_pos) (R1 t * J κ) (Z t)
        rw [inv_inv] at hcs
        have hle1 : C_R1⁻¹ * frobSq (R1 t * J κ) ≤ C_R1⁻¹ * (C_R1 ^ 2 * frobSq (Z t)) :=
          mul_le_mul_of_nonneg_left (le_trans hR1J (hR1_bound t ht₀)) (inv_nonneg.mpr hCR1_pos.le)
        have hsimpl : C_R1⁻¹ * (C_R1 ^ 2 * frobSq (Z t)) + C_R1 * frobSq (Z t) =
            2 * C_R1 * frobSq (Z t) := by
          field_simp [hCR1_pos.ne']; ring
        linarith
    -- Dominance: (c₂ / (2 * C_D)) * exp (2 * t) ≥ 2 * C_R1
    have hdom : 2 * C_R1 ≤ c₃ * Real.exp (2 * t) := by
      have ht_dom : T_dom ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have h2t : Real.log (max 1 (4 * C_R1 * C_D / c₂)) ≤ 2 * t := by
        dsimp only [T_dom] at ht_dom; linarith
      have hexp_ge : max 1 (4 * C_R1 * C_D / c₂) ≤ Real.exp (2 * t) := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        exact Real.exp_le_exp.mpr h2t
      have hge2 : 4 * C_R1 * C_D / c₂ ≤ Real.exp (2 * t) :=
        le_trans (le_max_right _ _) hexp_ge
      have hmul := mul_le_mul_of_nonneg_left hge2 hc₃_pos.le
      have heq_rhs : c₃ * (4 * C_R1 * C_D / c₂) = 2 * C_R1 := by
        dsimp only [c₃]
        field_simp [hc₂_pos.ne', hC_D.ne']
        ring
      linarith
    have hab_eq : a t + b t = frobSq (Z t) := hab_sum t
    have hfast_eq : c₂ * (C_D⁻¹ * Real.exp (2 * t)) = 2 * c₃ * Real.exp (2 * t) := by
      dsimp only [c₃]
      field_simp [hC_D.ne']
    have hrem_lb : -(2 * C_R1 * frobSq (Z t)) ≤ (R1 t * J κ * (Z t)ᵀ + Z t * J κ * (R1 t)ᵀ).trace :=
      neg_le_of_abs_le hrem
    have hZ_nn : 0 ≤ frobSq (Z t) := frobSq_nonneg _
    have hdom_mul : 2 * C_R1 * frobSq (Z t) ≤ c₃ * Real.exp (2 * t) * frobSq (Z t) :=
      mul_le_mul_of_nonneg_right hdom hZ_nn
    dsimp only [vderiv]
    rw [hab_eq]
    rw [hfast_eq] at hfast
    linarith
  -- Invoke CodexCollapseFastTime.signed_energy_capture!
  have hcap : ∀ t ≥ T₁,
      a t ≤ b t / 2 ∧
      a t + b t ≤ 3 * (b T₁ - a T₁) *
        Real.exp ((c₃ / 2) * (Real.exp (2 * T₁) - Real.exp (2 * t))) := by
    intro t ht
    refine CodexCollapseFastTime.signed_energy_capture (a := a) (b := b)
      (vh' := vderiv (1 / 2)) (v₁' := vderiv 1) (T := T₁) (K := h * M_Y) (c := c₃)
      hc₃_pos
      (fun u _ => frobSq_nonneg _)
      (fun u _ => frobSq_nonneg _)
      (fun u hu => by
        rw [hab_sum u]
        exact le_trans (hZ_upper u) (mul_le_mul_of_nonneg_left (hY_bound u (le_trans hT₁_ge_T₀ hu)) hh_pos.le))
      (fun u hu => by
        have heq : (fun s => a s - b s / 2) = fun s => (Z s * J (1 / 2) * (Z s)ᵀ).trace := by
          funext s; rw [← hab_J (1 / 2) s]; ring
        rw [heq]
        exact hV_deriv (1 / 2) u hu)
      (fun u hu => by
        have heq : (fun s => a s - b s) = fun s => (Z s * J 1 * (Z s)ᵀ).trace := by
          funext s; rw [← hab_J 1 s]; ring
        rw [heq]
        exact hV_deriv 1 u hu)
      (fun u hu => hV_lower (1 / 2) (by norm_num) (by norm_num) u hu
        (hT_half u (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hu)))
      (fun u hu => hV_lower 1 (by norm_num) (le_refl _) u hu
        (hT_one u (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hu)))
      ht
  -- Extract the final superexponential bound on frobSq (Y t)
  let c : ℝ := c₃ / 2
  have hc_pos : 0 < c := by positivity
  let C_raw : ℝ := ℓ⁻¹ * (3 * (b T₁ - a T₁) * Real.exp (c * Real.exp (2 * T₁)))
  let C : ℝ := max 1 C_raw
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T₁, hT₁_ge_T₀, C, hC_pos, c, hc_pos, fun t ht => ?_⟩
  have hZ_bnd := (hcap t ht).2
  rw [hab_sum t] at hZ_bnd
  have hY_le_Z : frobSq (Y t) ≤ ℓ⁻¹ * frobSq (Z t) := by
    rw [← mul_le_mul_iff_right₀ hℓ_pos, ← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul]
    exact hZ_lower t
  have hmul : frobSq (Y t) ≤
      ℓ⁻¹ * (3 * (b T₁ - a T₁) * Real.exp (c * (Real.exp (2 * T₁) - Real.exp (2 * t)))) :=
    le_trans hY_le_Z (mul_le_mul_of_nonneg_left hZ_bnd (inv_nonneg.mpr hℓ_pos.le))
  have hexp_split : Real.exp (c * (Real.exp (2 * T₁) - Real.exp (2 * t))) =
      Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t)) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp_split] at hmul
  have hrew : ℓ⁻¹ * (3 * (b T₁ - a T₁) *
      (Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t)))) =
      C_raw * Real.exp (-c * Real.exp (2 * t)) := by
    dsimp only [C_raw]; ring
  rw [hrew] at hmul
  exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Corollary of `constant_projector_superexp_decay` under the trace decay bound
`(D t).trace ≤ C_D * Real.exp (-2 * t)`. -/
theorem constant_projector_superexp_decay_of_trace {q n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A Proj : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hProj_sym : Projᵀ = Proj) (hProj_idem : Proj * Proj = Proj) (hProj_comm : A * Proj = Proj * A)
    {T₀ C_D C_R M_Y : ℝ} (hC_D : 0 < C_D) (hC_R : 0 ≤ C_R)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ}
    {Y : ℝ → Matrix (Fin q) (Fin n) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₀, (D t).PosDef)
    (hD_trace : ∀ t ≥ T₀, (D t).trace ≤ C_D * Real.exp (-2 * t))
    (hY_deriv : ∀ t ≥ T₀, ∀ i j,
      HasDerivWithinAt (fun u => Y u i j) (((D t)⁻¹ * Y t * L t + R t) i j) (Ici T₀) t)
    (hR_bound : ∀ t ≥ T₀, frobSq (R t) ≤ C_R ^ 2 * frobSq (Y t))
    (hY_bound : ∀ t ≥ T₀, frobSq (Y t) ≤ M_Y)
    (hL_lim : Tendsto L atTop (𝓝 ((2 : ℝ) • A - τ⁻¹ • (A * Proj)))) :
    ∃ T₁ ≥ T₀, ∃ C > 0, ∃ c > 0, ∀ t ≥ T₁,
      frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t)) := by
  refine constant_projector_superexp_decay hτ hτ_lt hA hProj_sym hProj_idem hProj_comm
    hC_D hC_R hD_pos ?_ hY_deriv hR_bound hY_bound hL_lim
  intro t ht
  have h1 := posSemidef_trace_smul_one_sub (hD_pos t ht).posSemidef
  have h2 : ((C_D * Real.exp (-2 * t) - (D t).trace) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hD_trace t ht))
  have hsum : (C_D * Real.exp (-2 * t)) • (1 : Matrix (Fin q) (Fin q) ℝ) - D t =
      ((D t).trace • (1 : Matrix (Fin q) (Fin q) ℝ) - D t) +
      (C_D * Real.exp (-2 * t) - (D t).trace) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
    ext i j; simp; ring
  rw [hsum]
  exact h1.add h2

/-- Extension of `constant_projector_superexp_decay` to the entire half-line `[T₀, ∞)`. -/
theorem constant_projector_superexp_decay_all {q n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A Proj : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hProj_sym : Projᵀ = Proj) (hProj_idem : Proj * Proj = Proj) (hProj_comm : A * Proj = Proj * A)
    {T₀ C_D C_R M_Y : ℝ} (hC_D : 0 < C_D) (hC_R : 0 ≤ C_R)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ}
    {Y : ℝ → Matrix (Fin q) (Fin n) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₀, (D t).PosDef)
    (hD_le : ∀ t ≥ T₀, ((C_D * Real.exp (-2 * t)) • (1 : Matrix (Fin q) (Fin q) ℝ) - D t).PosSemidef)
    (hY_deriv : ∀ t ≥ T₀, ∀ i j,
      HasDerivWithinAt (fun u => Y u i j) (((D t)⁻¹ * Y t * L t + R t) i j) (Ici T₀) t)
    (hR_bound : ∀ t ≥ T₀, frobSq (R t) ≤ C_R ^ 2 * frobSq (Y t))
    (hY_bound : ∀ t ≥ T₀, frobSq (Y t) ≤ M_Y)
    (hL_lim : Tendsto L atTop (𝓝 ((2 : ℝ) • A - τ⁻¹ • (A * Proj)))) :
    ∃ C > 0, ∃ c > 0, ∀ t ≥ T₀,
      frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t)) := by
  have hM_Y : 0 ≤ M_Y := le_trans (frobSq_nonneg (Y T₀)) (hY_bound T₀ (le_refl _))
  obtain ⟨T₁, _, C, hC, c, hc, hdecay⟩ :=
    constant_projector_superexp_decay hτ hτ_lt hA hProj_sym hProj_idem hProj_comm
      hC_D hC_R hD_pos hD_le hY_deriv hR_bound hY_bound hL_lim
  let C' : ℝ := max C (M_Y * Real.exp (c * Real.exp (2 * T₁)))
  refine ⟨C', lt_of_lt_of_le hC (le_max_left _ _), c, hc, fun t ht => ?_⟩
  by_cases hle : T₁ ≤ t
  · exact le_trans (hdecay t hle) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hlt : t < T₁ := not_le.mp hle
    have hexp_le : Real.exp (2 * t) ≤ Real.exp (2 * T₁) := Real.exp_le_exp.mpr (by linarith)
    have h1 : 1 ≤ Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 : M_Y ≤ M_Y * Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t)) := by
      calc M_Y = M_Y * 1 := (mul_one M_Y).symm
        _ ≤ M_Y * (Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t))) :=
            mul_le_mul_of_nonneg_left h1 hM_Y
        _ = M_Y * Real.exp (c * Real.exp (2 * T₁)) * Real.exp (-c * Real.exp (2 * t)) := by ring
    exact le_trans (hY_bound t ht) (le_trans h2
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

/-! ### Section 3. Single-Scale Positive-Definite Limit of `e^{t/τ} D(t)` (Section 5) -/

private theorem exp_linear_le_superexp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, ∀ t : ℝ, Real.exp (a * t) * Real.exp (-b * Real.exp (2 * t)) ≤ Real.exp K := by
  let α : ℝ := a / (2 * b)
  have hα : 0 < α := div_pos ha (by positivity)
  let K : ℝ := b * α * (Real.log α - 1)
  refine ⟨K, fun t => ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hadd : (2 * t - Real.log α) + 1 ≤ Real.exp (2 * t - Real.log α) :=
    Real.add_one_le_exp (2 * t - Real.log α)
  have hexp_eq : Real.exp (2 * t - Real.log α) = Real.exp (2 * t) / α := by
    rw [Real.exp_sub, Real.exp_log hα]
  rw [hexp_eq] at hadd
  have hmul : α * ((2 * t - Real.log α) + 1) ≤ Real.exp (2 * t) := by
    have := mul_le_mul_of_nonneg_left hadd hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have hmul2 := mul_le_mul_of_nonneg_left hmul hb.le
  have hba : 2 * b * α = a := by
    dsimp only [α]; field_simp [hb.ne']
  have hba_t : b * (α * (2 * t - Real.log α + 1)) = a * t - K := by
    dsimp only [K]
    rw [← hba]
    ring
  linarith

/-- Superexponential decay of `f(t) = D(t)⁻¹ Y(t)` from superexponential decay of `Y(t)`
and the exponential lower bound `D(t) ⪰ c₀ e^{-t/τ} I_q`. -/
theorem superexp_f_from_Y_and_D_lower {q n : ℕ} {τ T₁ c₀ C c : ℝ}
    (hτ : 0 < τ) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hc : 0 < c)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ} {Y : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₁, (D t).PosDef)
    (hD_lower : ∀ t ≥ T₁, (D t - (c₀ * Real.exp (-(t / τ))) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef)
    (hY_decay : ∀ t ≥ T₁, frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t))) :
    ∃ C' > 0, ∃ c' > 0, ∀ t ≥ T₁,
      frobSq ((D t)⁻¹ * Y t) ≤ C' * Real.exp (-c' * Real.exp (2 * t)) := by
  obtain ⟨K, hK⟩ := exp_linear_le_superexp (a := 2 / τ) (b := c / 2) (by positivity) (by positivity)
  let C' : ℝ := max 1 (c₀⁻¹ ^ 2 * C * Real.exp K)
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_left _ _), c / 2, by positivity, fun t ht => ?_⟩
  let m : ℝ := c₀ * Real.exp (-(t / τ))
  have hm_pos : 0 < m := mul_pos hc₀ (Real.exp_pos _)
  have hDinv_ub : (m⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ) - (D t)⁻¹).PosSemidef :=
    posDef_inv_upper_bound (hD_pos t ht) hm_pos (hD_lower t ht)
  have hDinv2_ub : ((m⁻¹ ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) - (D t)⁻¹ * (D t)⁻¹).PosSemidef :=
    posSemidef_sq_upper_bound (hD_pos t ht).inv.posSemidef hDinv_ub
  have hDinv_sym : ((D t)⁻¹)ᵀ = (D t)⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp (hD_pos t ht).inv.isHermitian).eq
  have hf_le : frobSq ((D t)⁻¹ * Y t) ≤ m⁻¹ ^ 2 * frobSq (Y t) := by
    have hnn := psd_product_trace_nonneg (Matrix.posSemidef_self_mul_conjTranspose (Y t)) hDinv2_ub
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
    have htr : frobSq ((D t)⁻¹ * Y t) = ((D t)⁻¹ * (D t)⁻¹ * (Y t * (Y t)ᵀ)).trace := by
      unfold frobSq
      rw [Matrix.transpose_mul, hDinv_sym]
      calc ((D t)⁻¹ * Y t * ((Y t)ᵀ * (D t)⁻¹)).trace
          = ((D t)⁻¹ * (Y t * (Y t)ᵀ) * (D t)⁻¹).trace := by simp only [Matrix.mul_assoc]
        _ = ((D t)⁻¹ * ((D t)⁻¹ * (Y t * (Y t)ᵀ))).trace := Matrix.trace_mul_comm _ _
        _ = ((D t)⁻¹ * (D t)⁻¹ * (Y t * (Y t)ᵀ)).trace := by simp only [Matrix.mul_assoc]
    rw [htr]
    unfold frobSq
    linarith
  have hm_inv_sq : m⁻¹ ^ 2 = c₀⁻¹ ^ 2 * Real.exp (2 / τ * t) := by
    dsimp only [m]
    rw [mul_inv, ← Real.exp_neg, neg_neg, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hsplit : Real.exp (-c * Real.exp (2 * t)) =
      Real.exp (-(c / 2) * Real.exp (2 * t)) * Real.exp (-(c / 2) * Real.exp (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep1 : frobSq ((D t)⁻¹ * Y t) ≤
      c₀⁻¹ ^ 2 * C * (Real.exp (2 / τ * t) * Real.exp (-(c / 2) * Real.exp (2 * t))) *
      Real.exp (-(c / 2) * Real.exp (2 * t)) := by
    have h1 := le_trans hf_le (mul_le_mul_of_nonneg_left (hY_decay t ht) (sq_nonneg m⁻¹))
    rw [hm_inv_sq, hsplit] at h1
    linarith
  have hstep2 : c₀⁻¹ ^ 2 * C * (Real.exp (2 / τ * t) * Real.exp (-(c / 2) * Real.exp (2 * t))) ≤
      c₀⁻¹ ^ 2 * C * Real.exp K :=
    mul_le_mul_of_nonneg_left (hK t) (mul_nonneg (sq_nonneg _) hC)
  have hstep3 := le_trans hstep1 (mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le)
  exact le_trans hstep3 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private theorem posSemidef_entry_abs_le_trace {q : ℕ} {P : Matrix (Fin q) (Fin q) ℝ}
    (hP : P.PosSemidef) (i j : Fin q) : |P i j| ≤ P.trace := by
  have hPsym : P j i = P i j := by
    have h := (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).eq
    exact congrArg (fun M : Matrix (Fin q) (Fin q) ℝ => M i j) h
  have h1 := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hcalc1 : (star (Pi.single i (1 : ℝ) + Pi.single j 1)) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 + Pi.single j 1)) = P i i + P j j + 2 * P i j := by
    simp only [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hPsym]
    ring
  have hcalc2 : (star (Pi.single i (1 : ℝ) - Pi.single j 1)) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 - Pi.single j 1)) = P i i + P j j - 2 * P i j := by
    simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hPsym]
    ring
  rw [hcalc1] at h1
  rw [hcalc2] at h2
  have hdi : P i i ≤ P.trace := by
    unfold Matrix.trace Matrix.diag
    exact Finset.single_le_sum (f := fun k => P k k) (fun k _ => hP.diag_nonneg) (Finset.mem_univ i)
  have hdj : P j j ≤ P.trace := by
    unfold Matrix.trace Matrix.diag
    exact Finset.single_le_sum (f := fun k => P k k) (fun k _ => hP.diag_nonneg) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> linarith

private theorem tendsto_of_deriv_abs_le_exp {g g' : ℝ → ℝ} {T₁ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hd : ∀ t ≥ T₁, HasDerivWithinAt g (g' t) (Ici T₁) t)
    (hb : ∀ t ≥ T₁, |g' t| ≤ C₁ * Real.exp (-t)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  let u1 (t : ℝ) : ℝ := g t + C₁ * Real.exp (-t)
  let u2 (t : ℝ) : ℝ := g t - C₁ * Real.exp (-t)
  have hexp_d : ∀ t : ℝ, HasDerivWithinAt (fun s => C₁ * Real.exp (-s))
      (-(C₁ * Real.exp (-t))) (Ici T₁) t := fun t => by
    have h1 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici T₁) t :=
      (hasDerivWithinAt_id t (Ici T₁)).neg
    have h2 : HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) (Ici T₁) t :=
      h1.exp
    simpa [mul_neg, mul_one] using h2.const_mul C₁
  have hu1_anti : AntitoneOn u1 (Ici T₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₁)
      (fun t ht => ((hd t ht).add (hexp_d t)).continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).add (hexp_d t)).mono interior_subset)
      (fun t ht => ?_)
    have hgt := (abs_le.mp (hb t (interior_subset ht))).2
    linarith
  have hu2_mono : MonotoneOn u2 (Ici T₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₁)
      (fun t ht => ((hd t ht).sub (hexp_d t)).continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).sub (hexp_d t)).mono interior_subset)
      (fun t ht => ?_)
    have hgt := (abs_le.mp (hb t (interior_subset ht))).1
    linarith
  have hu2_bdd : ∀ t ≥ T₁, u2 t ≤ u1 T₁ := fun t ht => by
    have h1 : u2 t ≤ u1 t := by
      dsimp only [u1, u2]
      have : 0 ≤ C₁ * Real.exp (-t) := mul_nonneg hC₁ (Real.exp_pos _).le
      linarith
    exact le_trans h1 (hu1_anti (mem_Ici.mpr (le_refl T₁)) (mem_Ici.mpr ht) ht)
  -- Convert monotone bounded on Ici T₁ to monotone bounded on ℝ via max T₁ t
  let v (t : ℝ) : ℝ := u2 (max T₁ t)
  have hv_mono : Monotone v := fun s t hst =>
    hu2_mono (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max_left T₁ hst)
  have hv_bdd : BddAbove (Set.range v) := ⟨u1 T₁, by rintro _ ⟨t, rfl⟩; exact hu2_bdd _ (le_max_left _ _)⟩
  have hv_lim : Tendsto v atTop (𝓝 (⨆ t, v t)) := tendsto_atTop_ciSup hv_mono hv_bdd
  have hu2_lim : Tendsto u2 atTop (𝓝 (⨆ t, v t)) := by
    refine hv_lim.congr' ?_
    filter_upwards [eventually_ge_atTop T₁] with t ht
    simp [v, max_eq_right ht]
  have hexp_zero : Tendsto (fun t : ℝ => C₁ * Real.exp (-t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
    have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
    simpa using h0.const_mul C₁
  refine ⟨⨆ t, v t, ?_⟩
  have hg_eq : g = fun t => u2 t + C₁ * Real.exp (-t) := by
    funext t; dsimp only [u2]; ring
  rw [hg_eq]
  simpa using hu2_lim.add hexp_zero

/-- Monotonicity of the rescaled matrix `t ↦ Real.exp (t / τ) • D t` along
`τ * D'(t) = f(t) * A * f(t)ᵀ - D(t)`. -/
theorem rescaled_D_loewner_monotone {q n : ℕ} {τ T₁ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ} {f : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₁, (D t).PosDef)
    (hD_deriv : ∀ t ≥ T₁, ∀ i j,
      HasDerivWithinAt (fun u => D u i j) ((τ⁻¹ • (f t * A * (f t)ᵀ - D t)) i j) (Ici T₁) t)
    {s t : ℝ} (hs : T₁ ≤ s) (hst : s ≤ t) :
    (Real.exp (t / τ) • D t - Real.exp (s / τ) • D s).PosSemidef := by
  let G (u : ℝ) : Matrix (Fin q) (Fin q) ℝ := Real.exp (u / τ) • D u
  let G' (u : ℝ) : Matrix (Fin q) (Fin q) ℝ := (τ⁻¹ * Real.exp (u / τ)) • (f u * A * (f u)ᵀ)
  have hG_deriv : ∀ u ≥ T₁, ∀ i j, HasDerivWithinAt (fun r => G r i j) (G' u i j) (Ici T₁) u := by
    intro u hu i j
    have he : HasDerivWithinAt (fun r : ℝ => Real.exp (r / τ))
        (Real.exp (u / τ) * τ⁻¹) (Ici T₁) u := by
      have hdiv : HasDerivWithinAt (fun r : ℝ => r / τ) (1 / τ) (Ici T₁) u :=
        (hasDerivWithinAt_id u (Ici T₁)).div_const τ
      simpa [one_div] using hdiv.exp
    have hmul := he.mul (hD_deriv u hu i j)
    apply hmul.congr_deriv
    simp only [G', Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    have hDs := (Matrix.isHermitian_iff_isSymm.mp (hD_pos s hs).isHermitian).eq
    have hDt := (Matrix.isHermitian_iff_isSymm.mp (hD_pos t (le_trans hs hst)).isHermitian).eq
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, hDs, hDt]
  · let qv (u : ℝ) : ℝ := v ⬝ᵥ (G u *ᵥ v)
    let qv' (u : ℝ) : ℝ := v ⬝ᵥ (G' u *ᵥ v)
    have hqv_deriv : ∀ u ≥ T₁, HasDerivWithinAt qv (qv' u) (Ici T₁) u := by
      intro u hu
      have hsum : ∀ i : Fin q, HasDerivWithinAt (fun r => v i * ∑ j : Fin q, G r i j * v j)
          (v i * ∑ j : Fin q, G' u i j * v j) (Ici T₁) u := fun i =>
        (HasDerivWithinAt.fun_sum fun j _ => (hG_deriv u hu i j).mul_const (v j)).const_mul (v i)
      simpa only [qv, qv', dotProduct, Matrix.mulVec] using
        HasDerivWithinAt.fun_sum fun i _ => hsum i
    have hqv_mono : MonotoneOn qv (Ici T₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₁)
        (fun u hu => (hqv_deriv u hu).continuousWithinAt)
        (fun u hu => (hqv_deriv u (interior_subset hu)).mono interior_subset)
        (fun u hu => ?_)
      have hG'_psd : (G' u).PosSemidef := by
        have hpsd : (f u * A * (f u)ᵀ).PosSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hA.posSemidef.mul_mul_conjTranspose_same (f u)
        exact hpsd.smul (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le)
      simpa only [qv', star_trivial] using hG'_psd.dotProduct_mulVec_nonneg v
    have hle := hqv_mono (mem_Ici.mpr hs) (mem_Ici.mpr (le_trans hs hst)) hst
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    dsimp only [qv, G] at hle
    linarith

/-- MAIN THEOREM 3a (Section 5 of `HebbianCollapseGeneralK.md`):
Single-scale positive-definite limit of `e^{t/τ} D(t)` under an exponential tail upper bound
on `τ⁻¹ e^{t/τ} tr(f(t) A f(t)ᵀ)`. -/
theorem single_scale_posDef_limit_of_exp_bound {q n : ℕ} (hq : 0 < q) {τ T₁ C₁ : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 ≤ C₁)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ} {f : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₁, (D t).PosDef)
    (hD_deriv : ∀ t ≥ T₁, ∀ i j,
      HasDerivWithinAt (fun u => D u i j) ((τ⁻¹ • (f t * A * (f t)ᵀ - D t)) i j) (Ici T₁) t)
    (hf_bound : ∀ t ≥ T₁, τ⁻¹ * Real.exp (t / τ) * (f t * A * (f t)ᵀ).trace ≤ C₁ * Real.exp (-t)) :
    ∃ D_inf : Matrix (Fin q) (Fin q) ℝ,
      D_inf.PosDef ∧
      (D_inf - Real.exp (T₁ / τ) • D T₁).PosSemidef ∧
      Tendsto (fun t => Real.exp (t / τ) • D t) atTop (𝓝 D_inf) ∧
      Tendsto (fun t => (D t).trace) atTop (𝓝 0) ∧
      ((D_inf.trace)⁻¹ • D_inf).PosDef ∧
      ((D_inf.trace)⁻¹ • D_inf).trace = 1 ∧
      Tendsto (fun t => ((D t).trace)⁻¹ • D t) atTop (𝓝 ((D_inf.trace)⁻¹ • D_inf)) := by
  let G (u : ℝ) : Matrix (Fin q) (Fin q) ℝ := Real.exp (u / τ) • D u
  let G' (u : ℝ) : Matrix (Fin q) (Fin q) ℝ := (τ⁻¹ * Real.exp (u / τ)) • (f u * A * (f u)ᵀ)
  have hG_deriv : ∀ u ≥ T₁, ∀ i j, HasDerivWithinAt (fun r => G r i j) (G' u i j) (Ici T₁) u := by
    intro u hu i j
    have he : HasDerivWithinAt (fun r : ℝ => Real.exp (r / τ))
        (Real.exp (u / τ) * τ⁻¹) (Ici T₁) u := by
      have hdiv : HasDerivWithinAt (fun r : ℝ => r / τ) (1 / τ) (Ici T₁) u :=
        (hasDerivWithinAt_id u (Ici T₁)).div_const τ
      simpa [one_div] using hdiv.exp
    have hmul := he.mul (hD_deriv u hu i j)
    apply hmul.congr_deriv
    simp only [G', Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hG'_psd : ∀ u, (G' u).PosSemidef := fun u => by
    have hpsd : (f u * A * (f u)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.posSemidef.mul_mul_conjTranspose_same (f u)
    exact hpsd.smul (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le)
  -- Step 1: Entrywise convergence of G(t) to D_inf
  have hentry_lim : ∀ i j : Fin q, ∃ L : ℝ, Tendsto (fun t => G t i j) atTop (𝓝 L) := by
    intro i j
    refine tendsto_of_deriv_abs_le_exp hC₁ (fun u hu => hG_deriv u hu i j) (fun u hu => ?_)
    have h1 : |G' u i j| ≤ (G' u).trace := posSemidef_entry_abs_le_trace (hG'_psd u) i j
    have h2 : (G' u).trace = τ⁻¹ * Real.exp (u / τ) * (f u * A * (f u)ᵀ).trace := by
      simp only [G', Matrix.trace_smul, smul_eq_mul]
    linarith [hf_bound u hu]
  choose D_inf_raw hD_inf_entry using hentry_lim
  let D_inf : Matrix (Fin q) (Fin q) ℝ := Matrix.of D_inf_raw
  have hG_lim : Tendsto G atTop (𝓝 D_inf) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hD_inf_entry i j
  -- Step 2: Symmetry and Loewner lower bound D_inf ≥ G(T₁) > 0
  have hD_inf_sym : D_infᵀ = D_inf := by
    ext i j
    have hlim1 : Tendsto (fun t => G t j i) atTop (𝓝 (D_inf j i)) := hD_inf_entry j i
    have hlim2 : Tendsto (fun t => G t i j) atTop (𝓝 (D_inf i j)) := hD_inf_entry i j
    have heq_ev : ∀ᶠ t in atTop, G t j i = G t i j := by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      have hsym := (Matrix.isHermitian_iff_isSymm.mp (hD_pos t ht).isHermitian).eq
      have hij : D t j i = D t i j := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ => M i j) hsym
      simp only [G, Matrix.smul_apply, smul_eq_mul, hij]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (heq_ev.mono fun t ht => ht.symm))
  have hD_inf_ge : (D_inf - G T₁).PosSemidef := by
    have hGT1_sym : (G T₁)ᵀ = G T₁ := by
      have hsym := (Matrix.isHermitian_iff_isSymm.mp (hD_pos T₁ (le_refl _)).isHermitian).eq
      simp only [G, Matrix.transpose_smul, hsym]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, hD_inf_sym,
      hGT1_sym], fun v => ?_⟩
    have hquad_lim : Tendsto (fun t => v ⬝ᵥ ((G t - G T₁) *ᵥ v)) atTop
        (𝓝 (v ⬝ᵥ ((D_inf - G T₁) *ᵥ v))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((hD_inf_entry i j).sub tendsto_const_nhds).mul tendsto_const_nhds
    have hev : ∀ᶠ t in atTop, 0 ≤ v ⬝ᵥ ((G t - G T₁) *ᵥ v) := by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      simpa only [star_trivial] using
        (rescaled_D_loewner_monotone hτ hA hD_pos hD_deriv (le_refl T₁) ht).dotProduct_mulVec_nonneg v
    simpa only [star_trivial] using ge_of_tendsto hquad_lim hev
  have hGT1_pos : (G T₁).PosDef := (hD_pos T₁ (le_refl _)).smul (Real.exp_pos _)
  have hD_inf_pos : D_inf.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hD_inf_sym, fun v hv => ?_⟩
    have h1 : 0 < star v ⬝ᵥ (G T₁ *ᵥ v) := hGT1_pos.dotProduct_mulVec_pos hv
    have h2 : 0 ≤ star v ⬝ᵥ ((D_inf - G T₁) *ᵥ v) := hD_inf_ge.dotProduct_mulVec_nonneg v
    simp only [Matrix.sub_mulVec, dotProduct_sub] at h2
    linarith
  -- Step 3: d(t) := (D t).trace → 0
  have hG_tr_lim : Tendsto (fun t => (G t).trace) atTop (𝓝 D_inf.trace) := by
    unfold Matrix.trace Matrix.diag
    exact tendsto_finsetSum _ fun i _ => hD_inf_entry i i
  have hexp_decay : Tendsto (fun t : ℝ => Real.exp (-(t / τ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(t / τ)) atTop atBot := by
      have hdiv : Tendsto (fun t : ℝ => t * τ⁻¹) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (inv_pos.mpr hτ) tendsto_id
      have hneg : Tendsto (fun t : ℝ => -(t * τ⁻¹)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      convert hneg using 1
      funext t
      simp [div_eq_mul_inv]
    exact Real.tendsto_exp_atBot.comp h1
  have hD_tr_lim : Tendsto (fun t => (D t).trace) atTop (𝓝 0) := by
    have heq : (fun t => (D t).trace) = fun t => Real.exp (-(t / τ)) * (G t).trace := by
      funext t
      have hDt : D t = Real.exp (-(t / τ)) • G t := by
        dsimp only [G]
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      conv_lhs => rw [hDt, Matrix.trace_smul, smul_eq_mul]
    rw [heq]
    simpa using hexp_decay.mul hG_tr_lim
  -- Step 4: Normalized limit P(t) = ((D t).trace)⁻¹ • D t → (D_inf.trace)⁻¹ • D_inf
  have hD_inf_tr_pos : 0 < D_inf.trace := by
    unfold Matrix.trace Matrix.diag
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact Finset.sum_pos (fun i _ => by
      have hne : (Pi.single i (1 : ℝ) : Fin q → ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 i
        simp at this
      have hpos := hD_inf_pos.dotProduct_mulVec_pos hne
      simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using hpos)
      Finset.univ_nonempty
  have hP_pos : ((D_inf.trace)⁻¹ • D_inf).PosDef :=
    hD_inf_pos.smul (inv_pos.mpr hD_inf_tr_pos)
  have hP_tr : ((D_inf.trace)⁻¹ • D_inf).trace = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hD_inf_tr_pos.ne']
  have hP_lim : Tendsto (fun t => ((D t).trace)⁻¹ • D t) atTop
      (𝓝 ((D_inf.trace)⁻¹ • D_inf)) := by
    have heq : (fun t => ((D t).trace)⁻¹ • D t) = fun t => ((G t).trace)⁻¹ • G t := by
      funext t
      have hDt : D t = Real.exp (-(t / τ)) • G t := by
        dsimp only [G]
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      conv_lhs => rw [hDt]
      rw [Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
      have hcancel : (G t).trace⁻¹ * (Real.exp (-(t / τ)))⁻¹ * Real.exp (-(t / τ)) = (G t).trace⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
      rw [mul_comm (Real.exp (-(t / τ)))⁻¹, hcancel]
    rw [heq]
    exact (hG_tr_lim.inv₀ hD_inf_tr_pos.ne').smul hG_lim
  exact ⟨D_inf, hD_inf_pos, hD_inf_ge, hG_lim, hD_tr_lim, hP_pos, hP_tr, hP_lim⟩

/-- MAIN THEOREM 3b (Section 5 of `HebbianCollapseGeneralK.md`):
Single-scale positive-definite limit of `e^{t/τ} D(t)` under superexponential decay
`frobSq (f t) ≤ C * Real.exp (-c * Real.exp (2 * t))`. -/
theorem single_scale_posDef_limit_of_superexp {q n : ℕ} (hq : 0 < q) {τ T₁ C c : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hc : 0 < c)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ} {f : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₁, (D t).PosDef)
    (hD_deriv : ∀ t ≥ T₁, ∀ i j,
      HasDerivWithinAt (fun u => D u i j) ((τ⁻¹ • (f t * A * (f t)ᵀ - D t)) i j) (Ici T₁) t)
    (hf_decay : ∀ t ≥ T₁, frobSq (f t) ≤ C * Real.exp (-c * Real.exp (2 * t))) :
    ∃ D_inf : Matrix (Fin q) (Fin q) ℝ,
      D_inf.PosDef ∧
      (D_inf - Real.exp (T₁ / τ) • D T₁).PosSemidef ∧
      Tendsto (fun t => Real.exp (t / τ) • D t) atTop (𝓝 D_inf) ∧
      Tendsto (fun t => (D t).trace) atTop (𝓝 0) ∧
      ((D_inf.trace)⁻¹ • D_inf).PosDef ∧
      ((D_inf.trace)⁻¹ • D_inf).trace = 1 ∧
      Tendsto (fun t => ((D t).trace)⁻¹ • D t) atTop (𝓝 ((D_inf.trace)⁻¹ • D_inf)) := by
  obtain ⟨_, h, _, hh_pos, _, hA_high⟩ := posDef_exists_spectral_bounds hA
  obtain ⟨K, hK⟩ := exp_linear_le_superexp (a := τ⁻¹ + 1) (b := c) (by positivity) hc
  let C₁ : ℝ := τ⁻¹ * h * C * Real.exp K
  have hC₁ : 0 ≤ C₁ := by positivity
  refine single_scale_posDef_limit_of_exp_bound hq hτ hC₁ hA hD_pos hD_deriv fun t ht => ?_
  have hfA_le : (f t * A * (f t)ᵀ).trace ≤ h * frobSq (f t) := by
    have hnn : 0 ≤ (f t * (h • 1 - A) * (f t)ᵀ).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA_high.mul_mul_conjTranspose_same (f t)).trace_nonneg
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
    unfold frobSq
    linarith
  have h1 : τ⁻¹ * Real.exp (t / τ) * (f t * A * (f t)ᵀ).trace ≤
      τ⁻¹ * Real.exp (t / τ) * (h * (C * Real.exp (-c * Real.exp (2 * t)))) :=
    mul_le_mul_of_nonneg_left
      (le_trans hfA_le (mul_le_mul_of_nonneg_left (hf_decay t ht) hh_pos.le))
      (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le)
  have hexp_mul : Real.exp (t / τ) * Real.exp (-c * Real.exp (2 * t)) =
      (Real.exp ((τ⁻¹ + 1) * t) * Real.exp (-c * Real.exp (2 * t))) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h2 : τ⁻¹ * Real.exp (t / τ) * (h * (C * Real.exp (-c * Real.exp (2 * t)))) =
      (τ⁻¹ * h * C) * (Real.exp ((τ⁻¹ + 1) * t) * Real.exp (-c * Real.exp (2 * t))) *
        Real.exp (-t) := by
    have : τ⁻¹ * Real.exp (t / τ) * (h * (C * Real.exp (-c * Real.exp (2 * t)))) =
        (τ⁻¹ * h * C) * (Real.exp (t / τ) * Real.exp (-c * Real.exp (2 * t))) := by ring
    rw [this, hexp_mul]; ring
  rw [h2] at h1
  have h3 : (τ⁻¹ * h * C) * (Real.exp ((τ⁻¹ + 1) * t) * Real.exp (-c * Real.exp (2 * t))) ≤ C₁ := by
    dsimp only [C₁]
    exact mul_le_mul_of_nonneg_left (hK t) (by positivity)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)

/-- End-to-end Proposition 5.1 of `HebbianCollapseGeneralK.md`:
combining constant-projector superexponential decay of `Y`, automatic exponential lower bound
on `D` from `τ D' = f A fᵀ - D`, superexponential decay of `f = D⁻¹ Y`, and the positive-definite
single-scale limit `e^{t/τ} D(t) → D_∞`, `d(t) → 0`, `P(t) → P_*`. -/
theorem section5_superexp_and_single_scale_limit {q n : ℕ} (hq : 0 < q) {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A Proj : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hProj_sym : Projᵀ = Proj) (hProj_idem : Proj * Proj = Proj) (hProj_comm : A * Proj = Proj * A)
    {T₀ C_D C_R M_Y : ℝ} (hC_D : 0 < C_D) (hC_R : 0 ≤ C_R)
    {D : ℝ → Matrix (Fin q) (Fin q) ℝ}
    {Y : ℝ → Matrix (Fin q) (Fin n) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hD_pos : ∀ t ≥ T₀, (D t).PosDef)
    (hD_le : ∀ t ≥ T₀, ((C_D * Real.exp (-2 * t)) • (1 : Matrix (Fin q) (Fin q) ℝ) - D t).PosSemidef)
    (hD_deriv : ∀ t ≥ T₀, ∀ i j,
      HasDerivWithinAt (fun u => D u i j)
        ((τ⁻¹ • (((D t)⁻¹ * Y t) * A * ((D t)⁻¹ * Y t)ᵀ - D t)) i j) (Ici T₀) t)
    (hY_deriv : ∀ t ≥ T₀, ∀ i j,
      HasDerivWithinAt (fun u => Y u i j) (((D t)⁻¹ * Y t * L t + R t) i j) (Ici T₀) t)
    (hR_bound : ∀ t ≥ T₀, frobSq (R t) ≤ C_R ^ 2 * frobSq (Y t))
    (hY_bound : ∀ t ≥ T₀, frobSq (Y t) ≤ M_Y)
    (hL_lim : Tendsto L atTop (𝓝 ((2 : ℝ) • A - τ⁻¹ • (A * Proj)))) :
    (∃ C > 0, ∃ c > 0, ∀ t ≥ T₀, frobSq (Y t) ≤ C * Real.exp (-c * Real.exp (2 * t))) ∧
    (∃ C' > 0, ∃ c' > 0, ∀ t ≥ T₀, frobSq ((D t)⁻¹ * Y t) ≤ C' * Real.exp (-c' * Real.exp (2 * t))) ∧
    (∃ D_inf : Matrix (Fin q) (Fin q) ℝ,
      D_inf.PosDef ∧
      Tendsto (fun t => Real.exp (t / τ) • D t) atTop (𝓝 D_inf) ∧
      Tendsto (fun t => (D t).trace) atTop (𝓝 0) ∧
      ((D_inf.trace)⁻¹ • D_inf).PosDef ∧
      ((D_inf.trace)⁻¹ • D_inf).trace = 1 ∧
      Tendsto (fun t => ((D t).trace)⁻¹ • D t) atTop (𝓝 ((D_inf.trace)⁻¹ • D_inf))) := by
  -- Part 1: Superexponential decay of Y on [T₀, ∞)
  obtain ⟨C, hC, c, hc, hY_decay⟩ :=
    constant_projector_superexp_decay_all hτ hτ_lt hA hProj_sym hProj_idem hProj_comm
      hC_D hC_R hD_pos hD_le hY_deriv hR_bound hY_bound hL_lim
  -- Part 2: Exponential lower bound on D(t) from (e^{t/τ} D(t))' ⪰ 0
  obtain ⟨ℓD, _, hℓD_pos, _, hDT0_low, _⟩ := posDef_exists_spectral_bounds (hD_pos T₀ (le_refl _))
  let c₀ : ℝ := ℓD * Real.exp (T₀ / τ)
  have hc₀_pos : 0 < c₀ := mul_pos hℓD_pos (Real.exp_pos _)
  have hD_lower : ∀ t ≥ T₀,
      (D t - (c₀ * Real.exp (-(t / τ))) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef := by
    intro t ht
    have hmono := rescaled_D_loewner_monotone (f := fun u => (D u)⁻¹ * Y u)
      hτ hA hD_pos hD_deriv (le_refl T₀) ht
    have hstep1 : (Real.exp (t / τ) • D t - c₀ • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef := by
      have h1 : (Real.exp (T₀ / τ) • (D T₀ - ℓD • (1 : Matrix (Fin q) (Fin q) ℝ))).PosSemidef :=
        hDT0_low.smul (Real.exp_pos _).le
      have heq : Real.exp (t / τ) • D t - c₀ • (1 : Matrix (Fin q) (Fin q) ℝ) =
          (Real.exp (t / τ) • D t - Real.exp (T₀ / τ) • D T₀) +
          Real.exp (T₀ / τ) • (D T₀ - ℓD • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
        dsimp only [c₀]
        ext i j; simp; ring
      rw [heq]
      exact hmono.add h1
    have hsmul := hstep1.smul (Real.exp_pos (-(t / τ))).le
    have heq2 : Real.exp (-(t / τ)) •
        (Real.exp (t / τ) • D t - c₀ • (1 : Matrix (Fin q) (Fin q) ℝ)) =
        D t - (c₀ * Real.exp (-(t / τ))) • 1 := by
      rw [smul_sub, smul_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
        mul_comm]
    rwa [heq2] at hsmul
  -- Part 3: Superexponential decay of f(t) = D(t)⁻¹ Y(t)
  obtain ⟨C', hC', c', hc', hf_decay⟩ :=
    superexp_f_from_Y_and_D_lower hτ hc₀_pos hC.le hc hD_pos hD_lower hY_decay
  -- Part 4: Single-scale positive-definite limit of e^{t/τ} D(t)
  obtain ⟨D_inf, hD_inf_pos, _, hG_lim, htr_lim, hP_pos, hP_tr, hP_lim⟩ :=
    single_scale_posDef_limit_of_superexp hq hτ hC'.le hc' hA hD_pos hD_deriv hf_decay
  exact ⟨⟨C, hC, c, hc, hY_decay⟩, ⟨C', hC', c', hc', hf_decay⟩,
    ⟨D_inf, hD_inf_pos, hG_lim, htr_lim, hP_pos, hP_tr, hP_lim⟩⟩

end HebbianBlockDissipation
