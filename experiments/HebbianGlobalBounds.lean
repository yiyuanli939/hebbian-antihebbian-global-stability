import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-!
# Global analytic bounds, finite-time cone entry, and transverse Hurwitz Lyapunov for `IsSolution`

Proves directly from the official `OMA.S_aist_hebbian_antihebbian_global_stability.IsSolution`:
1. `M_exp_lower_bound`: `M(t) ≥ exp(-t/τ) • M(0)` for all `t ≥ 0`, `τ > 0`, `A.PosDef`.
2. `cone_finite_time_lower_bound` and `cone_finite_time_entry`: Codex's finite-time cone entry
   theorem (`HebbianSpectralPerturbation.md` §4): for `0 < τ < 1/2`, if `M(0) ≥ m₀ • 1` (`m₀ > 0`)
   and `C(0) + 2 τ m₀² • 1 ≥ δ • 1`, then
     `C(t) ≥ exp(-4t) * (δ - 2 τ m₀² exp(-(2/τ - 4) t)) • 1`
   for all `t ≥ 0`, hence `C(t).PosSemidef` for all `t ≥ T`.
3. `M_cone_lower_floor`: Once `C(t).PosSemidef` holds for all `t ≥ T` and `A ≥ λ_min • 1`,
     `M(t) ≥ exp(-(t-T)/τ) • M(T) + (2 τ λ_min (1 - exp(-(t-T)/τ))) • 1`
   for all `t ≥ T`.
4. `barrier_deriv_le` and `barrier_global_upper_bound`: Global uniform upper bound on the
   coercive dissipative barrier `B(t) = tr(W Wᵀ) - 2 τ tr(M²) + (2 τ / (3 L)) tr(M³)`
   for all `t ≥ 0`, `0 < τ ≤ 1/2`, `A ≤ L • 1`.
5. `transverse_2x2_lyapunov`: Exact parameter-free positive-definite quadratic Lyapunov function
   for Codex's 2x2 transverse linearization block `L_{ij}` (`HebbianPointLimit.md`) for ALL
   `0 < τ ≤ 1/2` and ALL `λ_i, λ_j > 0`.
-/

namespace HebbianGlobalBounds

open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability

private theorem monotone_of_deriv_on_Ici {a : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hg : ∀ t, a ≤ t → 0 ≤ g t) : MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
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

private theorem quad_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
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

private theorem trace_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) :
    HasDerivWithinAt (fun u => (D u).trace) D'.trace s t := by
  unfold Matrix.trace Matrix.diag
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact h i i

/-- Elementary adjoint identity `u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v` (independent of Mathlib naming). -/
private theorem dot_mulVec_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Congruence of `A.PosDef` gives `F A Fᵀ` positive semidefinite for any `F`. -/
private theorem F_A_FT_quad_nonneg {k n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (F : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) :
    0 ≤ star v ⬝ᵥ ((F * A * Fᵀ) *ᵥ v) := by
  have h1 : star v ⬝ᵥ ((F * A * Fᵀ) *ᵥ v) = star (Fᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Fᵀ *ᵥ v)) := by
    simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_adjoint, ← Matrix.mulVec_mulVec]
  rw [h1]
  exact hA.posSemidef.dotProduct_mulVec_nonneg (Fᵀ *ᵥ v)

/-- Theorem 1: Exponential lower bound `M(t) ≥ exp(-t/τ) • M(0)` for all `t ≥ 0` and `τ > 0`. -/
theorem M_exp_lower_bound {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (v : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / τ) * (star v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)) ≤
      star v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let f (u : ℝ) := Real.exp (u / τ) * (star v ⬝ᵥ (Matrix.of (M u) *ᵥ v))
  have hmon : MonotoneOn f (Ici 0) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => τ⁻¹ * Real.exp (u / τ) *
        (star v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v)))
    · intro u hu
      obtain ⟨hM, _, dM⟩ := sol u hu
      have hy (a b) : HasDerivWithinAt (fun s => Matrix.of (M s) a b)
          (rhsM τ A (Matrix.of (W u)) (Matrix.of (M u)) a b) (Ici 0) u :=
        hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
      have hq := quad_deriv hy v
      have he : HasDerivWithinAt (fun s : ℝ => Real.exp (s / τ))
          (Real.exp (u / τ) * τ⁻¹) (Ici 0) u := by
        simpa [div_eq_mul_inv] using
          (((hasDerivWithinAt_id u (Ici 0)).mul_const τ⁻¹).exp)
      apply (he.mul hq).congr_deriv
      simp only [rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul]
      ring
    · intro u hu
      obtain ⟨hM, _, _⟩ := sol u hu
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
      have hMinvT : ((Matrix.of (M u))⁻¹)ᵀ = (Matrix.of (M u))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMT]
      have hF : (Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹ =
          ((Matrix.of (M u))⁻¹ * Matrix.of (W u)) * A *
          ((Matrix.of (M u))⁻¹ * Matrix.of (W u))ᵀ := by
        simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
      rw [hF]
      exact mul_nonneg (by positivity) (F_A_FT_quad_nonneg hA _ v)
  have hle := hmon (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  dsimp only [f] at hle
  simp only [zero_div, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp (t / τ) := Real.exp_pos _
  have hinv : Real.exp (-t / τ) = (Real.exp (t / τ))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [hinv, inv_mul_le_iff₀ hpos]
  exact hle

/-- Spectral lower bound on `M²`: if `M` is symmetric and `vᵀ M v ≥ c ‖v‖²` for all `v` (`c ≥ 0`),
then `vᵀ M² v ≥ c² ‖v‖²` for all `v` (via Cauchy-Schwarz `‖M v‖ · ‖v‖ ≥ vᵀ M v`). -/
private theorem sq_quad_ge_of_quad_ge {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hMT : Mᵀ = M) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ v : Fin k → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) (v : Fin k → ℝ) :
    c ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((M * M) *ᵥ v) := by
  have h1 : v ⬝ᵥ ((M * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, hMT]
  rw [h1]
  -- Expand 0 ≤ (M*ᵥv - c•v) ⬝ᵥ (M*ᵥv - c•v) = ‖Mv‖² - 2 c (v ⬝ᵥ Mv) + c² ‖v‖²
  have hnn : 0 ≤ (M *ᵥ v - c • v) ⬝ᵥ (M *ᵥ v - c • v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (M *ᵥ v - c • v) ⬝ᵥ (M *ᵥ v - c • v) =
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) - 2 * c * (v ⬝ᵥ (M *ᵥ v)) + c ^ 2 * (v ⬝ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (M *ᵥ v) v]
    ring
  rw [hexp] at hnn
  have hv := hM v
  nlinarith

/-- Symmetric defect `C(τ, W, M) = W Wᵀ - 2 τ M²`. -/
def defect {k n : ℕ} (τ : ℝ) (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  W * Wᵀ - (2 * τ) • (M * M)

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

private theorem weighted_defect_deriv {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun u => Real.exp (4 * u) * defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (4 * (1 - 2 * τ) * Real.exp (4 * t) * (Matrix.of (M t) * Matrix.of (M t)) i j)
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
  have hg := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ) hx (fun a b => hx b a) i j
  have hh := mul_entry_deriv (U := Y) (V := Y) hy hy i j
  have hd := hg.sub (hh.const_mul (2 * τ))
  have he : HasDerivWithinAt (fun u : ℝ => Real.exp (4 * u)) (Real.exp (4 * t) * 4) (Ici 0) t := by
    simpa using (((hasDerivWithinAt_id t (Ici 0)).const_mul (4 : ℝ)).exp)
  have hid := congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B i j)
    (hebbian_symm_diff_id τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  change (P * (X t)ᵀ + X t * Pᵀ) i j - (2 * τ) * ((Q * Y t + Y t * Q) i j) =
    (-4) * ((X t * (X t)ᵀ) i j - (Y t * Y t) i j) at hid
  apply (he.mul hd).congr_deriv
  symm
  change _ = Real.exp (4 * t) * 4 * ((X t * (X t)ᵀ) i j - (2 * τ) * (Y t * Y t) i j) +
    Real.exp (4 * t) * ((P * (X t)ᵀ + X t * Pᵀ) i j - (2 * τ) * ((Q * Y t + Y t * Q) i j))
  rw [hid]
  change 4 * (1 - 2 * τ) * Real.exp (4 * t) * (Y t * Y t) i j = _
  ring

/-- Theorem 2 (Codex §4): Explicit finite-time lower bound on the cone defect `C(t) = W Wᵀ - 2 τ M²`
for every `0 < τ < 1/2` and `t ≥ 0`. -/
theorem cone_finite_time_lower_bound {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {m₀ δ : ℝ} (hm₀ : 0 ≤ m₀)
    (hM0 : ∀ v : Fin k → ℝ, m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hδ : ∀ v : Fin k → ℝ,
      δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) +
        2 * τ * m₀ ^ 2 * (v ⬝ᵥ v))
    (v : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t) * (δ - 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
  let b : ℝ := 2 / τ - 4
  have hb : 0 < b := by
    dsimp only [b]
    rw [sub_pos, lt_div_iff₀ hτ]
    linarith
  have hcoef : 4 * (1 - 2 * τ) = 2 * τ * b := by
    dsimp only [b]
    field_simp [hτ.ne']
    ring
  -- Let g(u) = exp(4u) vᵀ C(u) v + 2 τ m₀² exp(-b u) ‖v‖².
  -- Then g'(u) = 4(1-2τ) exp(4u) (vᵀ M(u)² v - m₀² exp(-2u/τ) ‖v‖²) ≥ 0!
  let g (u : ℝ) := Real.exp (4 * u) * (v ⬝ᵥ (defect τ (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)) +
    2 * τ * m₀ ^ 2 * Real.exp (-b * u) * (v ⬝ᵥ v)
  have hmon : MonotoneOn g (Ici 0) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => 4 * (1 - 2 * τ) * Real.exp (4 * u) *
        (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v) -
          (Real.exp (-u / τ) * m₀) ^ 2 * (v ⬝ᵥ v)))
    · intro u hu
      have hq := quad_deriv (weighted_defect_deriv hτ hA sol hu) v
      have hq' : HasDerivWithinAt
          (fun s => Real.exp (4 * s) * (v ⬝ᵥ (defect τ (Matrix.of (W s)) (Matrix.of (M s)) *ᵥ v)))
          (4 * (1 - 2 * τ) * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)))
          (Ici 0) u := by
        convert hq using 1
        · funext s
          simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
        · simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
      have he2 : HasDerivWithinAt
          (fun s => 2 * τ * m₀ ^ 2 * Real.exp (-b * s) * (v ⬝ᵥ v))
          (2 * τ * m₀ ^ 2 * (Real.exp (-b * u) * (-b)) * (v ⬝ᵥ v)) (Ici 0) u := by
        have h1 : HasDerivWithinAt (fun s : ℝ => Real.exp (-b * s))
            (Real.exp (-b * u) * (-b)) (Ici 0) u := by
          simpa using (((hasDerivWithinAt_id u (Ici 0)).const_mul (-b)).exp)
        exact (h1.const_mul (2 * τ * m₀ ^ 2)).mul_const (v ⬝ᵥ v)
      apply (hq'.add he2).congr_deriv
      have hexp : Real.exp (4 * u) * (Real.exp (-u / τ)) ^ 2 = Real.exp (-b * u) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [b]
        field_simp [hτ.ne']
        ring
      rw [hcoef]
      symm
      calc 2 * τ * b * Real.exp (4 * u) *
            (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v) -
              (Real.exp (-u / τ) * m₀) ^ 2 * (v ⬝ᵥ v))
          = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) -
            2 * τ * b * m₀ ^ 2 * (Real.exp (4 * u) * (Real.exp (-u / τ)) ^ 2) * (v ⬝ᵥ v) := by ring
        _ = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) -
            2 * τ * b * m₀ ^ 2 * Real.exp (-b * u) * (v ⬝ᵥ v) := by rw [hexp]
        _ = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) +
            2 * τ * m₀ ^ 2 * (Real.exp (-b * u) * -b) * (v ⬝ᵥ v) := by ring
    · intro u hu
      have hMu := (sol u hu).1
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hMu.isHermitian).eq
      have hlow : ∀ w : Fin k → ℝ, (Real.exp (-u / τ) * m₀) * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (Matrix.of (M u) *ᵥ w) := fun w => by
        have hm := M_exp_lower_bound hτ hA sol w hu
        simp only [star_trivial] at hm
        calc (Real.exp (-u / τ) * m₀) * (w ⬝ᵥ w)
            = Real.exp (-u / τ) * (m₀ * (w ⬝ᵥ w)) := by ring
          _ ≤ Real.exp (-u / τ) * (w ⬝ᵥ (Matrix.of (M 0) *ᵥ w)) :=
              mul_le_mul_of_nonneg_left (hM0 w) (Real.exp_pos _).le
          _ ≤ w ⬝ᵥ (Matrix.of (M u) *ᵥ w) := hm
      have hsq := sq_quad_ge_of_quad_ge hMT (mul_nonneg (Real.exp_pos _).le hm₀) hlow v
      have h12 : 0 ≤ 1 - 2 * τ := by linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hle := hmon (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
  have hpos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have hinv : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hinv, mul_assoc, inv_mul_le_iff₀ hpos]
  linarith [hδ v]

/-- Corollary 2b: Finite-time entry into the matrix cone `{W Wᵀ ≥ 2 τ M²}`. -/
theorem cone_finite_time_entry {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {m₀ δ : ℝ} (hm₀ : 0 < m₀) (hδ_pos : 0 < δ)
    (hM0 : ∀ v : Fin k → ℝ, m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hδ : ∀ v : Fin k → ℝ,
      δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) +
        2 * τ * m₀ ^ 2 * (v ⬝ᵥ v))
    {t : ℝ} (ht : 0 ≤ t)
    (htT : Real.log (2 * τ * m₀ ^ 2 / δ) / (2 / τ - 4) ≤ t) :
    (defect τ (Matrix.of (W t)) (Matrix.of (M t))).PosSemidef := by
  have hb : 0 < 2 / τ - 4 := by rw [sub_pos, lt_div_iff₀ hτ]; linarith
  have hratio_pos : 0 < 2 * τ * m₀ ^ 2 / δ := by positivity
  have hbt : Real.log (2 * τ * m₀ ^ 2 / δ) ≤ (2 / τ - 4) * t := by
    have h1 := (div_le_iff₀ hb).mp htT
    linarith
  have hexp : 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t) ≤ δ := by
    have h1 : 2 * τ * m₀ ^ 2 / δ ≤ Real.exp ((2 / τ - 4) * t) := by
      calc 2 * τ * m₀ ^ 2 / δ = Real.exp (Real.log (2 * τ * m₀ ^ 2 / δ)) :=
            (Real.exp_log hratio_pos).symm
        _ ≤ Real.exp ((2 / τ - 4) * t) := Real.exp_le_exp.mpr hbt
    have h2 : 2 * τ * m₀ ^ 2 ≤ δ * Real.exp ((2 / τ - 4) * t) := by
      have h' := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have hinv : Real.exp (-(2 / τ - 4) * t) = (Real.exp ((2 / τ - 4) * t))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    change _ᵀ = _
    simp only [defect, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      (isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq]
  · intro v
    simp only [star_trivial]
    have hlow := cone_finite_time_lower_bound hτ hτ_lt hA sol hm₀.le hM0 hδ v ht
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hnn : 0 ≤ Real.exp (-4 * t) * (δ - 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t)) *
        (v ⬝ᵥ v) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hexp)) hvv
    exact hnn.trans hlow

/-- Theorem 3: Uniform SPD lower floor for `M(t)` once inside the matrix cone `{W Wᵀ ≥ 2 τ M²}`.
If `A ≥ λ_min • 1` and `defect(u).PosSemidef` for all `u ≥ T`, then for all `t ≥ T`:
  `M(t) ≥ exp(-(t-T)/τ) M(T) + 2 τ λ_min (1 - exp(-(t-T)/τ)) • 1`. -/
theorem M_cone_lower_floor {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {lam_min : ℝ} (hlam_nn : 0 ≤ lam_min)
    (hlam : ∀ x : Fin n → ℝ, lam_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {T : ℝ} (hT : 0 ≤ T)
    (hcone : ∀ u, T ≤ u → (defect τ (Matrix.of (W u)) (Matrix.of (M u))).PosSemidef)
    (v : Fin k → ℝ) {t : ℝ} (ht : T ≤ t) :
    Real.exp (-(t - T) / τ) * (v ⬝ᵥ (Matrix.of (M T) *ᵥ v)) +
      2 * τ * lam_min * (1 - Real.exp (-(t - T) / τ)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let f (u : ℝ) := Real.exp ((u - T) / τ) *
    (v ⬝ᵥ (Matrix.of (M u) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v))
  have hmon : MonotoneOn f (Ici T) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => τ⁻¹ * Real.exp ((u - T) / τ) *
        (v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v)))
    · intro u hu
      have hu0 : 0 ≤ u := hT.trans hu
      obtain ⟨_, _, dM⟩ := sol u hu0
      have hy (a b) : HasDerivWithinAt (fun s => Matrix.of (M s) a b)
          (rhsM τ A (Matrix.of (W u)) (Matrix.of (M u)) a b) (Ici T) u :=
        (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b).mono (Ici_subset_Ici.mpr hT)
      have hq := (quad_deriv hy v).sub_const (2 * τ * lam_min * (v ⬝ᵥ v))
      have he : HasDerivWithinAt (fun s : ℝ => Real.exp ((s - T) / τ))
          (Real.exp ((u - T) / τ) * τ⁻¹) (Ici T) u := by
        simpa [div_eq_mul_inv] using
          ((((hasDerivWithinAt_id u (Ici T)).sub_const T).mul_const τ⁻¹).exp)
      apply (he.mul hq).congr_deriv
      simp only [star_trivial, rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
        dotProduct_sub, smul_eq_mul]
      ring
    · intro u hu
      have hu0 : 0 ≤ u := hT.trans hu
      obtain ⟨hM, _, _⟩ := sol u hu0
      have hdet : IsUnit (Matrix.of (M u)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
      have hMinvT : ((Matrix.of (M u))⁻¹)ᵀ = (Matrix.of (M u))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMT]
      have hMinvM : (Matrix.of (M u))⁻¹ * Matrix.of (M u) = 1 :=
        Matrix.nonsing_inv_mul _ hdet
      let y := (Matrix.of (M u))⁻¹ *ᵥ v
      let x := (Matrix.of (W u))ᵀ *ᵥ y
      have hquad : v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v) = x ⬝ᵥ (A *ᵥ x) := by
        dsimp only [x, y]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          dot_mulVec_adjoint, hMinvT, ← Matrix.mulVec_mulVec, dot_mulVec_adjoint,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hxx : x ⬝ᵥ x = y ⬝ᵥ ((Matrix.of (W u) * (Matrix.of (W u))ᵀ) *ᵥ y) := by
        dsimp only [x]
        rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, Matrix.transpose_transpose, dotProduct_comm]
      have hcone_y := (hcone u hu).dotProduct_mulVec_nonneg y
      simp only [star_trivial, defect, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hcone_y
      have hM2y : y ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ y) = v ⬝ᵥ v := by
        dsimp only [y]
        rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, hMT, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      rw [hM2y] at hcone_y
      have hstep : 2 * τ * lam_min * (v ⬝ᵥ v) ≤ x ⬝ᵥ (A *ᵥ x) := by
        calc 2 * τ * lam_min * (v ⬝ᵥ v)
            = lam_min * (2 * τ * (v ⬝ᵥ v)) := by ring
          _ ≤ lam_min * (x ⬝ᵥ x) := by
              rw [hxx]
              exact mul_le_mul_of_nonneg_left hcone_y hlam_nn
          _ ≤ x ⬝ᵥ (A *ᵥ x) := hlam x
      rw [hquad]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hstep)
  have hle := hmon (show T ∈ Ici T by simp) ht ht
  dsimp only [f] at hle
  simp only [sub_self, zero_div, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp ((t - T) / τ) := Real.exp_pos _
  have hinv : Real.exp (-(t - T) / τ) = (Real.exp ((t - T) / τ))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  have h1 : Real.exp (-(t - T) / τ) * (v ⬝ᵥ (Matrix.of (M T) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v)) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v) := by
    rw [hinv, inv_mul_le_iff₀ hpos]
    exact hle
  linarith

/-- Theorem 3b (Global dissipative barrier): For `B(t) = tr(W Wᵀ) - 2 τ tr(M²) + (2 τ / (3 L)) tr(M³)`
with `A ≤ L • 1` (`L > 0`), `B'(t) ≤ -2 tr(W Wᵀ) + 4 tr(M²) - (2 / L) tr(M³)` for all `t ≥ 0`
and all `τ > 0` (directly from `IsSolution`). -/
noncomputable def barrier {k n : ℕ} (τ L : ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (W * Wᵀ).trace - 2 * τ * (M * M).trace + (2 * τ / (3 * L)) * (M * M * M).trace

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
  -- Note: tr((Q*Y + Y*Q)*Y + Y*Y*Q) = 3 * tr(Y*Y*Q) by cyclic invariance of trace!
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
          = Y t * (Y t * (Y t)⁻¹) * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by simp only [Matrix.mul_assoc]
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

/-- Corollary 3c: Whenever `A ≤ L • 1` (`L > 0`), the dissipative barrier derivative satisfies
`B'(t) ≤ -2 tr(W Wᵀ) + 4 tr(M²) - (2 / L) tr(M³)` for ALL `t ≥ 0` and ALL `τ > 0`. -/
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

/-- Theorem 4 (Codex `HebbianPointLimit.md`): Exact parameter-free positive-definite quadratic
Lyapunov function for the 2x2 transverse linearization block
  `s' = -4 s + a (l1⁻¹ + l2⁻¹) k`
  `k' = 2 (l1 + l2) s - (τ⁻¹ + a (l1/l2 + l2/l1)) k`
for EVERY `0 < τ ≤ 1/2` and EVERY `l1 > 0, l2 > 0` (`a = τ⁻¹ - 2 ≥ 0`). -/
def hurwitzLyap2 (α β γ δ s k : ℝ) : ℝ :=
  let D := α * δ - β * γ
  (γ ^ 2 + δ ^ 2 + D) * s ^ 2 - 2 * (α * γ + β * δ) * s * k + (α ^ 2 + β ^ 2 + D) * k ^ 2

/-- Universal 2x2 Routh-Hurwitz Lyapunov identity: for ANY `α, β, γ, δ`, along
`s' = α s + β k`, `k' = γ s + δ k`, the quadratic form `hurwitzLyap2` satisfies
`d/dt hurwitzLyap2 = 2 (α + δ) (α δ - β γ) (s² + k²)`. -/
theorem hurwitzLyap2_deriv {α β γ δ t : ℝ} {s k : ℝ → ℝ}
    (ds : HasDerivAt s (α * s t + β * k t) t)
    (dk : HasDerivAt k (γ * s t + δ * k t) t) :
    HasDerivAt (fun u => hurwitzLyap2 α β γ δ (s u) (k u))
      (2 * (α + δ) * (α * δ - β * γ) * ((s t) ^ 2 + (k t) ^ 2)) t := by
  have h1 := (ds.pow 2).const_mul (γ ^ 2 + δ ^ 2 + (α * δ - β * γ))
  have h2 := (ds.const_mul (2 * (α * γ + β * δ))).mul dk
  have h3 := (dk.pow 2).const_mul (α ^ 2 + β ^ 2 + (α * δ - β * γ))
  apply ((h1.sub h2).add h3).congr_deriv
  norm_num
  ring

/-- Universal strict positive definiteness of `hurwitzLyap2` whenever `α δ - β γ > 0`. -/
theorem hurwitzLyap2_pos {α β γ δ s k : ℝ}
    (hD : 0 < α * δ - β * γ) (hne : s ≠ 0 ∨ k ≠ 0) :
    0 < hurwitzLyap2 α β γ δ s k := by
  have hsq : hurwitzLyap2 α β γ δ s k =
      (α * δ - β * γ) * (s ^ 2 + k ^ 2) + (γ * s - α * k) ^ 2 + (δ * s - β * k) ^ 2 := by
    unfold hurwitzLyap2
    ring
  rw [hsq]
  have hsk : 0 < s ^ 2 + k ^ 2 := by
    rcases hne with hs | hk
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hk)
  nlinarith [sq_nonneg (γ * s - α * k), sq_nonneg (δ * s - β * k)]

/-- Application to Codex's exact transverse block `L_{ij}` for all `0 < τ ≤ 1/2`, `l1, l2 > 0`:
both `-(α + δ) > 0` and `α δ - β γ > 0` hold unconditionally! -/
theorem transverse_block_hurwitz {τ l1 l2 : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    let a := τ⁻¹ - 2
    let r := l1 / l2 + l2 / l1
    let α := (-4 : ℝ)
    let β := a * (l1⁻¹ + l2⁻¹)
    let γ := 2 * (l1 + l2)
    let δ := -(τ⁻¹ + a * r)
    α + δ < 0 ∧ 0 < α * δ - β * γ := by
  intro a r α β γ δ
  have ha : 0 ≤ a := by
    dsimp only [a]
    rw [sub_nonneg, le_inv_comm₀ (by positivity) hτ]
    linarith
  have hr : 2 ≤ r := by
    dsimp only [r]
    have h : l1 / l2 + l2 / l1 - 2 = (l1 - l2) ^ 2 / (l1 * l2) := by
      field_simp [hl1.ne', hl2.ne']
      ring
    have hnn : 0 ≤ (l1 - l2) ^ 2 / (l1 * l2) := by positivity
    linarith
  have htr : α + δ < 0 := by
    dsimp only [α, δ]
    have htau : 0 < τ⁻¹ := inv_pos.mpr hτ
    have har : 0 ≤ a * r := mul_nonneg ha (by linarith)
    linarith
  have hdet : α * δ - β * γ = 4 / τ + 2 * a * (r - 2) := by
    dsimp only [α, β, γ, δ, r]
    field_simp [hl1.ne', hl2.ne', hτ.ne']
    ring
  refine ⟨htr, ?_⟩
  rw [hdet]
  have h1 : 0 < 4 / τ := by positivity
  have h2 : 0 ≤ 2 * a * (r - 2) := mul_nonneg (by positivity) (by linarith)
  linarith

end HebbianGlobalBounds
