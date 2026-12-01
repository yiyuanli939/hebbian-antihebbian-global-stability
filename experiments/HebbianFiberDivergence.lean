import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fiber divergence in a diagonal output frame
For a fixed defect C, the root and velocity satisfy N² = RRᵀ − C and NV = RA.
The differentiated identities determine the trace of the full rectangular-matrix
linearization. Eigenvalues of N may repeat. -/

namespace HebbianFiberDivergence

open Matrix Finset
open scoped BigOperators
variable {k n : ℕ}
abbrev Rect (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ

/-- Sum the diagonal coefficients of an endomorphism of rectangular matrices. -/
theorem trace_entries (L : Rect k n →ₗ[ℝ] Rect k n) :
    LinearMap.trace ℝ _ L = ∑ i, ∑ a, L (single i a (1:ℝ)) i a := by
  classical
  let b := Matrix.stdBasis ℝ (Fin k) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (b.repr (L (b (i,a)))) (i,a) = _
  rw [show b (i,a) = single i a (1:ℝ) from Matrix.stdBasis_eq_single ℝ i a]
  rfl

/-- Inverting the diagonal Sylvester equation for a true perturbation of the
square-root matrix: this formula also covers multiple equal diagonal entries. -/
theorem sylvester_entry {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    {R H : Rect k n} {D : Rect k k}
    (h : diagonal ν * D + D * diagonal ν = H * Rᵀ + R * Hᵀ) (i j : Fin k) :
    D i j = ((H * Rᵀ) i j + (R * Hᵀ) i j) / (ν i + ν j) := by
  apply (eq_div_iff (add_pos (hν i) (hν j)).ne').2
  have he := congrArg (fun X : Rect k k => X i j) h
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal] at he
  linarith only [he]

/-- First variation of N in the coordinate direction H=e_{ia}, on its ith row. -/
theorem root_basis_entry {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    {F : Rect k n} {D : Rect k k} (i j : Fin k) (a : Fin n)
    (h : diagonal ν * D + D * diagonal ν =
      single i a (1:ℝ) * (diagonal ν * F)ᵀ + (diagonal ν * F) * (single i a (1:ℝ))ᵀ) :
    D i j = (ν j * F j a + (if i = j then ν i * F i a else 0)) / (ν i + ν j) := by
  rw [sylvester_entry hν h i j]
  congr 2
  · simp [mul_comm]
  · by_cases hij : i = j
    · subst j
      simp [Matrix.transpose_single, mul_single_apply_same, diagonal_mul]
    · rw [Matrix.transpose_single, if_neg hij]
      exact Matrix.mul_single_apply_of_ne 1 a i i j (Ne.symm hij) _

/-- Split the symmetric pair correction into the strict upper triangle. -/
theorem sum_offdiag (r : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, r i j - ∑ i, r i i =
    ∑ i, ∑ j, if i < j then r i j + r j i else 0 := by
  classical
  have split (i j : Fin k) : r i j =
      (if i < j then r i j else 0) + (if j < i then r i j else 0) +
        (if j = i then r i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne']
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne]
  have ht : ∑ i, ∑ j, r i j =
      (∑ i, ∑ j, if i < j then r i j else 0) +
      (∑ i, ∑ j, if j < i then r i j else 0) + ∑ i, r i i := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then r i j else 0) +
          (if j < i then r i j else 0) + (if j = i then r i j else 0)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [ht, add_sub_cancel_right, Finset.sum_comm (f := fun i j => if j < i then r i j else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)


/-- A single diagonal coefficient of the full velocity Jacobian. No symmetry
of the individual coordinate variation is imposed. -/
theorem velocity_basis_entry {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    {F V : Rect k n} {A : Rect n n} {D : Rect k k} {Z : Rect k n}
    (i : Fin k) (a : Fin n)
    (hD : diagonal ν * D + D * diagonal ν =
      single i a (1:ℝ) * (diagonal ν * F)ᵀ + (diagonal ν * F) * (single i a (1:ℝ))ᵀ)
    (hZ : diagonal ν * Z + D * V = single i a (1:ℝ) * A) :
    Z i a = (A a a - ∑ j, V j a * F j a) / ν i +
      ∑ j, (if i = j then 0 else 1 / (ν i + ν j)) * (V j a * F j a) := by
  have he := congrArg (fun X : Rect k n => X i a) hZ
  simp only [Matrix.add_apply, diagonal_mul, Matrix.mul_apply (M := D), single_mul_apply_same,
    one_mul] at he
  have hc (j : Fin k) : D i j * V j a = V j a * F j a -
      ν i * ((if i = j then 0 else 1 / (ν i + ν j)) * (V j a * F j a)) := by
    rw [root_basis_entry hν i j a hD]
    by_cases h : i = j
    · subst j
      simp only [ite_true, zero_mul, mul_zero, sub_zero]
      field_simp [(hν i).ne', (add_pos (hν i) (hν i)).ne']
    · simp only [h, if_false, add_zero]
      field_simp [(add_pos (hν i) (hν j)).ne']
      ring
  simp_rw [hc, sum_sub_distrib, ← mul_sum] at he
  apply sub_eq_iff_eq_add.mp
  apply (eq_div_iff (hν i).ne').2
  linarith only [he]

/-- Trace of the matrix linearization determined by the two differentiated
matrix identities in an eigenbasis of the positive square root. -/
theorem fiber_trace {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    (F : Rect k n) (A : Rect n n)
    (L : Rect k n →ₗ[ℝ] Rect k n) (D : Rect k n → Rect k k)
    (hroot : ∀ H, diagonal ν * D H + D H * diagonal ν =
      H * (diagonal ν * F)ᵀ + (diagonal ν * F) * Hᵀ)
    (hvel : ∀ H, diagonal ν * L H + D H * (F*A) = H*A) :
    LinearMap.trace ℝ _ L =
      (∑ i, (ν i)⁻¹) * (A.trace - (F * A * Fᵀ).trace) +
      ∑ i, ∑ j, if i < j then
        ((F*A*Fᵀ) i i + (F*A*Fᵀ) j j) / (ν i + ν j) else 0 := by
  let w := fun (j : Fin k) (a : Fin n) => (F*A) j a * F j a
  let q := fun j => (F*A*Fᵀ) j j
  let c := fun i j => if i = j then 0 else 1 / (ν i + ν j)
  have hq (j) : (∑ a, w j a) = q j := rfl
  have row (i : Fin k) : (∑ a, L (single i a 1) i a) =
      (ν i)⁻¹ * (A.trace - ∑ j, q j) + ∑ j, c i j * q j := by
    calc
      _ = ∑ a, ((A a a - ∑ j, w j a) / ν i + ∑ j, c i j * w j a) :=
        sum_congr rfl fun a _ => velocity_basis_entry hν i a (hroot _) (hvel _)
      _ = _ := by
        rw [sum_add_distrib, ← sum_div, sum_sub_distrib,
          sum_comm (f := fun a j => w j a), sum_comm (f := fun a j => c i j * w j a)]
        simp_rw [← mul_sum, hq]
        rw [div_eq_mul_inv, mul_comm _ (ν i)⁻¹]
        rfl
  rw [trace_entries, show (∑ i, ∑ a, L (single i a 1) i a) = _ from
    Finset.sum_congr rfl (fun i _ => row i), sum_add_distrib, ← sum_mul]
  congr 1
  have h := sum_offdiag (fun i j => c i j * q j)
  simp only [c, if_pos rfl, zero_mul, sum_const_zero, sub_zero] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [hij, if_true, hij.ne, hij.ne', if_false, q]
    rw [add_comm (ν j) (ν i)]
    ring
  · simp [hij]


/-- For positive semidefinite A all the upper-triangle corrections are
nonnegative, including when entries of the root diagonal coincide. -/
theorem fiber_trace_lower {ν : Fin k → ℝ} (hν : ∀ i, 0 < ν i)
    (F : Rect k n) {A : Rect n n} (hA : A.PosSemidef)
    (L : Rect k n →ₗ[ℝ] Rect k n) (D : Rect k n → Rect k k)
    (hroot : ∀ H, diagonal ν * D H + D H * diagonal ν =
      H * (diagonal ν * F)ᵀ + (diagonal ν * F) * Hᵀ)
    (hvel : ∀ H, diagonal ν * L H + D H * (F*A) = H*A) :
    (∑ i, (ν i)⁻¹) * (A.trace - (F * A * Fᵀ).trace) ≤ LinearMap.trace ℝ _ L := by
  rw [fiber_trace hν F A L D hroot hvel]
  apply le_add_of_nonneg_right
  have hQ : (F*A*Fᵀ).PosSemidef := by simpa using hA.mul_mul_conjTranspose_same F
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs
  · exact div_nonneg (add_nonneg hQ.diag_nonneg hQ.diag_nonneg) (add_pos (hν i) (hν j)).le
  · exact le_rfl

open scoped Matrix.Norms.Elementwise Topology

private theorem prod_entry_deriv {a b c : ℕ} {U : ℝ → Rect a b} {V : ℝ → Rect b c}
    {U' : Rect a b} {V' : Rect b c} {t : ℝ}
    (hU : ∀ i j, HasDerivAt (fun s => U s i j) (U' i j) t)
    (hV : ∀ i j, HasDerivAt (fun s => V s i j) (V' i j) t)
    (i : Fin a) (j : Fin c) :
    HasDerivAt (fun s => (U s * V s) i j) ((U' * V t + U t * V') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro l _
  exact (hU i l).mul (hV l j)

/-- Differentiate the fixed-defect equation and the velocity equation on an
open neighborhood. This yields the Sylvester and matrix-product identities for
the actual Fréchet derivatives in every matrix direction. -/
theorem differentiated_fiber {N : Rect k n → Rect k k} {V : Rect k n → Rect k n}
    {dN : Rect k n →L[ℝ] Rect k k} {dV : Rect k n →L[ℝ] Rect k n}
    {R : Rect k n} {C : Rect k k} {A : Rect n n}
    (hN : HasFDerivAt N dN R) (hV : HasFDerivAt V dV R)
    (hn : ∀ᶠ X in 𝓝 R, N X * N X = X * Xᵀ - C)
    (hv : ∀ᶠ X in 𝓝 R, N X * V X = X*A) (H : Rect k n) :
    (N R * dN H + dN H * N R = H * Rᵀ + R * Hᵀ) ∧
    (N R * dV H + dN H * V R = H * A) := by
  let γ := fun t : ℝ => R + t • H
  have hγ : HasDerivAt γ H 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    change HasDerivAt (fun t : ℝ => R i j + t * H i j) (H i j) 0
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add (R i j))
  have hγ0 : γ 0 = R := by simp [γ]
  have hn' := hN.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hv' := hV.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have γe (i j) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hγ i) j
  have Ne (i j) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hn' i) j
  have Ve (i j) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hv' i) j
  have hlim : Filter.Tendsto γ (𝓝 0) (𝓝 R) := hγ0 ▸ hγ.continuousAt.tendsto
  constructor
  · ext i j
    have lhs := prod_entry_deriv (U := N ∘ γ) (V := N ∘ γ) Ne Ne i j
    have rhs := (prod_entry_deriv (U := γ) (V := fun t => (γ t)ᵀ) (V' := Hᵀ) γe
      (fun a b => γe b a) i j).sub_const (C i j)
    have heq := lhs.unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [hlim.eventually hn] with t ht using congrArg (fun Z : Rect k k => Z i j) ht))
    simp only [Function.comp_apply, hγ0, add_comm (N R * dN H)] at heq ⊢
    convert heq using 1
    rfl
  · ext i j
    have lhs := prod_entry_deriv (U := N ∘ γ) (V := V ∘ γ) Ne Ve i j
    have rhs := prod_entry_deriv (U := γ) (V := fun _ => A) (V' := 0) γe
      (fun a b => hasDerivAt_const 0 (A a b)) i j
    have heq := lhs.unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [hlim.eventually hv] with t ht using congrArg (fun Z : Rect k n => Z i j) ht))
    simp only [Function.comp_apply, hγ0, Matrix.mul_zero, add_zero, add_comm (N R * dV H)] at heq ⊢
    convert heq using 1
    rfl


/-- The ordinary divergence is the trace of the actual Fréchet derivative at R.
The hypotheses describe a differentiable local branch of the square root and
of the fiber velocity; no differentiated Sylvester identities are assumed. -/
theorem fiber_divergence_of_differentiableAt
    {N : Rect k n → Rect k k} {V : Rect k n → Rect k n}
    {F R : Rect k n} {A : Rect n n} {C : Rect k k} {ν : Fin k → ℝ}
    (hν : ∀ i, 0 < ν i) (hR : R = diagonal ν * F)
    (hdiag : N R = diagonal ν) (hval : V R = F*A)
    (hN : DifferentiableAt ℝ N R) (hV : DifferentiableAt ℝ V R)
    (hn : ∀ᶠ X in 𝓝 R, N X * N X = X * Xᵀ - C)
    (hv : ∀ᶠ X in 𝓝 R, N X * V X = X*A) :
    LinearMap.trace ℝ _ (fderiv ℝ V R).toLinearMap =
      (∑ i, (ν i)⁻¹) * (A.trace - (F*A*Fᵀ).trace) +
      ∑ i, ∑ j, if i < j then
        ((F*A*Fᵀ) i i + (F*A*Fᵀ) j j) / (ν i + ν j) else 0 := by
  subst R
  have hd := differentiated_fiber hN.hasFDerivAt hV.hasFDerivAt hn hv
  apply fiber_trace hν F A _ (fderiv ℝ N _)
  · intro H
    simpa only [hdiag] using (hd H).1
  · intro H
    simpa only [hdiag, hval, ContinuousLinearMap.coe_coe] using (hd H).2

end HebbianFiberDivergence
