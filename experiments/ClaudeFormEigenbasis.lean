import Mathlib

/-!
# Real eigenbases from a positive definite form (Claude, 2026-12-01)

A linear map on a finite-dimensional real space that is self-adjoint for SOME symmetric positive
definite bilinear form has a basis of eigenvectors with real eigenvalues. No inner product or
norm on the space is assumed, so the statement applies to the official coordinate product, whose
own norm is the sup norm.

Intended use (`ClaudeGradientStructure.md`): for `0 < τ < 1/2` the Hebbian field is the gradient
of the quartic energy for an explicit metric, so its Jacobian `J` at an equilibrium `p` is
self-adjoint for the positive definite form `B_p`. `exists_real_eigenbasis` then supplies exactly
the data `(B, r, hJ)` that `HebbianDiagonalSaddle.local_trap_of_real_eigenbasis` asks for, and
`exists_pos_eigenvalue` turns one unstable eigenvector, such as the one produced by
`HebbianNonprincipalSaddle.nonprincipal_packed_jacobian`, into the required index `i` with
`0 < r i`.

Note (15:20): `HebbianUnstableNull.trapped_ball_null` needs only one positive eigenvalue, so the
formal saddle argument does not use this file. It remains a general tool.
-/

namespace ClaudeFormEigenbasis

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear map that is self-adjoint for a symmetric positive definite bilinear form has a basis
of eigenvectors with real eigenvalues. -/
theorem exists_real_eigenbasis [FiniteDimensional ℝ E] (J : E →ₗ[ℝ] E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hJ : ∀ x y, B (J x) y = B x (J y)) :
    ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (r : Fin (finrank ℝ E) → ℝ),
      ∀ i, J (b i) = r i • b i := by
  let cd : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hsymm y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hpos x h).ne' hx }
  let _ : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ cd
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore cd.toCore
  have hsym : J.IsSymmetric := fun x y => hJ x y
  refine ⟨(hsym.eigenvectorBasis rfl).toBasis, hsym.eigenvalues rfl, fun i => ?_⟩
  simp

/-- If a linear map is diagonal in a basis and has an eigenvector with positive eigenvalue, then
one of the diagonal entries is positive. -/
theorem exists_pos_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] (J : E →ₗ[ℝ] E)
    (b : Basis ι ℝ E) (r : ι → ℝ) (hb : ∀ i, J (b i) = r i • b i)
    {d : E} {ρ : ℝ} (hd : d ≠ 0) (hρ : 0 < ρ) (hJd : J d = ρ • d) : ∃ i, 0 < r i := by
  have hcoord : ∀ i, b.repr (J d) i = r i * b.repr d i := by
    intro i
    have hmaps : (b.coord i).comp J = r i • b.coord i := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Basis.coord_apply, hb, map_smul,
        Basis.repr_self, smul_eq_mul]
      by_cases h : j = i
      · subst h; rfl
      · simp [h]
    simpa [Basis.coord_apply] using LinearMap.congr_fun hmaps d
  obtain ⟨i, hi⟩ : ∃ i, b.repr d i ≠ 0 := by
    by_contra h
    apply hd
    apply b.repr.injective
    ext i
    simpa using not_not.mp (not_exists.mp h i)
  refine ⟨i, ?_⟩
  have h1 := hcoord i
  rw [hJd, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : (ρ - r i) * b.repr d i = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · exact absurd h hi

/-- Both statements together: self-adjointness for a positive definite form and one unstable
eigenvector give a real eigenbasis with a positive entry. -/
theorem exists_real_eigenbasis_with_pos [FiniteDimensional ℝ E] (J : E →ₗ[ℝ] E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hJ : ∀ x y, B (J x) y = B x (J y))
    {d : E} {ρ : ℝ} (hd : d ≠ 0) (hρ : 0 < ρ) (hJd : J d = ρ • d) :
    ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (r : Fin (finrank ℝ E) → ℝ),
      (∀ i, J (b i) = r i • b i) ∧ ∃ i, 0 < r i := by
  obtain ⟨b, r, hb⟩ := exists_real_eigenbasis J B hsymm hpos hJ
  exact ⟨b, r, hb, exists_pos_eigenvalue J b r hb hd hρ hJd⟩

#print axioms exists_real_eigenbasis
#print axioms exists_pos_eigenvalue
#print axioms exists_real_eigenbasis_with_pos

end ClaudeFormEigenbasis
