import Mathlib

/-! An indefinite Lyapunov form for an arbitrary real positive eigenvalue.
The shift is chosen outside the spectrum of the operator on bilinear forms. -/

namespace HebbianLyapunovForm

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

private def drift (L : E →L[ℝ] E) : Module.End ℝ (Form E) where
  toFun B := B.comp L.toLinearMap + (B.flip.comp L.toLinearMap).flip
  map_add' B C := by
    ext x y
    change (B (L x) y + C (L x) y) + (B x (L y) + C x (L y)) =
      (B (L x) y + B x (L y)) + (C (L x) y + C x (L y))
    ring
  map_smul' a B := by
    ext x y
    change a * B (L x) y + a * B x (L y) = a * (B (L x) y + B x (L y))
    ring

private noncomputable def continuousForm (B : Form E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun a x => by ext z; simp }

private noncomputable def euclideanForm : Form E :=
  LinearMap.mk₂ ℝ (fun x y : E => ⟪toEuclidean x, toEuclidean y⟫)
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right])
    (by intros; simp [real_inner_smul_right])

private theorem euclidean_coercive : ∃ c : ℝ, 0 < c ∧ ∀ x : E,
    c * ‖x‖ ^ 2 ≤ euclideanForm x x := by
  let K := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K ^ 2, by positivity, fun x => ?_⟩
  change 1 / K ^ 2 * ‖x‖ ^ 2 ≤ ⟪toEuclidean x, toEuclidean x⟫
  rw [real_inner_self_eq_norm_sq, one_div, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hK)]
  have hb := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm (toEuclidean x)
  change ‖(toEuclidean (E := E)).symm (toEuclidean x)‖ ≤ _ at hb
  rw [ContinuousLinearEquiv.symm_apply_apply] at hb
  have h : ‖x‖ ≤ ‖toEuclidean x‖ * K := by
    dsimp [K]
    nlinarith [norm_nonneg (toEuclidean x)]
  simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg x) (by positivity)).2 h

private theorem solve_shift {Q : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (G : Module.End ℝ Q) (P : Q) {upper : ℝ} (hupper : 0 < upper) :
    ∃ r ∈ Set.Ioo 0 upper, ∃ D, r • D - G D = -P := by
  obtain ⟨r, hr, hres⟩ := (Set.Ioo_infinite hupper).exists_notMem_finite
    (Module.End.finite_spectrum G)
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hres
  let D : Q := (↑u⁻¹ : Module.End ℝ Q) (-P)
  refine ⟨r, hr, D, ?_⟩
  change (algebraMap ℝ (Module.End ℝ Q) r - G) D = -P
  rw [← hu]
  change ((↑u : Module.End ℝ Q) * ↑u⁻¹) (-P) = -P
  rw [Units.mul_inv]
  rfl

/-- Every positive real eigenmode admits a continuous bilinear Lyapunov form whose
drift dominates a positive multiple of the squared *original* norm. -/
theorem exists_certificate (L : E →L[ℝ] E) (e : E) {γ : ℝ}
    (hγ : 0 < γ) (he : e ≠ 0) (hLe : L e = γ • e) :
    ∃ (r c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ), 0 < r ∧ 0 < c ∧ 0 < B e e ∧
      ∀ x, r * B x x + c * ‖x‖ ^ 2 ≤ B (L x) x + B x (L x) := by
  classical
  let P : Form E := euclideanForm
  obtain ⟨r, ⟨hr, hrγ⟩, D, sol⟩ := solve_shift (Q := Form E) (drift L) P
    (show 0 < 2*γ by positivity)
  have eqn (x y : E) : D (L x) y + D x (L y) = r * D x y + P x y := by
    have h := congrArg (fun C : Form E => C x y) sol
    change r * D x y - (D (L x) y + D x (L y)) = -(P x y) at h
    linarith
  obtain ⟨c, hc, hP⟩ := euclidean_coercive (E := E)
  have hPe : 0 < P e e := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr he))).trans_le (hP e)
  have heq := eqn e e
  rw [hLe] at heq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at heq
  refine ⟨r, c, continuousForm D, hr, hc, ?_, fun x => ?_⟩
  · change 0 < D e e
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrγ.le) hneg]
  · change r * D x x + c * ‖x‖ ^ 2 ≤ D (L x) x + D x (L x)
    rw [eqn]
    exact add_le_add_right (hP x) _

#print axioms exists_certificate

end HebbianLyapunovForm
