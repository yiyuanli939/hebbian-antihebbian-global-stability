import ClaudeHebbianBridges
import HebbianQuadraticTrapping
import HebbianTranslateNull
import HebbianNonprincipalSaddle

/-!
# Saddle avoidance for the Hebbian/anti-Hebbian dynamics

This module proves `ClaudeHebbianBridges.SaddleAvoidanceSpan` and
`ClaudeHebbianEndgame.SaddleAvoidance`. At every non-principal positive definite
equilibrium, `HebbianNonprincipalSaddle.nonprincipal_packed_jacobian` supplies a single
strictly positive real eigenmode of the physical Jacobian in the official upper-triangular
coordinates. Solving a shifted Sylvester equation on bilinear forms yields a continuous
indefinite quadratic Lyapunov certificate; `HebbianQuadraticTrapping.local_pair_nonpos`
and `HebbianTranslateNull.null_of_pairwise_nonpos` turn this into a null forward-trapped
neighborhood, and `HebbianPhysicalPullback.null_local_traps_exclude_limits` pulls all
such local traps back to a single null set of initial conditions.
-/

namespace HebbianSaddleAvoidance

open Matrix Set Filter MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology RealInnerProductSpace

section LyapunovCertificate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev BilinForm (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

private def driftOp (L : E →L[ℝ] E) : Module.End ℝ (BilinForm E) where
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

private noncomputable def toContinuousBilin (B : BilinForm E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun a x => by ext z; simp }

private noncomputable def euclideanBilin : BilinForm E :=
  LinearMap.mk₂ ℝ (fun x y : E => ⟪toEuclidean x, toEuclidean y⟫)
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right])
    (by intros; simp [real_inner_smul_right])

private theorem euclideanBilin_coercive :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ euclideanBilin x x := by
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

private theorem exists_lyapunov_certificate (L : E →L[ℝ] E) (e : E) {γ : ℝ}
    (hγ : 0 < γ) (he : e ≠ 0) (hLe : L e = γ • e) :
    ∃ (r c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ), 0 < r ∧ 0 < c ∧ 0 < B e e ∧
      ∀ x, r * B x x + c * ‖x‖ ^ 2 ≤ B (L x) x + B x (L x) := by
  classical
  let P : BilinForm E := euclideanBilin
  obtain ⟨r, ⟨hr, hrγ⟩, D, sol⟩ := solve_shift (Q := BilinForm E) (driftOp L) P
    (show 0 < 2 * γ by positivity)
  have eqn (x y : E) : D (L x) y + D x (L y) = r * D x y + P x y := by
    have h := congrArg (fun C : BilinForm E => C x y) sol
    change r * D x y - (D (L x) y + D x (L y)) = -(P x y) at h
    linarith
  obtain ⟨c, hc, hP⟩ := euclideanBilin_coercive (E := E)
  have hPe : 0 < P e e := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr he))).trans_le (hP e)
  have heq := eqn e e
  rw [hLe] at heq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at heq
  refine ⟨r, c, toContinuousBilin D, hr, hc, ?_, fun x => ?_⟩
  · change 0 < D e e
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrγ.le) hneg]
  · change r * D x x + c * ‖x‖ ^ 2 ≤ D (L x) x + D x (L x)
    rw [eqn]
    exact add_le_add_right (hP x) _

end LyapunovCertificate

private theorem symOf_upper {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y.IsHermitian) :
    symOf (HebbianPhysicalPullback.upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf, HebbianPhysicalPullback.upper, hij]
  · simpa [symOf, HebbianPhysicalPullback.upper, hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hY).eq i) j

private theorem upper_symOf {k : ℕ} (y : UT k → ℝ) :
    HebbianPhysicalPullback.upper (symOf y) = y := by
  funext e
  simp [HebbianPhysicalPullback.upper, symOf, e.2]

private theorem hasStrictFDerivAt_packed_field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : HebbianPhysicalPullback.State k n} (hM : (symOf p.2).PosDef) :
    HasStrictFDerivAt (HebbianPhysicalPullback.field τ A)
      (fderiv ℝ (HebbianPhysicalPullback.field τ A) p) p := by
  have hcomp : HebbianPhysicalPullback.field (k := k) τ A =
      HebbianNonprincipalSaddle.pack (k := k) ∘
        (HebbianPhysicalPath.field (k := k) τ A ∘ HebbianNonprincipalSaddle.unpack (k := k)) := rfl
  have hcd : ContDiffAt ℝ 1 (HebbianPhysicalPullback.field τ A) p := by
    rw [hcomp]
    have h1 : ContDiffAt ℝ 1 (HebbianPhysicalPath.field (k := k) τ A)
        (HebbianNonprincipalSaddle.unpack p) :=
      HebbianUnstableMode.field_contDiffAt τ A 1 (z := HebbianNonprincipalSaddle.unpack p) hM
    exact (HebbianNonprincipalSaddle.pack (k := k)).contDiff.contDiffAt.comp p
      (h1.comp p (HebbianNonprincipalSaddle.unpack (k := k)).contDiff.contDiffAt)
  exact hcd.hasStrictFDerivAt (by norm_num)

private theorem local_trap_of_nonprincipal {k n : ℕ} {τ c : ℝ} (hτ : τ ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    {p : HebbianPhysicalPullback.State k n}
    (hM : (symOf p.2).PosDef)
    (eW : rhsW A (Matrix.of p.1) (symOf p.2) = 0)
    (eM : rhsM τ A (Matrix.of p.1) (symOf p.2) = 0)
    (hwrong : Submodule.span ℝ (Set.range fun i => ((symOf p.2)⁻¹ * Matrix.of p.1) i) ≠
      topSpace A c) :
    ∃ S : Set (HebbianPhysicalPullback.State k n),
      IsOpen S ∧ p ∈ S ∧ volume (HebbianPhysicalPullback.trappedStates τ A S) = 0 := by
  have hp_eq : (Matrix.of.symm (Matrix.of p.1), HebbianPhysicalPullback.upper (symOf p.2)) = p :=
    Prod.ext rfl (upper_symOf p.2)
  obtain ⟨d, γ, hd0, _, hγ, heig⟩ :=
    HebbianNonprincipalSaddle.nonprincipal_packed_jacobian hτ hA hM eW eM hk hwrong
  rw [hp_eq] at heig
  let L := fderiv ℝ (HebbianPhysicalPullback.field τ A) p
  have hd : HasStrictFDerivAt (HebbianPhysicalPullback.field τ A) L p :=
    hasStrictFDerivAt_packed_field τ A hM
  obtain ⟨r, c₀, B, hr, hc₀, hBdd, hL⟩ := exists_lyapunov_certificate L d hγ hd0 heig
  obtain ⟨R, hR, hpair⟩ := HebbianQuadraticTrapping.local_pair_nonpos B hd hr hc₀ hL
  have hV : Measure.IsAddHaarMeasure (volume : Measure (HebbianPhysicalPullback.State k n)) :=
    HebbianPhysicalPullback.official_volume_haar
  refine ⟨Metric.ball p R, Metric.isOpen_ball, Metric.mem_ball_self hR, ?_⟩
  have hq : Continuous (fun z : HebbianPhysicalPullback.State k n => B z z) :=
    (B.continuous.clm_apply continuous_id)
  have hpos : ∀ t : ℝ, t ≠ 0 → 0 < B (t • d) (t • d) := by
    intro t ht
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr ht) hBdd
  exact HebbianTranslateNull.null_of_pairwise_nonpos
    (volume : Measure (HebbianPhysicalPullback.State k n))
    (fun z => B z z) hq d hpos hpair

/-- Part III in row-span form (`ClaudeHebbianBridges.SaddleAvoidanceSpan`): outside a
Lebesgue-null set of initial conditions in the official coordinates, every positive definite
limit has filter row span equal to `topSpace A c`. -/
theorem saddle_avoidance_span : ClaudeHebbianBridges.SaddleAvoidanceSpan := by
  intro n k _hk1 _hkn A hA c hc τ hτ _hhalf
  let P : Set (HebbianPhysicalPullback.State k n) :=
    {p | (symOf p.2).PosDef ∧
      rhsW A (Matrix.of p.1) (symOf p.2) = 0 ∧
      rhsM τ A (Matrix.of p.1) (symOf p.2) = 0 ∧
      Submodule.span ℝ (Set.range fun i => ((symOf p.2)⁻¹ * Matrix.of p.1) i) ≠ topSpace A c}
  have hP : ∀ p ∈ P, ∃ S : Set (HebbianPhysicalPullback.State k n),
      IsOpen S ∧ p ∈ S ∧ volume (HebbianPhysicalPullback.trappedStates τ A S) = 0 := by
    intro p ⟨hM, eW, eM, hwrong⟩
    exact local_trap_of_nonprincipal hτ.ne' hA hc hM eW eM hwrong
  obtain ⟨Z, hZ, havoid⟩ := HebbianPhysicalPullback.null_local_traps_exclude_limits τ A P hP
  refine ⟨Z, hZ, ?_⟩
  intro W₀ u hu _hpd0 W M sol hW0 hM0 Wst Mst hlim hMst
  by_contra hwrong
  obtain ⟨eW, eM⟩ := ClaudeHebbianEndgame.limit_is_equilibrium sol hlim hMst
  let p : HebbianPhysicalPullback.State k n :=
    (Wst, HebbianPhysicalPullback.upper (Matrix.of Mst))
  have hpM : symOf p.2 = Matrix.of Mst := symOf_upper hMst.isHermitian
  have hp_mem : p ∈ P := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa only [p, hpM] using ‹_›
  have hlim_p : Tendsto (HebbianPhysicalPullback.state W M) atTop (𝓝 p) := by
    have heq : HebbianPhysicalPullback.state W M =
        fun t => HebbianNonprincipalSaddle.pack (W t, M t) := rfl
    rw [heq]
    exact (HebbianNonprincipalSaddle.pack.continuous.tendsto (Wst, Mst)).comp hlim
  exact havoid (W₀, u) hu W M sol hW0 hM0 p hp_mem hlim_p

/-- Part III of the manuscript (`ClaudeHebbianEndgame.SaddleAvoidance`): outside a
Lebesgue-null set of initial conditions in the official coordinates, no global solution
can converge to a positive definite limit whose feedback spectrum touches `(-∞, c]`. -/
theorem saddle_avoidance : ClaudeHebbianEndgame.SaddleAvoidance :=
  ClaudeHebbianBridges.saddleAvoidance_of_span saddle_avoidance_span

end HebbianSaddleAvoidance
