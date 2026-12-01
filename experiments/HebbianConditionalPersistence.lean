import HebbianPhysicalWindow
import HebbianConditionalCoordinates
import HebbianConditionalArea
import HebbianConditionalHeld
import HebbianEigenvolumePersistence
import ClaudeHebbianEndgame

/-! Conditional area in the original coordinates, assembled over the finite physical
windows. The sole trajectory growth input quantifies over independently chosen lifts. -/
namespace HebbianConditionalPersistence

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
open HebbianPhysicalPullback (State state field upper)
open HebbianEndpointSecant (Mat)
open HebbianPhysicalTimeDerivative (coeff)
open HebbianConditionalCoordinates (EndState weightMatrix holdFeedback)
open ClaudeHebbianEndgame (HasFloor)
open OMA.S_aist_hebbian_antihebbian_global_stability (IsSolution symOf)

variable {k n : ℕ} {τ : ℝ} {A : Mat n n}

/-- Each finite time window may select its own variational solution. -/
def Gain (τ : ℝ) (A : Mat n n) : Prop :=
  ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ), IsSolution τ A W M →
    ¬ HasFloor M → ∀ J : ℕ → ℝ → EndState k n,
      (∀ m, J m 0 = ContinuousLinearMap.id ℝ _ ∧ ∀ t ∈ Icc 0 (m:ℝ),
        HasDerivWithinAt (J m) ((coeff τ A (state W M t) (state W M t)).comp (J m t)) (Icc 0 (m:ℝ)) t) →
      Tendsto (fun m : ℕ => |(weightMatrix (J m (m:ℝ))).det|) atTop atTop

private def BadPatch (τ : ℝ) (A : Mat n n) (R : ℝ≥0) (ε : ℝ) : Set (State k n) :=
  {x | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution τ A W M ∧ state W M 0 = x ∧ ¬ HasFloor M ∧
    (∀ t, 0 ≤ t → ‖state W M t‖ ≤ R) ∧
    ∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)}

private def SliceInjective (τ : ℝ) (A : Mat n n) : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ (K : Set (State k n)) (φ : State k n → ℝ → State k n),
    (∀ x ∈ K, φ x 0 = x) → (∀ x ∈ K, ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef) →
    (∀ x ∈ K, ∀ t ∈ Icc 0 T, HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) →
    InjOn (fun x => ((φ x T).1,x.2)) K

private theorem bad_patch_null (hτ : 0 < τ) (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ≥0) (gain : Gain (k:=k) τ A) (hinj : SliceInjective (k:=k) τ A) :
    volume (BadPatch (k:=k) τ A R ε) = 0 := by
  classical
  let _ := HebbianPhysicalPullback.official_volume_haar (k:=k) (n:=n)
  have hw (m : ℕ) := HebbianPhysicalWindow.window (k:=k) hτ hA (Nat.cast_nonneg (α:=ℝ) m) hε R
  choose φ hcomp hjoint hpath hmatch using hw
  let K (m : ℕ) := HebbianPhysicalWindow.staying (φ m) R
    (HebbianEndpointTube.tube (k:=k) (n:=n) R (Real.exp (-(m:ℝ)/τ)*ε)) (m:ℝ)
  have hJex (m : ℕ) (x : State k n) : ∃ J : ℝ → EndState k n,
      x ∈ K m → J 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc 0 (m:ℝ), HasDerivWithinAt J ((coeff τ A (φ m x t) (φ m x t)).comp (J t)) (Icc 0 (m:ℝ)) t) ∧
      HasFDerivWithinAt (fun y => φ m y (m:ℝ)) (J (m:ℝ)) (K m) x := by
    by_cases hx : x ∈ K m
    · obtain ⟨J,h⟩ := HebbianPhysicalTimeDerivative.actual_derivative τ A (Nat.cast_nonneg m)
        (hjoint m) (fun x hx => (hpath m x hx).1)
        (fun x hx t ht => ((hpath m x hx).2 t ht).2.2)
        (fun x hx t ht => ((hpath m x hx).2 t ht).1.isUnit) hx
      exact ⟨J,fun _ => h⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose J hJ using hJex
  let F (m : ℕ) (x : State k n) : State k n := ((φ m x (m:ℝ)).1,x.2)
  apply HebbianConditionalArea.bounded_image_null volume (S:=K) (D:=closedBall 0 (R:ℝ))
    (F:=F) (J:=fun m x => holdFeedback (J m x (m:ℝ)))
    (fun m => (hcomp m).measurableSet) (isCompact_closedBall _ _).measure_lt_top.ne
  · exact fun m x hx => HebbianConditionalCoordinates.held_derivative (hJ m x hx).2.2
  · exact fun m => hinj m (Nat.cast_nonneg m) (K m) (φ m) (fun x hx => (hpath m x hx).1)
      (fun x hx t ht => ((hpath m x hx).2 t ht).1) (fun x hx t ht => ((hpath m x hx).2 t ht).2.2)
  · rintro m y ⟨x,hx,rfl⟩
    have hterm := ((hpath m x hx).2 (m:ℝ) ⟨Nat.cast_nonneg m,le_rfl⟩).2.1
    have hinit : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    change dist (F m x) 0 ≤ R
    rw [dist_zero_right,Prod.norm_def]
    exact max_le ((le_max_left _ _).trans hterm) ((le_max_right _ _).trans hinit)
  · rintro x ⟨W,M,sol,hx,hfail,hsize,hfloor⟩
    subst x
    have hm (m : ℕ) := hmatch m W M sol (fun t ht => hsize t ht.1) hfloor
    refine ⟨Eventually.of_forall fun m => (hm m).1,?_⟩
    simp only [HebbianConditionalCoordinates.held_det]
    apply gain W M sol hfail (fun m => J m (state W M 0))
    intro m
    have h := hJ m (state W M 0) (hm m).1
    refine ⟨h.1,fun t ht => ?_⟩
    rw [(hm m).2 ht]
    exact h.2.1 t ht

private theorem entry_bound {p q : ℕ} (X : Mat p q) {C : ℝ} (h : (X*Xᵀ).trace ≤ C) (i j) :
    |X i j| ≤ 1+C := by
  have hrow : ∑ l, X i l * X i l ≤ ∑ r, ∑ l, X r l * X r l :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (X r l)) (Finset.mem_univ i)
  have he : X i j * X i j ≤ ∑ l, X i l * X i l :=
    Finset.single_le_sum (fun l _ => mul_self_nonneg (X i l)) (Finset.mem_univ j)
  have hh : X i j * X i j ≤ C := by
    exact (he.trans hrow).trans (by simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply] using h)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (X i j-1),sq_nonneg (X i j+1)]

private def radius (r : ℕ) : ℝ≥0 := (r:ℝ≥0)+1

private theorem cover {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef) (sol : IsSolution τ A W M)
    (hf : ¬ HasFloor M) : ∃ r : ℕ, state W M 0 ∈ BadPatch τ A (radius r) ((radius r : ℝ)⁻¹) := by
  obtain ⟨C,hC,hs⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  obtain ⟨ε,hε,hfloor⟩ := HebbianEigenvolumePersistence.exists_positive_floor (sol 0 le_rfl).1
  obtain ⟨r,hr⟩ := exists_nat_gt (max (1+C) ε⁻¹)
  have hR : 0 < (radius r : ℝ) := by simp [radius]; positivity
  have hr' : (r:ℝ) ≤ radius r := by simp [radius]
  have hcR : 1+C ≤ (radius r : ℝ) := (le_max_left _ _).trans (hr.le.trans hr')
  have heR : (radius r : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hR hε).mpr
    ((le_max_right _ _).trans (hr.le.trans hr'))
  refine ⟨r,W,M,sol,rfl,hf,?_,?_⟩
  · intro t ht
    have hm := (hs t ht).2
    have hTr := (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq
    have hm' : (Matrix.of (M t)*(Matrix.of (M t))ᵀ).trace ≤ C := by rwa [hTr]
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => (pi_norm_le_iff_of_nonneg hR.le).mpr fun j => ?_)
      ((pi_norm_le_iff_of_nonneg hR.le).mpr fun ij => ?_)
    · exact (entry_bound _ (hs t ht).1 i j).trans hcR
    · exact (entry_bound _ hm' ij.1.1 ij.1.2).trans hcR
  · exact fun v => (mul_le_mul_of_nonneg_right heR (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).trans (hfloor v)

private theorem persistence_of_parts (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (gain : Gain (k:=k) τ A) (hinj : SliceInjective (k:=k) τ A) :
    ∃ Z : Set (State k n), volume Z = 0 ∧
      ∀ W₀ u, (W₀,u) ∉ Z → (symOf u).PosDef →
      ∀ W M, IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u → HasFloor M := by
  let Z := ⋃ r : ℕ, BadPatch (k:=k) τ A (radius r) ((radius r : ℝ)⁻¹)
  have hz : volume Z = 0 := measure_iUnion_null fun r => bad_patch_null hτ hA
    (by unfold radius; positivity) _ gain hinj
  refine ⟨Z,hz,?_⟩
  intro W₀ u hx _ W M sol hW hM
  by_contra hfail
  obtain ⟨r,hr⟩ := cover hτ hhalf hA sol hfail
  have hinit : state W M 0 = (W₀,u) := by
    apply Prod.ext hW
    change upper (Matrix.of (M 0)) = u
    rw [hM]
    funext ij
    simp only [upper,symOf,Matrix.of_apply,ij.2,reduceDIte]
  exact hx (mem_iUnion.mpr ⟨r,hinit ▸ hr⟩)

/-- Conditional determinant growth on the failing official trajectories implies
the full persistence statement in the original measure and coordinates. -/
theorem persistence (gain : ∀ (n k : ℕ), 1 ≤ k → k < n → ∀ A : Mat n n, A.PosDef →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → Gain (k:=k) τ A) : ClaudeHebbianEndgame.Persistence := by
  intro n k hk hkn A hA _ _ τ hτ hhalf
  exact persistence_of_parts hτ hhalf hA (gain n k hk hkn A hA τ hτ hhalf)
    (fun _ hT _ _ hinit hpos hderiv =>
      HebbianConditionalHeld.held_injective hτ hhalf hA hT hinit hpos hderiv)

end HebbianConditionalPersistence
