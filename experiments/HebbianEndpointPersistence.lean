import HebbianEndpointLayers
import HebbianEndpointFloorRecovery
import HebbianEndpointBadWindow
import HebbianEndpointPatchFlow

/-!
# Full endpoint persistence theorem at tau = 1/2

Proves `endpoint_persistence` by combining the verified endpoint modules:
- `HebbianEndpointLayers`: countable compact exhaustion `layer k n m` of `{M₀ ≻ 0}`,
- `HebbianEndpointPatchFlow`: finite-horizon scaled flows on each layer with linear norm bound,
- `HebbianEndpointBadWindow`: Markov / Fatou null-set exclusion for persistent inverse-trace floors,
- `HebbianEndpointFloorRecovery`: recovery of `ClaudeHebbianEndgame.HasFloor M` from a single
  small-inverse-trace visit along the rescaled path `HebbianEndpointScaledPath.path W M`.
-/

namespace HebbianEndpointPersistence

open Matrix Set Filter Topology MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat scaledField secant)
open HebbianEndpointTrueDivergence (inverseAt)
open HebbianEndpointFiniteGain (feedback defect)
open HebbianEndpointLayers (layer radius floor radius_pos floor_pos layer_measurable
  mem_layer_bounds null_of_layers)
open scoped NNReal

variable {k n : ℕ}

private theorem scaled_eq_on_Icc {A : Mat n n} {s : ℝ} (hs : 1 ≤ s)
    {z₁ z₂ : ℝ → State k n}
    (hz₁ : ∀ t ∈ Icc 1 s, HasDerivWithinAt z₁ (scaledField A (z₁ t)) (Icc 1 s) t)
    (hz₂ : ∀ t ∈ Icc 1 s, HasDerivWithinAt z₂ (scaledField A (z₂ t)) (Icc 1 s) t)
    (hu₁ : ∀ t ∈ Icc 1 s, IsUnit (feedback (z₁ t)))
    (hu₂ : ∀ t ∈ Icc 1 s, IsUnit (feedback (z₂ t)))
    (hinit : z₁ 1 = z₂ 1) : z₁ s = z₂ s := by
  let B (t : ℝ) := secant A (z₂ t) (z₁ t)
  let w (t : ℝ) := z₁ t - z₂ t
  have hB : ContinuousOn B (Icc 1 s) := fun t ht =>
    (HebbianEndpointSecant.continuousAt_secant A (hu₂ t ht) (hu₁ t ht)).comp_continuousWithinAt
      (f := fun u => (z₂ u, z₁ u))
      ((hz₂ t ht).continuousWithinAt.prodMk (hz₁ t ht).continuousWithinAt)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hw (t : ℝ) (ht : t ∈ Icc 1 s) : HasDerivWithinAt w (B t (w t)) (Icc 1 s) t :=
    ((hz₁ t ht).sub (hz₂ t ht)).congr_deriv
      (HebbianEndpointSecant.field_difference A (hu₂ t ht) (hu₁ t ht))
  have hw_right (t : ℝ) (ht : t ∈ Ico 1 s) : HasDerivWithinAt w (B t (w t)) (Ici t) t := by
    apply (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u hu1 hu2
    exact ⟨ht.1.trans hu1, hu2.le⟩
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := max K 0)
    (fun t ht => (hw t ht).continuousWithinAt) hw_right (sub_eq_zero.mpr hinit)
    (fun t ht => ((B t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hK t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
        (norm_nonneg _)))
    s (right_mem_Icc.mpr hs)
  exact sub_eq_zero.mp hzero

private theorem posDef_psd_floor {A : Mat n n} (hA : A.PosDef) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ (A - ℓ • (1 : Mat n n)).PosSemidef := by
  obtain ⟨ℓ, hℓ, hq⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  have hid : (ℓ • (1 : Mat n n)).IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change (ℓ • (1 : Mat n n))ᵀ = _
    simp
  refine ⟨ℓ, hℓ, PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.sub hid) fun v => ?_⟩
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hq v

private def noFloorSet (A : Mat n n) : Set (State k n) :=
  {x | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution (1 / 2) A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧
    ¬ ClaudeHebbianEndgame.HasFloor M}

private theorem layer_noFloor_null (hkn : k < n) {A : Mat n n} (hA : A.PosDef) (m : ℕ) :
    volume (layer k n m ∩ noFloorSet A) = 0 := by
  classical
  by_cases hne : (layer k n m).Nonempty
  · obtain ⟨ℓ, hℓ, hAfloor⟩ := posDef_psd_floor hA
    let K := layer k n m
    let r := radius m
    let ε := floor m
    let r_nn : ℝ≥0 := ⟨r, (radius_pos m).le⟩
    let u : ℝ := (2 * r + 1)⁻¹
    have hr : 0 < r := radius_pos m
    have hε : 0 < ε := floor_pos m
    have hu : 0 < u := by dsimp only [u]; positivity
    have hsmall : r * u ^ 2 ≤ 1 / 2 := by
      have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have husq : u ^ 2 ≤ u := by nlinarith
      calc r * u ^ 2 ≤ r * u := mul_le_mul_of_nonneg_left husq hr.le
        _ = r / (2 * r + 1) := by dsimp only [u]; rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hex : ∀ j : ℕ, ∃ φ : State k n → ℝ → State k n,
        ContinuousOn φ.uncurry (K ×ˢ Icc 1 ((j : ℝ) + 1)) ∧ (∀ x ∈ K, φ x 1 = x) ∧
        ∀ x ∈ K, ∀ t ∈ Icc 1 ((j : ℝ) + 1), (symOf (φ x t).2).PosDef ∧
          HasDerivWithinAt (φ x) (scaledField A (φ x t)) (Icc 1 ((j : ℝ) + 1)) t ∧
          ‖φ x t‖ ≤ (r_nn : ℝ) + HebbianEndpointCutoffBounds.velocityBound A ε r * (t - 1) :=
      fun j => HebbianEndpointPatchFlow.actual_family hA.posSemidef hne r_nn hε hr.le
        (fun _ hx => (mem_layer_bounds hx).2.1)
        (fun _ hx => (mem_layer_bounds hx).1)
        (fun _ hx => (mem_layer_bounds hx).2.2.1)
        (fun _ hx => (mem_layer_bounds hx).2.2.2.2.2.1)
        (show (1 : ℝ) ≤ (j : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) j])
    let φ (j : ℕ) := (hex j).choose
    have hφ (j : ℕ) := (hex j).choose_spec
    let R : ℝ := r + max (HebbianEndpointCutoffBounds.velocityBound A ε r) 0
    have hsize : ∀ j : ℕ, ∀ x ∈ K, ‖φ j x ((j : ℝ) + 1)‖ ≤ ((j : ℝ) + 1) * R := by
      intro j x hx
      have hsj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hb := ((hφ j).2.2 x hx ((j : ℝ) + 1) (right_mem_Icc.mpr hsj)).2.2
      change ‖φ j x ((j : ℝ) + 1)‖ ≤
        r + HebbianEndpointCutoffBounds.velocityBound A ε r * ((j : ℝ) + 1 - 1) at hb
      have hvle : HebbianEndpointCutoffBounds.velocityBound A ε r ≤
          max (HebbianEndpointCutoffBounds.velocityBound A ε r) 0 := le_max_left _ _
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hm0 : 0 ≤ max (HebbianEndpointCutoffBounds.velocityBound A ε r) 0 := le_max_right _ _
      dsimp only [R]
      nlinarith
    have hsub : ∀ j : ℕ, K ∩ noFloorSet A ⊆ HebbianEndpointBadWindow.bad K (φ j) ((j : ℝ) + 1) u := by
      rintro j x ⟨hxK, W, M, sol, hW0, hM0, hnoFloor⟩
      refine ⟨hxK, ?_⟩
      let s : ℝ := (j : ℝ) + 1
      have hs : 1 ≤ s := by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) j]
      let γ := HebbianEndpointScaledPath.path W M
      have hγ1 : γ 1 = x := by
        dsimp only [γ]
        rw [HebbianEndpointScaledPath.initial]
        apply Prod.ext hW0
        funext e
        rw [hM0]
        simp only [HebbianPhysicalPullback.upper, symOf, Matrix.of_apply, e.2, reduceDIte]
      have hagree : φ j x s = γ s :=
        scaled_eq_on_Icc hs
          (fun t ht => ((hφ j).2.2 x hxK t ht).2.1)
          (fun t ht => (HebbianEndpointScaledPath.hasDerivWithinAt_path sol ht.1).mono
            (fun _ hu' => hu'.1))
          (fun t ht => ((hφ j).2.2 x hxK t ht).1.isUnit)
          (fun t ht => (HebbianEndpointScaledPath.feedback_posDef sol ht.1).isUnit)
          (((hφ j).2.1 x hxK).trans hγ1.symm)
      by_contra hlt
      push Not at hlt
      have hvisit : (inverseAt (γ s)).trace ≤ u := by
        rw [← hagree]
        exact hlt.le
      have hClow : (defect (γ 1) + r • (1 : Mat k k)).PosSemidef := by
        rw [hγ1, add_comm]
        exact (mem_layer_bounds hxK).2.2.2.2.2.2
      exact hnoFloor (HebbianEndpointFloorRecovery.physical_floor sol hA.posSemidef
        hr.le hℓ hAfloor hClow hsmall hs hvisit)
    exact HebbianEndpointBadWindow.persistent_bad_null (layer_measurable m) hε hr.le hℓ hkn hu
      hA.posSemidef hAfloor
      (fun _ hx => (mem_layer_bounds hx).1)
      (fun _ hx => (mem_layer_bounds hx).2.2.2.1)
      (fun _ hx => (mem_layer_bounds hx).2.2.2.2.2.1)
      (fun _ hx => (mem_layer_bounds hx).2.2.2.2.1)
      (fun j => (hφ j).1) (fun j => (hφ j).2.1)
      (fun j x hx t ht => ((hφ j).2.2 x hx t ht).2.1) hsize hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, empty_inter, measure_empty]

/-- **Endpoint persistence at tau = 1/2.** For every 1 <= k < n and every symmetric positive
definite input covariance A, off a Lebesgue-null set of initial data in the official coordinates
(W₀, u), every global solution of the endpoint Hebbian/anti-Hebbian ODE satisfies
`ClaudeHebbianEndgame.HasFloor M`. -/
theorem endpoint_persistence :
    ∀ n k : ℕ, 1 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), MeasureTheory.volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution (1 / 2) A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ClaudeHebbianEndgame.HasFloor M := by
  intro n k _hk hkn A hA
  refine ⟨{x : State k n | (feedback x).PosDef} ∩ noFloorSet A,
    null_of_layers volume (noFloorSet A) (layer_noFloor_null hkn hA), ?_⟩
  intro W₀ u hnotZ hpd W M sol hW0 hM0
  by_contra hnoFloor
  exact hnotZ ⟨hpd, W, M, sol, hW0, hM0, hnoFloor⟩

end HebbianEndpointPersistence
