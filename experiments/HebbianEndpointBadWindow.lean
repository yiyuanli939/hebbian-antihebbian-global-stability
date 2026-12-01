import HebbianEndpointActualArea
import HebbianEndpointFiniteGain

/-! The finite-time inverse-trace event in the actual scaled endpoint flow.
All variational paths are constructed on each individual time interval. -/
namespace HebbianEndpointBadWindow

open Set Filter MeasureTheory Module
open scoped ENNReal Topology
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat scaledField)
open HebbianEndpointTrueDivergence (inverseAt)
open HebbianEndpointFiniteGain (feedback defect)

variable {k n : ℕ}

def bad (K : Set (State k n)) (φ : State k n → ℝ → State k n) (s u : ℝ) : Set (State k n) :=
  {x ∈ K | u ≤ (inverseAt (φ x s)).trace}

/-- Measurability only requires continuity on K and invertibility on K. -/
theorem measurable_bad {K : Set (State k n)} (hK : MeasurableSet K)
    {φ : State k n → ℝ → State k n} {s u : ℝ}
    (hcont : ContinuousOn (fun x => φ x s) K)
    (hinv : ∀ x ∈ K, IsUnit (feedback (φ x s))) : MeasurableSet (bad K φ s u) := by
  classical
  have hc : Continuous (fun y : State k n => symOf y.2) := by
    apply continuous_matrix
    intro i j
    by_cases h : i ≤ j <;> simp only [symOf,Matrix.of_apply,h,reduceDIte] <;> fun_prop
  let f := fun x => (inverseAt (φ x s)).trace
  have hf : ContinuousOn f K := by
    intro x hx
    have hi : ContinuousAt (Inv.inv : Mat k k → Mat k k) (symOf (φ x s).2) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hinv x hx))))
    have hN := hc.continuousAt.comp_continuousWithinAt (f := fun y => φ y s) (hcont x hx)
    have hP := hi.comp_continuousWithinAt (f := fun y => symOf (φ y s).2) hN
    exact continuous_id.matrix_trace.continuousAt.comp_continuousWithinAt
      (f := fun y => (symOf (φ y s).2)⁻¹) hP
  have hm : Measurable (K.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const hK
  have he : bad K φ s u = K ∩ (K.piecewise f (fun _ => 0)) ⁻¹' Ici u := by
    ext x
    by_cases hx : x ∈ K <;> simp [bad,hx,f]
  rw [he]
  exact hK.inter (hm measurableSet_Ici)

private theorem positive_on {A : Mat n n} (hA : A.PosSemidef) {z : ℝ → State k n} {s : ℝ}
    (hp : (feedback (z 1)).PosDef)
    (hz : ∀ t ∈ Icc 1 s, HasDerivWithinAt z (scaledField A (z t)) (Icc 1 s) t)
    {t : ℝ} (ht : t ∈ Icc 1 s) : (feedback (z t)).PosDef :=
  (HebbianEndpointCutoffInvariants.packed_invariants (χ := fun _ => 1) hA hp
    (fun _ _ => zero_le_one) (fun r hr => by simpa only [one_smul] using hz r hr) ht).2.1

/-- A common finite comparison constant for all windows, thresholds, and
patches of the indicated normalized size. Only an upper bound on the
initial defect is needed for the lower Jacobian gain. -/
theorem window_bound (A : Mat n n) (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {K : Set (State k n)} (_hK : MeasurableSet K) {s u b a ℓ H₀ : ℝ} (_hs : 1 ≤ s)
      (_hb : 0 ≤ b) (_ha : 0 ≤ a) (_hℓ : 0 ≤ ℓ) (_hkn : k ≤ n)
      (_hA : A.PosSemidef) (_hfloor : (A-ℓ • 1).PosSemidef)
      (_hp : ∀ x ∈ K, (feedback x).PosDef) (_hdet : ∀ x ∈ K, b ≤ (feedback x).det)
      (_hdef : ∀ x ∈ K, (a • (1 : Mat k k) - defect x).PosSemidef)
      (_hH : ∀ x ∈ K, (inverseAt x).trace ≤ H₀)
      {φ : State k n → ℝ → State k n} (_hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc 1 s))
      (_hinit : ∀ x ∈ K, φ x 1 = x)
      (_hz : ∀ x ∈ K, ∀ t ∈ Icc 1 s, HasDerivWithinAt (φ x) (scaledField A (φ x t)) (Icc 1 s) t)
      (_hsize : ∀ x ∈ K, ‖φ x s‖ ≤ s * R),
      ENNReal.ofReal (b * Real.exp ((ℓ*((n:ℝ)-k))*u*(s-1) - a/2*H₀^2)) * volume (bad K φ s u) ≤
        C * (ENNReal.ofReal s)^(finrank ℝ (State k n) + k) := by
  obtain ⟨C,hC,harea⟩ := HebbianEndpointActualArea.polynomial_area (k := k) (A := A) R
  refine ⟨C,hC,?_⟩
  intro K hK s u b a ℓ H₀ hs hb ha hℓ hkn hA hfloor hp hdet hdef hH φ hjoint hinit hz hsize
  have hpos (x) (hx : x ∈ K) (t) (ht : t ∈ Icc 1 s) : (feedback (φ x t)).PosDef :=
    positive_on hA (by simpa only [hinit x hx] using hp x hx) (hz x hx) ht
  have hinv := fun x hx t ht => (hpos x hx t ht).isUnit
  obtain ⟨J,hJ⟩ := HebbianEndpointActualArea.exists_variations hs hjoint hinit hz hinv
  have ht : s ∈ Icc 1 s := ⟨hs,le_rfl⟩
  have hm := measurable_bad (u := u) hK (ContinuousOn.uncurry_right s ht hjoint)
    (fun x hx => hinv x hx s ht)
  apply HebbianEndpointTailMeasure.measure_bound (K := K) hm (fun _ hx => hx.1) _
    (harea hs (zero_lt_one.trans_le hs) hK hjoint hinit hz hinv
      (fun x hx => (hJ x hx).1) (fun x hx => (hJ x hx).2.1) hsize)
  intro x hx
  obtain ⟨hxK,hxu⟩ := hx
  have hp' : (feedback (φ x 1)).PosDef := by rw [hinit x hxK]; exact hp x hxK
  have hdef' : (a • (1 : Mat k k) - defect (φ x 1)).PosSemidef := by
    rw [hinit x hxK]; exact hdef x hxK
  have hH' : (inverseAt (φ x 1)).trace ≤ H₀ := by rw [hinit x hxK]; exact hH x hxK
  have gain := HebbianEndpointFiniteGain.operator_gain hs ha hℓ hkn hA hfloor hp' hdef' hH'
    (hz x hxK) (hJ x hxK).1 (hJ x hxK).2.1
  have hd : 0 ≤ ℓ * ((n:ℝ)-k) := mul_nonneg hℓ (sub_nonneg.mpr (by exact_mod_cast hkn))
  have hexp := Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxu hd) (sub_nonneg.mpr hs)) (a/2*H₀^2))
  have hdet' : b ≤ (feedback (φ x 1)).det := by rw [hinit x hxK]; exact hdet x hxK
  have hlow := (mul_le_mul hdet' hexp (Real.exp_pos _).le hp'.det_pos.le).trans gain
  have habs := mul_le_mul_of_nonneg_right (le_abs_self (J x s).det) (hpos x hxK s ht).det_pos.le
  rw [← ENNReal.ofReal_mul (abs_nonneg (J x s).det)]
  exact ENNReal.ofReal_le_ofReal (hlow.trans habs)

/-- Uniform exponential penalties for a sequence of separately chosen windows
exclude any set lying in every bad event, even if that subset is nonmeasurable. -/
theorem all_windows_null {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Set X}
    {S : ℕ → Set X} (hS : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, B ⊆ S j)
    {b q loss : ℝ} (hb : 0 < b) (hq : 0 < q) {C : ℝ≥0∞} (hC : C ≠ ⊤) (p : ℕ)
    (hm : ∀ j : ℕ, ENNReal.ofReal (b * Real.exp (q*(j:ℝ) - loss)) * μ (S j) ≤
      C * ((j:ℝ≥0∞)+1)^p) : μ B = 0 := by
  classical
  let w (j : ℕ) := b * Real.exp (q*(j:ℝ)-loss)
  let J (j : ℕ) := (S j).indicator (fun _ => w j)
  have hmJ (j) : Measurable (J j) := measurable_const.indicator (hS j)
  have hvol (j) : ∫⁻ x in (univ : Set X), ENNReal.ofReal (J j x) ∂μ ≤ C*((j:ℝ≥0∞)+1)^p := by
    have he : (fun x => ENNReal.ofReal (J j x)) = (S j).indicator (fun _ => ENNReal.ofReal (w j)) := by
      funext x
      by_cases hx : x ∈ S j <;> simp [J,hx]
    rw [Measure.restrict_univ,he,lintegral_indicator (hS j),setLIntegral_const]
    exact hm j
  have hnull := HebbianPolynomialVolume.exponential_growth_subset_null (μ := μ) (B := B)
    MeasurableSet.univ hmJ hC p hvol (fun x hx => by
      refine ⟨b*Real.exp (-q-loss),mul_pos hb (Real.exp_pos _),q,hq,Eventually.of_forall fun j => ?_⟩
      simp only [J,indicator_of_mem (hsub j hx),w]
      rw [mul_assoc,← Real.exp_add]
      exact le_of_eq (by congr 2; ring))
  simpa only [inter_univ] using hnull

/-- For a fixed positive inverse-trace threshold, solutions selected afresh
on each integer window suffice to exclude permanent bad behavior. -/
theorem persistent_bad_null {A : Mat n n} {K B : Set (State k n)} (hK : MeasurableSet K)
    {R b a ℓ H₀ u : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hkn : k < n) (hu : 0 < u)
    (hA : A.PosSemidef) (hfloor : (A-ℓ • 1).PosSemidef)
    (hp : ∀ x ∈ K, (feedback x).PosDef) (hdet : ∀ x ∈ K, b ≤ (feedback x).det)
    (hdef : ∀ x ∈ K, (a • (1 : Mat k k) - defect x).PosSemidef)
    (hH : ∀ x ∈ K, (inverseAt x).trace ≤ H₀)
    {φ : ℕ → State k n → ℝ → State k n}
    (hjoint : ∀ j : ℕ, ContinuousOn (φ j).uncurry (K ×ˢ Icc 1 ((j:ℝ)+1)))
    (hinit : ∀ j, ∀ x ∈ K, φ j x 1 = x)
    (hz : ∀ j : ℕ, ∀ x ∈ K, ∀ t ∈ Icc 1 ((j:ℝ)+1),
      HasDerivWithinAt (φ j x) (scaledField A (φ j x t)) (Icc 1 ((j:ℝ)+1)) t)
    (hsize : ∀ j : ℕ, ∀ x ∈ K, ‖φ j x ((j:ℝ)+1)‖ ≤ ((j:ℝ)+1)*R)
    (hsub : ∀ j : ℕ, B ⊆ bad K (φ j) ((j:ℝ)+1) u) : volume B = 0 := by
  obtain ⟨C,hC,hwin⟩ := window_bound (k := k) A R
  let q := (ℓ*((n:ℝ)-k))*u
  have hq : 0 < q := mul_pos (mul_pos hℓ (sub_pos.mpr (by exact_mod_cast hkn))) hu
  have hs (j : ℕ) : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm (j : ℕ) : MeasurableSet (bad K (φ j) ((j:ℝ)+1) u) := by
    have ht : (j:ℝ)+1 ∈ Icc 1 ((j:ℝ)+1) := ⟨hs j,le_rfl⟩
    apply measurable_bad hK (ContinuousOn.uncurry_right _ ht (hjoint j))
    intro x hx
    apply Matrix.PosDef.isUnit
    exact positive_on hA (by simpa only [hinit j x hx] using hp x hx) (hz j x hx) ht
  apply all_windows_null hm hsub hb hq hC (finrank ℝ (State k n)+k) (loss := a/2*H₀^2)
  intro j
  have e := hwin (u := u) hK (hs j) hb.le ha hℓ.le hkn.le hA hfloor hp hdet hdef hH
    (hjoint j) (hinit j) (hz j) (hsize j)
  simpa only [q,add_sub_cancel_right,ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] using e

#print axioms persistent_bad_null
#print axioms measurable_bad
#print axioms window_bound
#print axioms all_windows_null

end HebbianEndpointBadWindow
