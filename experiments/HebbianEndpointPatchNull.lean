import HebbianEndpointBadWindow
import HebbianEndpointFloorRecovery
import HebbianEndpointPatchFlow
import HebbianEndpointOfficialMatch

/-! Local endpoint persistence for all official solutions from a single
initial point. The exceptional set is defined by existence of a failing
official solution, with no measurable selection of that solution. -/
namespace HebbianEndpointPatchNull

open Set Matrix MeasureTheory
open scoped NNReal Matrix.Norms.Elementwise
open OMA.S_aist_hebbian_antihebbian_global_stability (IsSolution symOf)
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat scaledField)
open HebbianEndpointScaledPath (path)
open HebbianEndpointFiniteGain (feedback defect)
open HebbianEndpointTrueDivergence (inverseAt)
open ClaudeHebbianEndgame (HasFloor)

variable {k n : ℕ}

def BadOriginal (A : Mat n n) (K : Set (State k n)) : Set (State k n) :=
  {x ∈ K | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution (1/2) A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧ ¬ HasFloor M}

private theorem initial_packed {x : State k n} {W : ℝ → Fin k → Fin n → ℝ}
    {M : ℝ → Fin k → Fin k → ℝ} (hW : W 0 = x.1) (hM : Matrix.of (M 0) = symOf x.2) :
    path W M 1 = x := by
  rw [HebbianEndpointScaledPath.initial,hW,hM]
  apply Prod.ext
  · rfl
  funext e
  simp only [upper,symOf,Matrix.of_apply,e.2,reduceDIte]

private theorem small_threshold (a : ℝ) (ha : 0 ≤ a) :
    a * (1 / (a+2))^2 ≤ 1 / 2 := by
  have hp : 0 < (a+2)^2 := sq_pos_of_pos (by positivity)
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ hp (by norm_num)]
  nlinarith [sq_nonneg a]

/-- A threshold determined by the common two-sided defect bound suffices for
every official trajectory. Initial points may carry more than one candidate
trajectory in the definition of the bad set. -/
theorem bad_original_null_of_matching_windows {A : Mat n n} {K : Set (State k n)}
    (hK : MeasurableSet K) {R b a ℓ H₀ : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hℓ : 0 < ℓ) (hkn : k < n) (hA : A.PosSemidef) (hfloor : (A-ℓ • 1).PosSemidef)
    (hp : ∀ x ∈ K, (feedback x).PosDef) (hdet : ∀ x ∈ K, b ≤ (feedback x).det)
    (hupper : ∀ x ∈ K, (a • (1 : Mat k k) - defect x).PosSemidef)
    (hlower : ∀ x ∈ K, (defect x + a • (1 : Mat k k)).PosSemidef)
    (hH : ∀ x ∈ K, (inverseAt x).trace ≤ H₀)
    {φ : ℕ → State k n → ℝ → State k n}
    (hjoint : ∀ j : ℕ, ContinuousOn (φ j).uncurry (K ×ˢ Icc 1 ((j:ℝ)+1)))
    (hinit : ∀ j, ∀ x ∈ K, φ j x 1 = x)
    (hz : ∀ j : ℕ, ∀ x ∈ K, ∀ t ∈ Icc 1 ((j:ℝ)+1),
      HasDerivWithinAt (φ j x) (scaledField A (φ j x t)) (Icc 1 ((j:ℝ)+1)) t)
    (hsize : ∀ j : ℕ, ∀ x ∈ K, ‖φ j x ((j:ℝ)+1)‖ ≤ ((j:ℝ)+1)*R)
    (hmatch : ∀ (j : ℕ) (x : State k n), x ∈ K →
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ), IsSolution (1/2) A W M →
        path W M 1 = x → path W M ((j:ℝ)+1) = φ j x ((j:ℝ)+1)) : volume (BadOriginal A K) = 0 := by
  let u : ℝ := 1/(a+2)
  have hu : 0 < u := by dsimp [u]; positivity
  apply HebbianEndpointBadWindow.persistent_bad_null hK hb ha hℓ hkn hu hA hfloor hp hdet
    hupper hH hjoint hinit hz hsize
  intro j x hx
  obtain ⟨hxK,W,M,sol,hW,hM,hfail⟩ := hx
  have h0 := initial_packed hW hM
  have hmatch' := hmatch j x hxK W M sol h0
  have hs : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨hxK,?_⟩
  rw [← hmatch']
  by_contra! hlt
  have hlo : (defect (path W M 1) + a • (1 : Mat k k)).PosSemidef := by
    rw [h0]; exact hlower x hxK
  exact hfail (HebbianEndpointFloorRecovery.physical_floor sol hA ha hℓ hfloor hlo
    (small_threshold a ha) hs hlt.le)

private theorem select_windows {A : Mat n n} (hA : A.PosSemidef) {K : Set (State k n)}
    (hn : K.Nonempty) (r : ℝ≥0) {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ r) (hp : ∀ x ∈ K, (feedback x).PosDef)
    (hfloor : ∀ x ∈ K, (feedback x - ε • (1 : Mat k k)).PosSemidef)
    (hupper : ∀ x ∈ K, (a • (1 : Mat k k) - defect x).PosSemidef) :
    ∃ (R : ℝ) (φ : ℕ → State k n → ℝ → State k n),
      (∀ j : ℕ, ContinuousOn (φ j).uncurry (K ×ˢ Icc 1 ((j:ℝ)+1))) ∧
      (∀ j, ∀ x ∈ K, φ j x 1 = x) ∧
      (∀ j : ℕ, ∀ x ∈ K, ∀ t ∈ Icc 1 ((j:ℝ)+1), (feedback (φ j x t)).PosDef ∧
        HasDerivWithinAt (φ j x) (scaledField A (φ j x t)) (Icc 1 ((j:ℝ)+1)) t) ∧
      ∀ j : ℕ, ∀ x ∈ K, ‖φ j x ((j:ℝ)+1)‖ ≤ ((j:ℝ)+1)*R := by
  classical
  have hs (j : ℕ) : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hex (j : ℕ) := HebbianEndpointPatchFlow.actual_family hA hn r hε ha hsize hp hfloor hupper (hs j)
  let φ := fun j => (hex j).choose
  let L := HebbianEndpointCutoffBounds.velocityBound A ε a
  let R := max (r:ℝ) L
  refine ⟨R,φ,fun j => (hex j).choose_spec.1,fun j => (hex j).choose_spec.2.1,?_,?_⟩
  · intro j x hx t ht
    have h := (hex j).choose_spec.2.2 x hx t ht
    exact ⟨h.1,h.2.1⟩
  · intro j x hx
    have h := ((hex j).choose_spec.2.2 x hx ((j:ℝ)+1) ⟨hs j,le_rfl⟩).2.2
    calc ‖φ j x ((j:ℝ)+1)‖ ≤ (r:ℝ)+L*(((j:ℝ)+1)-1) := h
         _ = (r:ℝ) + L*(j:ℝ) := by rw [add_sub_cancel_right]
         _ ≤ R + R*(j:ℝ) := add_le_add (le_max_left _ _)
           (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg j))
         _ = ((j:ℝ)+1)*R := by ring

/-- Endpoint persistence on an entire nonempty measurable patch. The null
set consists of points admitting even one official solution without an
eventual positive feedback floor. -/
theorem bad_original_null {A : Mat n n} (hA : A.PosSemidef) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hinput : (A - ℓ • 1).PosSemidef) (hkn : k < n)
    {K : Set (State k n)} (hn : K.Nonempty) (hK : MeasurableSet K)
    (r : ℝ≥0) {ε a b H₀ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 < b)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ r) (hp : ∀ x ∈ K, (feedback x).PosDef)
    (hfloor : ∀ x ∈ K, (feedback x - ε • (1 : Mat k k)).PosSemidef)
    (hupper : ∀ x ∈ K, (a • (1 : Mat k k) - defect x).PosSemidef)
    (hlower : ∀ x ∈ K, (defect x + a • (1 : Mat k k)).PosSemidef)
    (hdet : ∀ x ∈ K, b ≤ (feedback x).det) (hH : ∀ x ∈ K, (inverseAt x).trace ≤ H₀) :
    volume (BadOriginal A K) = 0 := by
  obtain ⟨R,φ,hjoint,hinit,hz,hball⟩ := select_windows hA hn r hε ha hsize hp hfloor hupper
  apply bad_original_null_of_matching_windows hK hb ha hℓ hkn hA hinput hp hdet hupper hlower hH
    hjoint hinit (fun j x hx t ht => (hz j x hx t ht).2) hball
  intro j x hx W M sol h0
  have hs : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact HebbianEndpointOfficialMatch.match_at_terminal hA sol
    (fun t ht => (hz j x hx t ht).2) (h0.trans (hinit j x hx).symm) hs

#print axioms bad_original_null
#print axioms bad_original_null_of_matching_windows

end HebbianEndpointPatchNull
