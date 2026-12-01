import HebbianEndpointTube
import HebbianEndpointCutoffBounds

/-! Construction of the actual endpoint flow on an arbitrary bounded patch of
initial data with uniform positive feedback and an upper bound on the defect.
The family exists on each prescribed finite horizon, with a linear size bound
whose slope is independent of that horizon. -/
namespace HebbianEndpointPatchFlow

open Matrix Set Filter Metric
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat scaledField)
open HebbianEndpointTube (tube)
open HebbianEndpointCutoffBounds (velocityBound)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)
open scoped Topology NNReal Matrix.Norms.Elementwise
variable {k n : ℕ}

/-- Initial compactness is unnecessary: a norm bound, a feedback floor, and
an upper bound for the initial defect give one common cutoff for the patch. -/
theorem actual_family {A : Mat n n} (hA : A.PosSemidef) {K : Set (State k n)}
    (hn : K.Nonempty) (r : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ r) (hpos : ∀ x ∈ K, (symOf x.2).PosDef)
    (hfloor : ∀ x ∈ K, (symOf x.2 - ε • (1 : Mat k k)).PosSemidef)
    (hdef : ∀ x ∈ K, (c • (1 : Mat k k) - (of x.1 * (of x.1)ᵀ - symOf x.2*symOf x.2)).PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : ∃ φ : State k n → ℝ → State k n,
      ContinuousOn φ.uncurry (K ×ˢ Icc a b) ∧ (∀ x ∈ K, φ x a = x) ∧
      ∀ x ∈ K, ∀ t ∈ Icc a b, (symOf (φ x t).2).PosDef ∧
        HasDerivWithinAt (φ x) (scaledField A (φ x t)) (Icc a b) t ∧
        ‖φ x t‖ ≤ (r:ℝ)+velocityBound A ε c*(t-a) := by
  let L := velocityBound A ε c
  have Lpos : 0 ≤ L := by
    dsimp only [L,velocityBound]
    apply (le_max_left _ _).trans'
    positivity
  let R := (r:ℝ)+L*(b-a)
  have hrad : (r:ℝ) ≤ R := le_add_of_nonneg_right (mul_nonneg Lpos (sub_nonneg.mpr hab))
  have hkt {x : State k n} (hx : x ∈ K) : x ∈ tube R ε := by
    refine ⟨?_,mem_iInter.mpr fun v => ?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (hsize x hx).trans hrad
    · change ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (symOf x.2 *ᵥ v)
      simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
        dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using
        (hfloor x hx).dotProduct_mulVec_nonneg v
  obtain ⟨x₀,hx₀⟩ := hn
  obtain ⟨χ,hχ,h1,hF,hC⟩ := HebbianEndpointTube.choose_cutoff A hε ⟨x₀,hkt hx₀⟩
  obtain ⟨f,hpath,hfc⟩ := HebbianCutoffFlow.smooth_family hab (0:State k n) r hF hC
  let φ (x : State k n) (t : ℝ) := f (x,t)
  have hball : K ⊆ closedBall (0:State k n) r := fun x hx => by simpa using hsize x hx
  refine ⟨φ,hfc.mono (Set.prod_mono hball (Subset.rfl)),fun x hx => (hpath x (hball hx)).1,?_⟩
  intro x hx t ht
  obtain ⟨ha,hf⟩ := hpath x (hball hx)
  change φ x a = x at ha
  have hp : (symOf (φ x a).2).PosDef := by rw [ha]; exact hpos x hx
  have hfl : (symOf (φ x a).2-ε • (1:Mat k k)).PosSemidef := by rw [ha]; exact hfloor x hx
  have hcd : (c • (1:Mat k k) - (of (φ x a).1 * (of (φ x a).1)ᵀ -
      symOf (φ x a).2 * symOf (φ x a).2)).PosSemidef := by rw [ha]; exact hdef x hx
  have hnorm : ‖φ x a‖ ≤ r := by rw [ha]; exact hsize x hx
  obtain ⟨hpd,hd⟩ := HebbianEndpointCutoffBounds.uncut_on_norm_floor (z:=φ x) hA hp hε hc hfl hcd
    hnorm hχ (fun y hy hyq => h1 _ ⟨by simpa using hy,mem_iInter.mpr hyq⟩) hf ht
  obtain ⟨_,hdis⟩ := HebbianEndpointCutoffBounds.cutoff_bounds (z:=φ x) hA hp hε hc hfl hcd
    (fun s _ => hχ (φ x s)) hf ht
  refine ⟨hpd,hd,?_⟩
  have htri := norm_add_le (φ x t-φ x a) (φ x a)
  rw [sub_add_cancel] at htri
  linarith only [hdis,hnorm,htri]

end HebbianEndpointPatchFlow
