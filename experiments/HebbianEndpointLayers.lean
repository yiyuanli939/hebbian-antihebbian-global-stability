import HebbianEndpointFiniteGain
import HebbianEigenvolumePersistence

/-! # Countable compact exhaustion of the positive feedback initial states -/

namespace HebbianEndpointLayers

open Set Matrix MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf UT)
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat)
open HebbianEndpointFiniteGain (feedback defect)
open scoped Matrix.Norms.Elementwise

variable {k n : ℕ}

/-- The independent entries unpack to a continuous symmetric-matrix map. -/
theorem feedback_continuous : Continuous (feedback : State k n → Mat k k) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i ≤ j
  · simp only [feedback,symOf,Matrix.of_apply,hij,reduceDIte]
    exact
      (continuous_apply (⟨(i,j),hij⟩ : UT k)).comp continuous_snd
  · simp only [feedback,symOf,Matrix.of_apply,hij,reduceDIte]
    exact
      (continuous_apply (⟨(j,i),(le_total i j).resolve_left hij⟩ : UT k)).comp
        continuous_snd

theorem defect_continuous : Continuous (defect : State k n → Mat k k) := by
  have hR : Continuous (fun x : State k n => of x.1) := continuous_fst
  exact (hR.matrix_mul hR.matrix_transpose).sub (feedback_continuous.matrix_mul feedback_continuous)

theorem feedback_hermitian (z : State k n) : (feedback z).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [feedback,symOf,h.le,h.not_ge]
  · subst j; rfl
  · simp [feedback,symOf,h.le,h.not_ge]

theorem defect_hermitian (z : State k n) : (defect z).IsHermitian := by
  change (of z.1 * (of z.1)ᵀ - feedback z * feedback z)ᴴ = _
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_transpose,defect,(Matrix.isHermitian_iff_isSymm.mp (feedback_hermitian z)).eq]

private theorem quad_abs_le_entry_sum (B : Mat k k) (v : Fin k → ℝ) :
    |v ⬝ᵥ (B *ᵥ v)| ≤ (∑ i, ∑ j, |B i j|) * (v ⬝ᵥ v) := by
  have hterm (i j : Fin k) : |v i| * |v j| ≤ v ⬝ᵥ v := by
    have hi : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (fun l _ => mul_self_nonneg (v l)) (Finset.mem_univ i)
    have hj : v j * v j ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (fun l _ => mul_self_nonneg (v l)) (Finset.mem_univ j)
    have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
    have habs : |v i| * |v i| = v i * v i := abs_mul_abs_self (v i)
    have habs' : |v j| * |v j| = v j * v j := abs_mul_abs_self (v j)
    nlinarith
  have hexp : v ⬝ᵥ (B *ᵥ v) = ∑ i, ∑ j, v i * (B i j * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp, Finset.sum_mul]
  calc |∑ i, ∑ j, v i * (B i j * v j)|
      ≤ ∑ i, |∑ j, v i * (B i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * (B i j * v j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (∑ j, |B i j|) * (v ⬝ᵥ v) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul]
        have hre : |v i| * (|B i j| * |v j|) = |B i j| * (|v i| * |v j|) := by ring
        rw [hre]
        exact mul_le_mul_of_nonneg_left (hterm i j) (abs_nonneg _)

/-- An entrywise majorant bounds the two signs of a symmetric defect. -/
noncomputable def defectSize (x : State k n) : ℝ := ∑ i, ∑ j, |defect x i j|

theorem defect_bounds (z : State k n) {c : ℝ} (h : defectSize z ≤ c) :
    (c • 1 - defect z).PosSemidef ∧ (c • 1 + defect z).PosSemidef := by
  have hId : (c • (1 : Mat k k)).IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change (c • (1 : Mat k k))ᵀ = _
    simp
  have hb (v : Fin k → ℝ) : |v ⬝ᵥ (defect z *ᵥ v)| ≤ c*(v ⬝ᵥ v) :=
    (quad_abs_le_entry_sum _ _).trans (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)))
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (hId.sub (defect_hermitian z))
    intro v
    simpa only [star_trivial, Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using (abs_le.mp (hb v)).2
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (hId.add (defect_hermitian z))
    intro v
    simp only [star_trivial,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [(abs_le.mp (hb v)).1]

/-- The radius, inverse lower floor, determinant floor, inverse trace bound
and two-sided defect bound all come from this one natural-number index. -/
def radius (m : ℕ) : ℝ := (m:ℝ) + 1
noncomputable def floor (m : ℕ) : ℝ := (radius m)⁻¹

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity
theorem floor_pos (m : ℕ) : 0 < floor m := inv_pos.mpr (radius_pos m)

def layer (k n m : ℕ) : Set (State k n) := {x | ‖x‖ ≤ radius m ∧
  (∀ v, floor m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (feedback x *ᵥ v)) ∧ floor m ≤ (feedback x).det ∧
  (feedback x).adjugate.trace ≤ radius m * (feedback x).det ∧ defectSize x ≤ radius m}

theorem layer_closed (m : ℕ) : IsClosed (layer k n m) := by
  have hsize : Continuous (defectSize : State k n → ℝ) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (defect_continuous.matrix_elem i j).abs
  have hquad : IsClosed {x : State k n | ∀ v, floor m*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedback x *ᵥ v)} := by
    rw [show {x : State k n | ∀ v, floor m*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedback x *ᵥ v)} =
      ⋂ v, {x : State k n | floor m*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedback x *ᵥ v)} by ext; simp]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (feedback_continuous.matrix_mulVec continuous_const))
  exact (isClosed_le continuous_norm continuous_const).inter (hquad.inter
    ((isClosed_le continuous_const feedback_continuous.matrix_det).inter
    ((isClosed_le feedback_continuous.matrix_adjugate.matrix_trace
      (continuous_const.mul feedback_continuous.matrix_det)).inter (isClosed_le hsize continuous_const))))

theorem layer_compact (m : ℕ) : IsCompact (layer k n m) :=
  (isCompact_closedBall (0 : State k n) (radius m)).of_isClosed_subset (layer_closed m)
    (fun x hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1)

theorem layer_measurable (m : ℕ) : MeasurableSet (layer k n m) := (layer_closed m).measurableSet

private theorem trace_adjugate {N : Mat k k} (h : 0 < N.det) :
    N.adjugate.trace = N.det * N⁻¹.trace := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.trace_smul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ h.ne',one_mul]

/-- On each layer all the constants for finite-time gain and the bounded
flow patch can be read off from m alone. -/
theorem mem_layer_bounds {m : ℕ} {x : State k n} (hx : x ∈ layer k n m) :
    (feedback x).PosDef ∧ ‖x‖ ≤ radius m ∧ (feedback x - floor m • 1).PosSemidef ∧
    floor m ≤ (feedback x).det ∧ (feedback x)⁻¹.trace ≤ radius m ∧
    (radius m • 1 - defect x).PosSemidef ∧ (radius m • 1 + defect x).PosSemidef := by
  obtain ⟨hxnorm,hq,hdet,htr,hc⟩ := hx
  have hid := (Matrix.PosDef.one (n := Fin k) (R := ℝ)).smul (floor_pos m)
  have hf : (feedback x - floor m • 1).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ((feedback_hermitian x).sub hid.isHermitian) ?_
    intro v
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hq v
  have hp : (feedback x).PosDef := by simpa only [sub_add_cancel] using hid.posSemidef_add hf
  have hd := (floor_pos m).trans_le hdet
  rw [trace_adjugate hd, mul_comm (radius m)] at htr
  exact ⟨hp,hxnorm,hf,hdet,(le_of_mul_le_mul_left htr hd),defect_bounds _ hc⟩

/-- No dimension restriction is required for the exhaustion. -/
theorem iUnion_layer : (⋃ m : ℕ, layer k n m) = {x : State k n | (feedback x).PosDef} := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨m,hm⟩
    exact (mem_layer_bounds hm).1
  · intro hx
    change (feedback x).PosDef at hx
    obtain ⟨ε,hε,hq⟩ := HebbianEigenvolumePersistence.exists_positive_floor hx
    let q := max (max ‖x‖ ε⁻¹) (max (feedback x).det⁻¹ (max (feedback x)⁻¹.trace (defectSize x)))
    obtain ⟨m,hm⟩ := exists_nat_ge q
    have h' : q ≤ radius m := hm.trans (by unfold radius; linarith)
    dsimp only [q] at h'
    simp only [max_le_iff] at h'
    have he : floor m ≤ ε := (inv_le_comm₀ (radius_pos m) hε).mpr h'.1.2
    have hd : floor m ≤ (feedback x).det := (inv_le_comm₀ (radius_pos m) hx.det_pos).mpr h'.2.1
    refine ⟨m,h'.1.1,fun v => ?_,hd,?_,h'.2.2.2⟩
    · exact (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).trans (hq v)
    · rw [trace_adjugate hx.det_pos,mul_comm (radius m)]
      exact mul_le_mul_of_nonneg_left h'.2.2.1 hx.det_pos.le

/-- A null exceptional subset on every layer gives one exception valid at
all positive feedback states, without measurability of the bad set. -/
theorem null_of_layers (μ : Measure (State k n)) (B : Set (State k n))
    (h : ∀ m, μ (layer k n m ∩ B) = 0) :
    μ ({x : State k n | (feedback x).PosDef} ∩ B) = 0 := by
  rw [← iUnion_layer, iUnion_inter]
  exact measure_iUnion_null h

end HebbianEndpointLayers
