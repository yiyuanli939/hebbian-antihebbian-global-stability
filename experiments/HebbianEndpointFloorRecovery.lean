import ClaudeHebbianEndgame
import HebbianEndpointFiniteGain
import HebbianEndpointScaledPath
import HebbianUniformBounds

/-! # Recovery of a physical feedback floor from one inverse trace visit

The estimates hold for the original independent coordinates of any endpoint
solution. All constants and the threshold time are explicit.
-/

namespace HebbianEndpointFloorRecovery

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat scaledField filterAt)
open HebbianEndpointTrueDivergence (inverseAt gramAt)
open HebbianEndpointFiniteGain (feedback defect)
open HebbianEndpointScaledPath (path oldTime)
variable {k n : ℕ}

/-- Euclidean operator norm of a positive definite matrix bounded by its trace,
in the unbundled vector coordinates used by the ODE. -/
theorem vector_square_le_trace_square {P : Mat k k} (hp : P.PosDef) (v : Fin k → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ P.trace ^ 2 * (v ⬝ᵥ v) := by
  have hF : (∑ i, ∑ j, P i j ^ 2) = (P*P).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).apply i j, sq]
  have hT : (P*P).trace ≤ P.trace ^ 2 := by
    rw [HebbianUniformBounds.isHermitian_trace_sq_eq_sum_eigenvalues_sq hp.isHermitian,
      hp.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (hp.eigenvalues_pos j).le
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P i) v
  rw [← Finset.sum_mul, hF] at hc
  have hv : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  simpa only [dotProduct, Matrix.mulVec, ← sq] using
    hc.trans (mul_le_mul_of_nonneg_right hT hv)

private theorem adjoint_pair (B : Mat k n) (v : Fin k → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ v) ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec B, dotProduct_comm]

private theorem scalar_herm (c : ℝ) : (c • (1 : Mat k k)).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (c • (1 : Mat k k))ᵀ = _
  simp

/-- Lower control of the defect converts a small inverse trace to a forcing floor. -/
theorem forcing_floor {A : Mat n n} (hA : A.PosSemidef) {z : State k n}
    (hN : (feedback z).PosDef) {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (hfloor : (A - ℓ • 1).PosSemidef) (hC : (defect z + a • 1).PosSemidef)
    (hH : a * (inverseAt z).trace ^ 2 ≤ 1/2) :
    (gramAt A z - (ℓ/2) • 1).PosSemidef := by
  let N := feedback z
  let P := inverseAt z
  let R := Matrix.of z.1
  let F := filterAt z
  have hP : P.PosDef := hN.inv
  have hPT : Pᵀ = P := (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).eq
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hN.isUnit
  have hi : P * (N*N) * P = 1 := by
    calc P * (N*N) * P = (P*N)*(N*P) := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [show P*N=1 from N.nonsing_inv_mul hd,
                       show N*P=1 from N.mul_nonsing_inv hd, Matrix.one_mul]
  have hGram : F * Fᵀ = 1 + P * defect z * P := by
    change (P*R)*(P*R)ᵀ = 1 + P*(R*Rᵀ - N*N)*P
    rw [Matrix.mul_sub, Matrix.sub_mul, hi, Matrix.transpose_mul, hPT]
    simp only [Matrix.mul_assoc]
    abel
  have hG (v : Fin k → ℝ) : (1/2:ℝ)*(v ⬝ᵥ v) ≤ v ⬝ᵥ ((F*Fᵀ) *ᵥ v) := by
    let w := P *ᵥ v
    have hquad := hC.dotProduct_mulVec_nonneg w
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hquad
    have hsq := vector_square_le_trace_square hP v
    change w ⬝ᵥ w ≤ (inverseAt z).trace ^ 2 * (v ⬝ᵥ v) at hsq
    have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    rw [hGram, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, adjoint_pair P, hPT, ← Matrix.mulVec_mulVec]
    change _ ≤ v ⬝ᵥ v + w ⬝ᵥ (defect z *ᵥ w)
    linarith [mul_le_mul_of_nonneg_left hsq ha,
      (mul_le_mul_of_nonneg_right hH hv : (a * _ ^ 2) * _ ≤ _)]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (Matrix.isHermitian_iff_isSymm.mpr
      (HebbianEndpointTrueDivergence.gram_symm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) z)).sub
        (scalar_herm _)
  · intro v
    let x := Fᵀ *ᵥ v
    have hx := hfloor.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hx ⊢
    have hxx : v ⬝ᵥ ((F*Fᵀ) *ᵥ v) = x ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec, adjoint_pair]
    change _ ≤ v ⬝ᵥ ((F*A*Fᵀ) *ᵥ v)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, adjoint_pair, ← Matrix.mulVec_mulVec]
    change _ ≤ x ⬝ᵥ (A *ᵥ x)
    have hg := hG v
    rw [hxx] at hg
    linarith [mul_le_mul_of_nonneg_left hg hℓ]

/-- A single visit on a genuine scaled orbit gives a floor at every scaled time v ≥ 2s₀. -/
theorem scaled_floor {A : Mat n n} (hA : A.PosSemidef) {z : ℝ → State k n}
    (hz : ∀ t ≥ 1, HasDerivWithinAt z (scaledField A (z t)) (Ici 1) t)
    (hN : ∀ t ≥ 1, (feedback (z t)).PosDef)
    {a ℓ u s₀ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hfloor : (A - ℓ • 1).PosSemidef)
    (hC : (defect (z 1) + a • 1).PosSemidef) (hsmall : a*u^2 ≤ 1/2)
    (hs₀ : 1 ≤ s₀) (hvisit : (inverseAt (z s₀)).trace ≤ u)
    {v : ℝ} (hv : 2*s₀ ≤ v) :
    (feedback (z v) - (v*(ℓ/4)) • 1).PosSemidef := by
  let H (s : ℝ) := (inverseAt (z s)).trace
  let H' (s : ℝ) := -((inverseAt (z s)*inverseAt (z s))*gramAt A (z s)).trace
  have hsA := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hN' (t : ℝ) (ht : 1 ≤ t) := HebbianEndpointFiniteGain.feedback_derivative hsA (hz t ht)
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivWithinAt H (H' t) (Ici 1) t := by
    simpa only [H,H',inverseAt,feedback,pow_two] using
      HebbianInverseTraceDerivative.inverse_trace_deriv_within (hN' t ht) (hN t ht).det_pos.ne'
  have hmono : MonotoneOn (fun t => -H t) (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (hd t ht).neg.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).neg.mono interior_subset)
    intro t ht
    simpa only [H', neg_neg] using
      HebbianEndpointFiniteGain.trace_rate_nonneg hA (hN t (interior_subset ht))
  have hQ (t : ℝ) (ht : s₀ ≤ t) : (gramAt A (z t) - (ℓ/2) • 1).PosSemidef := by
    have h1 := hs₀.trans ht
    have hpath (s : ℝ) (hs : s ∈ Icc 1 t) := (hz s hs.1).mono (Icc_subset_Ici_self : Icc 1 t ⊆ Ici 1)
    have hconst := (HebbianEndpointCutoffInvariants.packed_invariants (χ := fun _ => 1)
      hA (hN 1 le_rfl) (fun _ _ => zero_le_one)
      (fun s hs => by simpa only [one_smul] using hpath s hs) (right_mem_Icc.mpr h1)).2.2
    change defect (z t) = defect (z 1) at hconst
    have hh : H t ≤ u := (neg_le_neg_iff.mp (hmono hs₀ h1 ht)).trans hvisit
    have hnn : 0 ≤ H t := (hN t h1).inv.posSemidef.trace_nonneg
    exact forcing_floor hA (hN t h1) ha hℓ hfloor (hconst ▸ hC)
      ((mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hh) ha).trans hsmall)
  let D : Mat k k := (ℓ/2) • 1
  have ht₀ : s₀ ≤ v := by linarith
  have hinc := HebbianEndpointCutoffInvariants.psd_increment
    (N := fun t => feedback (z t) - t • D) (V := fun t => gramAt A (z t) - D)
    (a := s₀) (b := v)
    (fun t ht i j => by
      have hn := (hN' t (hs₀.trans ht.1) i j).mono (show Icc s₀ v ⊆ Ici 1 from
        fun _ h => hs₀.trans h.1)
      have he := ((hasDerivWithinAt_id t (Icc s₀ v)).mul_const (D i j))
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Pi.sub_def, id_eq, one_mul] using! hn.sub he)
    (fun t ht => hQ t ht.1) (right_mem_Icc.mpr ht₀)
  have hn := (hN s₀ hs₀).posSemidef
  have hx : 0 ≤ (v-s₀)*(ℓ/2)-v*(ℓ/4) := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) hℓ]
  convert (hinc.add hn).add ((PosSemidef.one (n := Fin k)).smul hx) using 1
  ext i j
  simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The endpoint hypothesis in the official ODE yields a physical-time floor from a single visit. -/
theorem physical_tail {A : Mat n n} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) (hA : A.PosSemidef) {a ℓ u s₀ : ℝ}
    (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hfloor : (A-ℓ • 1).PosSemidef)
    (hC : (defect (path W M 1) + a • 1).PosSemidef) (hsmall : a*u^2 ≤ 1/2)
    (hs₀ : 1 ≤ s₀) (hvisit : (inverseAt (path W M s₀)).trace ≤ u)
    {t : ℝ} (ht : Real.log (2*s₀)/2 ≤ t) :
    (Matrix.of (M t) - (ℓ/4) • 1).PosSemidef := by
  let T := Real.log (2*s₀)/2
  change T ≤ t at ht
  let v := Real.exp (2*t)
  have hv : 2*s₀ ≤ v := by
    calc 2*s₀ = Real.exp (Real.log (2*s₀)) := (Real.exp_log (by linarith)).symm
         _ ≤ Real.exp (2*t) := Real.exp_le_exp.mpr (by dsimp only [T] at ht; linarith)
  have hp := scaled_floor hA (fun s hs => HebbianEndpointScaledPath.hasDerivWithinAt_path sol hs)
    (fun s hs => HebbianEndpointScaledPath.feedback_posDef sol hs) ha hℓ.le hfloor hC hsmall hs₀ hvisit hv
  have ho : oldTime v = t := by simp [oldTime,v]
  have h1 : 1 ≤ v := by linarith
  have hu := HebbianEndpointScaledPath.unpack_feedback sol h1
  change feedback (path W M v) = v • Matrix.of (M (oldTime v)) at hu
  rw [hu, ho] at hp
  have hvpos : 0 < v := Real.exp_pos _
  have h := hp.smul (inv_pos.mpr hvpos).le
  simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hvpos.ne', one_smul, one_mul,
    ← mul_assoc] using h

/-- The single-visit criterion in the form consumed by the endgame. -/
theorem physical_floor {A : Mat n n} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) (hA : A.PosSemidef) {a ℓ u s₀ : ℝ}
    (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hfloor : (A-ℓ • 1).PosSemidef)
    (hC : (defect (path W M 1) + a • 1).PosSemidef) (hsmall : a*u^2 ≤ 1/2)
    (hs₀ : 1 ≤ s₀) (hvisit : (inverseAt (path W M s₀)).trace ≤ u) :
    ClaudeHebbianEndgame.HasFloor M :=
  ⟨ℓ/4, by positivity, Real.log (2*s₀)/2,
    div_nonneg (Real.log_nonneg (by linarith)) zero_le_two,
    fun _ ht => physical_tail sol hA ha hℓ hfloor hC hsmall hs₀ hvisit ht⟩

end HebbianEndpointFloorRecovery
