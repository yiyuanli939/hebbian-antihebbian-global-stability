import OMAStatements.S_aist_hebbian_antihebbian_global_stability
import HebbianCompactPaths

/-! The official equations on their raw phase space, for passage to complete
paths by translation. No extension of matrix inversion across the singular
boundary is required. -/

namespace HebbianPhysicalPath

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open scoped NNReal

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)

variable {k n : ℕ}

/-- Vector field on the coordinate product used by the official statement. -/
noncomputable def field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : State k n) : State k n :=
  (Matrix.of.symm (rhsW A (Matrix.of z.1) (Matrix.of z.2)),
   Matrix.of.symm (rhsM τ A (Matrix.of z.1) (Matrix.of z.2)))

theorem continuousAt_field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {z : State k n}
    (hM : (Matrix.of z.2).PosDef) : ContinuousAt (field τ A) z := by
  let N := Matrix (Fin k) (Fin k) ℝ
  let B := Matrix (Fin k) (Fin n) ℝ
  have hinv : ContinuousAt (Inv.inv : N → N) (Matrix.of z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hM.det_pos.ne')
  have hI : ContinuousAt (fun p : State k n => (Matrix.of p.2)⁻¹) z :=
    hinv.comp (f := fun p : State k n => Matrix.of p.2) (show ContinuousAt (fun p : State k n => Matrix.of p.2) z
      from continuous_snd.continuousAt)
  let poly (p : (B × N) × N) : B × N :=
    ((2 : ℝ) • (p.2 * p.1.1 * A - p.1.1),
      τ⁻¹ • (p.2 * p.1.1 * A * p.1.1ᵀ * p.2 - p.1.2))
  have hw : Continuous (fun p : (B × N) × N => p.1.1) := continuous_fst.fst
  have hm : Continuous (fun p : (B × N) × N => p.1.2) := continuous_fst.snd
  have hj : Continuous (fun p : (B × N) × N => p.2) := continuous_snd
  have ha : Continuous (fun _ : (B × N) × N => A) := continuous_const
  have hc : Continuous poly := by
    have hfirst := (((hj.matrix_mul hw).matrix_mul ha).sub hw).const_smul (2 : ℝ)
    have hsecond := (((((hj.matrix_mul hw).matrix_mul ha).matrix_mul
      hw.matrix_transpose).matrix_mul hj).sub hm).const_smul (τ⁻¹)
    exact hfirst.prodMk hsecond
  let paired (p : State k n) : (B × N) × N :=
    ((Matrix.of p.1, Matrix.of p.2), (Matrix.of p.2)⁻¹)
  have hpair : ContinuousAt paired z := continuousAt_id.prodMk hI
  exact hc.continuousAt.comp (f := paired) hpair

/-- The derivative of a paired official solution on any positive tail. -/
theorem derivative_on_tail {τ T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (h : IsSolution τ A W M)
    {t : ℝ} (ht : t ∈ Ici T) :
    HasDerivWithinAt (fun u => (W u, M u)) (field τ A (W t, M t)) (Ici T) t := by
  exact ((h t (hT.trans ht)).2.1.prodMk (h t (hT.trans ht)).2.2).mono (Ici_subset_Ici.mpr hT)

/-- Compact containment in the positive-definite domain supplies the
single Lipschitz constant needed for compactness of translated paths. -/
theorem lipschitz_tail {τ T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (h : IsSolution τ A W M)
    {K : Set (State k n)} (hc : IsCompact K)
    (hpd : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hr : ∀ t ∈ Ici T, (W t, M t) ∈ K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun u => (W u, M u)) (Ici T) :=
  HebbianCompactPaths.forward_lipschitz hc
    (fun z hz => (continuousAt_field τ A (hpd z hz)).continuousWithinAt)
    hr (fun _ ht => derivative_on_tail hT h ht)

end HebbianPhysicalPath
