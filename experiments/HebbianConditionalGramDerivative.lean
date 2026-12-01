import HebbianEigenvolume
import HebbianConditionalGram
import Mathlib.Analysis.Matrix.Order

/-! Jacobi's formula and trace comparison for the conditional Gram matrix.
The rectangular tangent space may retain its product index throughout. -/
namespace HebbianConditionalGramDerivative

open Matrix Set
open scoped MatrixOrder
variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Jacobi's left-multiplication identity on arbitrary finite matrix indices. -/
theorem det_deriv_of_left_mul {G : ℝ → Matrix ι ι ℝ} {L : Matrix ι ι ℝ} {I : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun s => G s i j) ((L * G t) i j) I t) :
    HasDerivWithinAt (fun s => (G s).det) (L.trace * (G t).det) I t := by
  classical
  let e := (Fintype.equivFin ι).symm
  have htrace : (L.submatrix e e).trace = L.trace := e.sum_comp (fun i => L i i)
  have hnew := HebbianEigenvolume.det_deriv_of_left_mul
    (B := fun s => (G s).submatrix e e) (L := L.submatrix e e) (s := I) (t := t)
    (fun i j => by rw [Matrix.submatrix_mul_equiv]; exact h (e i) (e j))
  simpa only [Matrix.det_submatrix_equiv_self,htrace] using hnew

/-- The one-sided logarithmic derivative of a positive Gram determinant. -/
theorem log_det_gram {G : ℝ → Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {I : Set ℝ} {t : ℝ}
    (hg : (G t).PosDef) (hd : ∀ i j, HasDerivWithinAt (fun s => G s i j) (V i j) I t) :
    HasDerivWithinAt (fun s => Real.log (G s).det) (((G t)⁻¹ * V).trace) I t := by
  have hi := Matrix.nonsing_inv_mul (G t) ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  have h := det_deriv_of_left_mul (G := G) (L := V * (G t)⁻¹) (I := I) (t := t)
    (fun i j => by rw [Matrix.mul_assoc,hi,Matrix.mul_one]; exact hd i j)
  apply (h.log hg.det_pos.ne').congr_deriv
  rw [mul_div_cancel_right₀ _ hg.det_pos.ne',Matrix.trace_mul_comm]

omit [DecidableEq ι] in
/-- The upper Gram comparison follows directly from the tangent Gram
definition, including when the symmetric-output tangent is rectangular. -/
theorem gram_dominated [Fintype η] (τ : ℝ) (hτ : 0 ≤ τ) (X : Matrix ι ι ℝ) (Y : Matrix η ι ℝ) :
    (Xᵀ*X-(Xᵀ*X-τ • (Yᵀ*Y))).PosSemidef := by
  rw [sub_sub_cancel]
  have hy : (Yᵀ*Y).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Y
  exact hy.smul hτ

private theorem psd_product {U V : Matrix ι ι ℝ} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    0 ≤ (U*V).trace := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu.nonneg
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (hv.mul_mul_conjTranspose_same C).trace_nonneg

/-- Congruence by B and cyclicity of trace convert the inverse-Gram
comparison into the Hilbert--Schmidt norm contribution, for rectangular B. -/
theorem projected_trace_lower {G X : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    (hi : (X*G⁻¹*Xᵀ-1).PosSemidef) :
    (Bᵀ*B).trace ≤ (G⁻¹*((B*X)ᵀ*(B*X))).trace := by
  have hp := (hi.mul_mul_conjTranspose_same B).trace_nonneg
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,Matrix.trace_sub,sub_nonneg] at hp
  have he : (G⁻¹*((B*X)ᵀ*(B*X))).trace = (B*(X*G⁻¹*Xᵀ)*Bᵀ).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (G⁻¹*(B*X)ᵀ)]
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm Bᵀ]
  exact hp

/-- Trace of the differential Loewner bound. The hypotheses are pointwise at
a single time; no derivative of the projection encoded by B is needed. -/
theorem pointwise_rate {G V X : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hg : G.PosDef) (hi : (X*G⁻¹*Xᵀ-1).PosSemidef)
    (hd : (V + (4:ℝ) • G - (4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef) :
    4*ℓ*(Bᵀ*B).trace ≤ (G⁻¹*V).trace + 4*(Fintype.card ι : ℝ) := by
  have h := psd_product hg.inv.posSemidef hd
  have hG := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,hG,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left (projected_trace_lower B hi) (by positivity : 0 ≤ 4*ℓ)).trans
    (sub_nonneg.mp h)

/-- The complete one-time Gram estimate, with arbitrary finite rectangular
indices and the differential inequality expressed in the Loewner order. -/
theorem conditional_gram_estimate {G : ℝ → Matrix ι ι ℝ} {V X : Matrix ι ι ℝ}
    {B : Matrix κ ι ℝ} {ℓ : ℝ} {I : Set ℝ} {t : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : (G t).PosDef) (hX : (Xᵀ*X-G t).PosSemidef)
    (hG : ∀ i j, HasDerivWithinAt (fun s => G s i j) (V i j) I t)
    (hd : (V + (4:ℝ) • G t - (4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef) :
    HasDerivWithinAt (fun s => Real.log (G s).det) (((G t)⁻¹ * V).trace) I t ∧
    4*ℓ*(Bᵀ*B).trace ≤ ((G t)⁻¹ * V).trace + 4*(Fintype.card ι : ℝ) ∧
    Real.sqrt (G t).det ≤ |X.det| :=
  ⟨log_det_gram hg hG,pointwise_rate hℓ hg (HebbianConditionalGram.weighted_inverse_lower hg hX) hd,
    HebbianConditionalGram.sqrt_det_le_abs_det hg hX⟩

/-- Integrate a scalar lower bound for the intrinsic Gram trace.
This also applies when a single instantaneous direction supplies the bound. -/
theorem finite_time_det_of_trace {a b : ℝ} (hab : a ≤ b)
    {G V X : ℝ → Matrix ι ι ℝ}
    (hinit : (G a).det = 1) (hg : ∀ t ∈ Icc a b, (G t).PosDef)
    (hX : ((X b)ᵀ*X b-G b).PosSemidef)
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc a b) t)
    {q : ℝ → ℝ} (hq : MeasureTheory.IntegrableOn q (Icc a b))
    (hminor : ∀ t ∈ Ioo a b, 2*q t ≤ ((G t)⁻¹*V t).trace) :
    Real.exp (∫ t in a..b, q t) ≤ |(X b).det| := by
  let f := fun t => Real.log (G t).det / 2
  let df := fun t => ((G t)⁻¹ * V t).trace / 2
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt f (df t) (Icc a b) t :=
    (log_det_gram (hg t ht) (hG t ht)).div_const 2
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (g := f) (g' := df) (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => ((hf t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hq (fun t ht => by
      dsimp only [df]
      linarith only [hminor t ht])
  have he : Real.exp (Real.log (G b).det / 2) = Real.sqrt (G b).det := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (hg b (right_mem_Icc.mpr hab)).det_pos]
    congr 1
    ring
  calc Real.exp (∫ t in a..b, q t) ≤ Real.exp (Real.log (G b).det / 2) :=
         Real.exp_le_exp.mpr (by simpa only [f,hinit,Real.log_one,zero_div,sub_zero] using hi)
       _ = Real.sqrt (G b).det := he
       _ ≤ |(X b).det| := HebbianConditionalGram.sqrt_det_le_abs_det (hg b (right_mem_Icc.mpr hab)) hX

/-- Integrated conditional Jacobian growth for any integrable minorant of
the gain. In particular, the pointwise comparison operator B may vary with
time without being differentiable or measurable. -/
theorem finite_time_det_lower {a b ℓ : ℝ} (hab : a ≤ b) (hℓ : 0 ≤ ℓ)
    {G V X : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix κ ι ℝ}
    (hinit : (G a).det = 1) (hg : ∀ t ∈ Icc a b, (G t).PosDef)
    (hX : ∀ t ∈ Icc a b, ((X t)ᵀ*X t-G t).PosSemidef)
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, (V t + (4:ℝ) • G t - (4*ℓ) •
      ((B t*X t)ᵀ*(B t*X t))).PosSemidef)
    {q : ℝ → ℝ} (hq : MeasureTheory.IntegrableOn q (Icc a b))
    (hminor : ∀ t ∈ Ioo a b,
      2*q t ≤ 4*ℓ*((B t)ᵀ*B t).trace - 4*(Fintype.card ι : ℝ)) :
    Real.exp (∫ t in a..b, q t) ≤ |(X b).det| := by
  apply finite_time_det_of_trace hab hinit hg (hX b (right_mem_Icc.mpr hab)) hG hq
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have h := (conditional_gram_estimate hℓ (hg t ht') (hX t ht') (hG t ht') (hd t ht')).2.1
  linarith only [hminor t ht,h]

/-- The physical application uses a continuous inverse trace H and compares
the resulting expression with its independently proved asymptotic growth. -/
theorem finite_time_inverse_trace {b g d : ℝ} (hb : 0 ≤ b)
    {G V X : ℝ → Matrix ι ι ℝ} {H : ℝ → ℝ}
    (hinit : (G 0).det = 1) (hg : ∀ t ∈ Icc 0 b, (G t).PosDef)
    (hX : ((X b)ᵀ*X b-G b).PosSemidef)
    (hG : ∀ t ∈ Icc 0 b, ∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc 0 b) t)
    (hH : ContinuousOn H (Icc 0 b))
    (hrate : ∀ t ∈ Ioo 0 b, 2*(g*H t-d) ≤ ((G t)⁻¹*V t).trace) :
    Real.exp (-d*b + g*(∫ t in 0..b, H t)) ≤ |(X b).det| := by
  let q := fun t => g * H t - d
  have hq : ContinuousOn q (Icc 0 b) := (continuousOn_const.mul hH).sub continuousOn_const
  have hh := finite_time_det_of_trace (X := X) hb hinit hg hX hG (hq.integrableOn_compact isCompact_Icc) hrate
  have hi : (∫ t in 0..b, q t) = -d*b + g*(∫ t in 0..b, H t) := by
    have hf : ContinuousOn (fun t => g*H t) (Icc 0 b) := continuousOn_const.mul hH
    change (∫ t in 0..b, g*H t-d) = _
    rw [intervalIntegral.integral_sub (f := fun t => g*H t) (g := fun _ => d)
      (hf.intervalIntegrable_of_Icc hb) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  rwa [hi] at hh

#print axioms finite_time_det_of_trace
#print axioms finite_time_inverse_trace
#print axioms conditional_gram_estimate
#print axioms finite_time_det_lower
#print axioms det_deriv_of_left_mul
#print axioms log_det_gram
#print axioms gram_dominated
#print axioms projected_trace_lower
#print axioms pointwise_rate

end HebbianConditionalGramDerivative
