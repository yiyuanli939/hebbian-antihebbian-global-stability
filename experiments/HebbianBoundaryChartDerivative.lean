import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.Linarith

/-! Kernel of the reconstruction differential on the positive side of the
mixed-rank chart. Matrix blocks may have repeated eigenvalues; separation
is required only between the two clusters. -/

namespace HebbianBoundaryChartDerivative

open Matrix
variable {r q n : ℕ}

/-- An intertwiner between disjoint symmetric spectra vanishes. -/
theorem sylvester_kernel {B : Matrix (Fin r) (Fin r) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hB : B.IsHermitian) (hD : D.IsHermitian)
    (hgap : ∀ i j, hB.eigenvalues i ≠ hD.eigenvalues j)
    {U : Matrix (Fin r) (Fin q) ℝ} (h : B*U-U*D=0) : U=0 := by
  let S : Matrix (Fin q) (Fin q) ℝ := hD.eigenvectorUnitary
  have hc (j : Fin q) : U *ᵥ S.col j = 0 := by
    let e := hD.eigenvalues j
    have hs : e ∉ spectrum ℝ B := by
      rw [hB.spectrum_real_eq_range_eigenvalues]
      rintro ⟨i,hi⟩
      exact hgap i j hi
    have hi : IsUnit ((e • (1 : Matrix (Fin r) (Fin r) ℝ))-B) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hs
    have hev : D *ᵥ S.col j = e • S.col j := hD.mulVec_eigenvectorBasis j
    apply Matrix.mulVec_injective_iff_isUnit.mpr hi
    rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, sub_eq_zero.mp h, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul,
      sub_self]
  have heq : U*S=0 := by
    ext i j
    exact congrFun (hc j) i
  have hs : S * star S = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  calc U = U * (S*star S) := by rw [hs, Matrix.mul_one]
       _ = 0 := by rw [← Matrix.mul_assoc, heq, Matrix.zero_mul]

/-- Each right-hand side determines a unique inter-cluster frame block. -/
theorem sylvester_unique {B : Matrix (Fin r) (Fin r) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hB : B.IsHermitian) (hD : D.IsHermitian)
    (hgap : ∀ i j, hB.eigenvalues i ≠ hD.eigenvalues j)
    (Y : Matrix (Fin r) (Fin q) ℝ) :
    ∃! U : Matrix (Fin r) (Fin q) ℝ, B * U - U * D = Y := by
  let L := mulLeftLinearMap (Fin q) ℝ B - mulRightLinearMap (Fin r) ℝ D
  have hL : Function.Injective L := by
    intro U V he
    apply sub_eq_zero.mp
    apply sylvester_kernel hB hD hgap
    change L (U - V) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨U, hU⟩ := LinearMap.surjective_of_injective hL Y
  exact ⟨U, hU, fun V hV => hL (hV.trans hU.symm)⟩

/-- In the trace-one shape chart, a zero small-block variation fixes both
scale and shape at every positive scale. -/
theorem shape_kernel {d dd : ℝ} {P dP : Matrix (Fin q) (Fin q) ℝ}
    (hd : 0 < d) (hP : P.trace = 1) (hT : dP.trace = 0)
    (hz : dd • P + d • dP = 0) : dd = 0 ∧ dP = 0 := by
  have h := congrArg Matrix.trace hz
  have hs : dd=0 := by
    simpa only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero, hP, hT, smul_eq_mul,
      mul_one, mul_zero, add_zero] using h
  refine ⟨hs, ?_⟩
  rw [hs,zero_smul,zero_add] at hz
  exact (smul_eq_zero.mp hz).resolve_left hd.ne'

/-- Body-frame differential of Q diag(B,D) Qᵀ; Ω = Qᵀ δQ. -/
noncomputable def feedbackVariation (B dB Kr : Matrix (Fin r) (Fin r) ℝ)
    (D dD Kq : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin r) (Fin q) ℝ) :
    Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ :=
  let O := fromBlocks Kr (-U) Uᵀ Kq
  let J := fromBlocks B 0 0 D
  fromBlocks dB 0 0 dD + O*J - J*O

/-- Body-frame differential of Q (X; Df), with the same frame variation. -/
noncomputable def weightVariation (Kr : Matrix (Fin r) (Fin r) ℝ)
    (D dD Kq : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin r) (Fin q) ℝ)
    (X dX : Matrix (Fin r) (Fin n) ℝ) (f df : Matrix (Fin q) (Fin n) ℝ) :
    Matrix (Fin r ⊕ Fin q) (Fin n) ℝ :=
  fromRows dX (dD*f+D*df) + fromBlocks Kr (-U) Uᵀ Kq * fromRows X (D*f)

/-- For a section whose off-diagonal frame differential is injective,
the two body-frame variations determine all chart tangent variables.
No diagonal frame terms are assumed zero away from the chart origin.
The inputs T,R,S are the three linear frame-block maps at the chart point. -/
theorem chart_kernel
    (T : Matrix (Fin q) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin q) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (S : Matrix (Fin q) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ)
    (hT : Function.Injective T)
    {B dB : Matrix (Fin r) (Fin r) ℝ} {P dP : Matrix (Fin q) (Fin q) ℝ}
    {d dd : ℝ} {z : Matrix (Fin q) (Fin r) ℝ}
    {X dX : Matrix (Fin r) (Fin n) ℝ} {f df : Matrix (Fin q) (Fin n) ℝ}
    (hd : 0 < d) (hP : P.PosDef) (htr : P.trace=1) (htr' : dP.trace=0)
    (hB : B.IsHermitian)
    (hgap : ∀ i j, (hP.smul hd).isHermitian.eigenvalues j < hB.eigenvalues i)
    (hM : feedbackVariation B dB (R z) (d • P) (dd • P + d • dP) (S z) (T z) = 0)
    (hW : weightVariation (R z) (d • P) (dd • P + d • dP) (S z) (T z) X dX f df = 0) :
    z=0 ∧ dB=0 ∧ dd=0 ∧ dP=0 ∧ dX=0 ∧ df=0 := by
  have hoff : B * T z - T z * (d • P) = 0 := by
    ext i j
    have hh := congrArg (fun L : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ =>
      L (Sum.inl i) (Sum.inr j)) hM
    simp only [feedbackVariation, Matrix.fromBlocks_multiply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      add_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply] at hh
    simp only [Matrix.sub_apply, Matrix.zero_apply]
    linarith
  have hz := sylvester_kernel hB (hP.smul hd).isHermitian (fun i j => (hgap i j).ne') hoff
  have hz' : z=0 := hT (hz.trans (map_zero T).symm)
  subst z
  simp only [feedbackVariation, map_zero, neg_zero, Matrix.transpose_zero, Matrix.fromBlocks_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero] at hM
  have hparts := Matrix.fromBlocks_inj.mp (hM.trans Matrix.fromBlocks_zero.symm)
  obtain ⟨hdd,hdP⟩ := shape_kernel hd htr htr' hparts.2.2.2
  subst dd
  subst dP
  simp only [weightVariation, map_zero, neg_zero, Matrix.transpose_zero, Matrix.fromBlocks_zero,
    zero_smul, smul_zero, zero_add, Matrix.zero_mul, add_zero] at hW
  have hw := Matrix.fromRows_inj (hW.trans Matrix.fromRows_zero.symm)
  have hD := Matrix.mulVec_injective_iff_isUnit.mpr (hP.smul hd).isUnit
  have hdf : df=0 := by
    ext i j
    have hcol : (d • P) *ᵥ df.col j = 0 := congrArg (fun V => V.col j) hw.2
    have := hD (hcol.trans (Matrix.mulVec_zero _).symm)
    exact congrFun this i
  exact ⟨rfl,hparts.1,rfl,rfl,hw.1,hdf⟩

#print axioms sylvester_kernel
#print axioms sylvester_unique
#print axioms shape_kernel
#print axioms chart_kernel

end HebbianBoundaryChartDerivative
