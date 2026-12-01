import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! # The conditional rectangular Jacobian sees all directions of ker F
At each fixed time the orthogonal projection onto the current kernel is
constructed afresh. No temporal regularity of its rank or basis is needed. -/

namespace HebbianConditionalKernelTrace

open Matrix
open scoped Kronecker

variable {k n : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
abbrev Index (k n : ℕ) := Fin k × Fin n

/-- Coordinate matrix of H ↦ P H Q in the orthonormal matrix-unit basis. -/
noncomputable def leftRight (P : Mat k k) (Q : Mat n n) :
    Matrix (Index k n) (Index k n) ℝ := P ⊗ₖ Qᵀ

/-- One column is obtained by applying H ↦ P H Q to the corresponding
physical matrix unit. Thus the following trace really is a Frobenius
Hilbert–Schmidt trace. -/
theorem leftRight_column (P : Mat k k) (Q : Mat n n) (i : Fin k) (j : Fin n)
    (a : Fin k) (b : Fin n) :
    leftRight P Q (a,b) (i,j) = (P * single i j (1:ℝ) * Q) a b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp only [mul_single_apply_same,mul_one]
    rfl
  · intro l _ hlj
    rw [mul_single_apply_of_ne (1:ℝ) i j a l hlj P,zero_mul]
  · simp

/-- Product coordinates flatten a physical variation in the same convention
as leftRight. The formula applies to general variations, not only units. -/
def flatten (H : Mat k n) (ij : Index k n) : ℝ := H ij.1 ij.2

theorem leftRight_mulVec (P : Mat k k) (Q : Mat n n) (H : Mat k n) :
    (leftRight P Q) *ᵥ flatten H = flatten (P*H*Q) := by
  funext ⟨i,j⟩
  rw [Matrix.mul_assoc]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,leftRight,Matrix.kronecker_apply,
    Matrix.transpose_apply,flatten,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem flatten_sq (H : Mat k n) : flatten H ⬝ᵥ flatten H = (H*Hᵀ).trace := by
  simp only [dotProduct,flatten,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.transpose_apply]

theorem hs_trace (P : Mat k k) {Q : Mat n n} (hs : Qᵀ=Q) (hi : Q*Q=Q) :
    ((leftRight P Q)ᵀ * leftRight P Q).trace = (Pᵀ * P).trace * Q.trace := by
  have htr : (leftRight P Q)ᵀ = Pᵀ ⊗ₖ Q := by
    ext ⟨i,j⟩ ⟨a,b⟩
    rfl
  rw [htr,leftRight,hs,← Matrix.mul_kronecker_mul,hi,Matrix.trace_kronecker]

/-- The orthogonal projection onto the exact kernel of an arbitrary, possibly
rank-deficient rectangular filter. It has trace equal to its full nullity. -/
theorem exists_kernel_projection (F : Mat k n) :
    ∃ Q : Mat n n, F*Q = 0 ∧ Qᵀ = Q ∧ Q*Q = Q ∧
      Q.trace = (Module.finrank ℝ (LinearMap.ker F.toEuclideanLin) : ℝ) ∧
      (n : ℝ) - k ≤ Q.trace := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c := EuclideanSpace.basisFun (Fin k) ℝ
  let f := F.toEuclideanLin
  let K := LinearMap.ker f
  let q := K.starProjection.toLinearMap
  let Q := LinearMap.toMatrix b.toBasis b.toBasis q
  have hq : LinearMap.IsProj K q :=
    ⟨fun x => K.starProjection_apply_mem x, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have htr : Q.trace = (Module.finrank ℝ K : ℝ) := by
    rw [← hq.trace]
    exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis q).symm
  refine ⟨Q,?_,?_,?_,htr,?_⟩
  · have he : LinearMap.toMatrix b.toBasis c.toBasis f = F :=
      LinearMap.toMatrix_toLin _ _ _
    have hz : f.comp q = 0 := LinearMap.ext fun x => hq.map_mem x
    rw [← he,show Q = LinearMap.toMatrix b.toBasis b.toBasis q from rfl,
      ← LinearMap.toMatrix_comp b.toBasis b.toBasis c.toBasis, hz,map_zero]
  · have h := LinearMap.toMatrix_adjoint b b q
    rw [K.starProjection_isSymmetric.adjoint_eq, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.symm
  · have hz : q.comp q = q := LinearMap.ext fun x => hq.map_id _ (hq.map_mem x)
    change LinearMap.toMatrix b.toBasis b.toBasis q * LinearMap.toMatrix b.toBasis b.toBasis q = _
    rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,hz]
  · rw [htr]
    have hn := f.finrank_range_add_finrank_ker
    have hk := f.range.finrank_le
    simp only [finrank_euclideanSpace_fin] at hn hk
    have hnat : n ≤ Module.finrank ℝ K + k := by dsimp only [K]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)

/-- Every moving kernel contributes at least n−k full input directions
to the Hilbert–Schmidt trace of left multiplication by P. -/
theorem exists_hs_lower (F : Mat k n) (P : Mat k k) :
    ∃ Q : Mat n n, F*Q = 0 ∧ Qᵀ=Q ∧ Q*Q=Q ∧
      ((n : ℝ)-k) * (Pᵀ*P).trace ≤ ((leftRight P Q)ᵀ*leftRight P Q).trace := by
  obtain ⟨Q,hF,hs,hi,_,ht⟩ := exists_kernel_projection F
  refine ⟨Q,hF,hs,hi,?_⟩
  rw [hs_trace P hs hi,mul_comm ((n : ℝ)-k)]
  exact mul_le_mul_of_nonneg_left ht
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg)

open scoped MatrixOrder

/-- No canonical square root is needed; every factor of the inverse feedback
has exactly the same Hilbert–Schmidt contribution. -/
theorem exists_feedback_factor {M : Mat k k} (hm : M.PosDef) :
    ∃ P : Mat k k, Pᵀ * P = M⁻¹ := by
  obtain ⟨P,hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.inv.posSemidef.nonneg
  exact ⟨P,by simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    using hP.symm⟩

private theorem psd_pair_trace {M C : Mat k k} (hm : M.PosSemidef) (hc : C.PosSemidef) :
    0 ≤ (M*C).trace := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [hU, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
  exact (hc.mul_mul_conjTranspose_same U).trace_nonneg

/-- The pointwise energy lower bound for any tangent direction. The symmetric
feedback variation Y may depend arbitrarily on that direction. -/
theorem projected_drive {A : Mat n n} {M P Y : Mat k k} {F D X : Mat k n} {Q : Mat n n}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hA : (A-ℓ • 1).PosSemidef) (hm : M.PosDef)
    (hP : Pᵀ*P=M⁻¹) (hs : Qᵀ=Q) (hi : Q*Q=Q) (hF : F*Q=0) (hx : X=M*D+Y*F) :
    ℓ * ((P*X*Q)*(P*X*Q)ᵀ).trace ≤ (M*(D*A*Dᵀ)).trace := by
  have hp : (1-Q).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1-Q)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,
      Matrix.transpose_one,hs,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      hi,sub_self,sub_zero] using h
  have hAQ : (A-ℓ • Q).PosSemidef := by
    convert (hA.add (hp.smul hℓ)) using 1
    rw [smul_sub]
    abel
  have hcong : (D*(A-ℓ • Q)*Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAQ.mul_mul_conjTranspose_same D
  have henergy := psd_pair_trace hm.posSemidef hcong
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,sub_nonneg] at henergy
  have hXQ : P*X*Q=(P*M)*(D*Q) := by
    rw [hx,Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_assoc,hF,Matrix.mul_zero,add_zero]
  have hTM : (P*M)ᵀ*(P*M)=M := by
    calc (P*M)ᵀ*(P*M) = M*(Pᵀ*P)*M := by
           simp only [Matrix.transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hm.isHermitian).eq,Matrix.mul_assoc]
         _ = M := by rw [hP,M.mul_nonsing_inv ((M.isUnit_iff_isUnit_det).mp hm.isUnit),Matrix.one_mul]
  have hDQ : (D*Q)*(D*Q)ᵀ=D*Q*Dᵀ := by
    calc (D*Q)*(D*Q)ᵀ = D*(Q*Q)*Dᵀ := by simp only [Matrix.transpose_mul,hs,Matrix.mul_assoc]
         _ = _ := by rw [hi]
  have he : ((P*X*Q)*(P*X*Q)ᵀ).trace = (M*(D*Q*Dᵀ)).trace := by
    rw [hXQ]
    calc
      _ = ((P*M)*((D*Q)*(D*Q)ᵀ)*(P*M)ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle (P*M) _ (P*M)ᵀ,hTM,hDQ]
  exact he ▸ henergy

/-- A single instantaneous choice works for every initial variation, with
both the energy estimate and the trace involving the true M⁻¹. -/
theorem kernel_drive_and_trace {A : Mat n n} {M : Mat k k} (F : Mat k n)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hA : (A-ℓ • 1).PosSemidef) (hm : M.PosDef) :
    ∃ (P : Mat k k) (Q : Mat n n), Pᵀ*P=M⁻¹ ∧ F*Q=0 ∧ Qᵀ=Q ∧ Q*Q=Q ∧
      ((n:ℝ)-k)*M⁻¹.trace ≤ ((leftRight P Q)ᵀ*leftRight P Q).trace ∧
      ∀ (X D : Mat k n) (Y : Mat k k), X=M*D+Y*F →
        ℓ*((P*X*Q)*(P*X*Q)ᵀ).trace ≤ (M*(D*A*Dᵀ)).trace := by
  obtain ⟨P,hP⟩ := exists_feedback_factor hm
  obtain ⟨Q,hF,hs,hi,ht⟩ := exists_hs_lower F P
  rw [hP] at ht
  exact ⟨P,Q,hP,hF,hs,hi,ht,fun _ _ _ hx => projected_drive hℓ hA hm hP hs hi hF hx⟩

end HebbianConditionalKernelTrace
