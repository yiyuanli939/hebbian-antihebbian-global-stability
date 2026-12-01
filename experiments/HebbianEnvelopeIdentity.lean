import Mathlib

/-!
Exact matrix completion for the Hebbian envelope residual. The two inverse
pairs need not commute with each other. Transpose, positivity and spectral
assumptions are unnecessary for the identities in this file.
-/

namespace HebbianEnvelope

open Matrix

/-- The mixed terms in the reciprocal-matrix square cancel by the two
two-sided inverse identities. -/
theorem reciprocal_square {R : Type*} [Ring R] (M T H K : R)
    (hHM : H * M = 1) (hMH : M * H = 1)
    (hKT : K * T = 1) (hTK : T * K = 1) :
    (H - K) * (M + T) * (H - K) = K * M * K + H * T * H - H - K := by
  have hcancel : (H - K) * (M + T) = H * T - K * M := by
    rw [sub_mul, mul_add, mul_add, hHM, hKT]
    abel
  rw [hcancel, sub_mul, mul_sub, mul_sub]
  rw [mul_assoc H T K, hTK, mul_one, mul_assoc K M H, hMH, mul_one]
  abel

/-- With S = T³, the residual F = M − HSH has this exact pairing with
the displacement M − T. -/
theorem trace_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M T H K : Matrix ι ι ℝ)
    (hHM : H * M = 1) (hMH : M * H = 1)
    (hKT : K * T = 1) (hTK : T * K = 1) :
    trace ((M - H * T^3 * H) * (M - T)) =
      trace ((M - T) * (M - T)) +
      trace (T^3 * ((H - K) * (M + T) * (H - K))) := by
  have hSK : T^3 * K = T^2 := by
    calc
      T^3 * K = T^2 * (T * K) := by rw [← mul_assoc, ← pow_succ]
      _ = T^2 := by rw [hTK, mul_one]
  have hKS : K * T^2 = T := by
    rw [pow_two, ← mul_assoc, hKT, one_mul]
  have hcycM : trace (T^3 * (K * M * K)) = trace (T * M) := by
    calc
      trace (T^3 * (K * M * K)) = trace ((T^2 * M) * K) := by
        rw [← mul_assoc, ← mul_assoc, hSK]
      _ = trace (K * (T^2 * M)) := trace_mul_comm _ _
      _ = trace (T * M) := by rw [← mul_assoc, hKS]
  have hcycT : trace ((H * T^3 * H) * T) = trace (T^3 * (H * T * H)) := by
    calc
      trace ((H * T^3 * H) * T) = trace (H * (T^3 * (H * T))) := by rw [mul_assoc, mul_assoc]
      _ = trace ((T^3 * (H * T)) * H) := trace_mul_comm _ _
      _ = trace (T^3 * (H * T * H)) := by rw [mul_assoc (T^3)]
  have hcycH : trace ((H * T^3 * H) * M) = trace (T^3 * H) := by
    rw [mul_assoc (H * T^3) H M, hHM, mul_one, trace_mul_comm H]
  rw [reciprocal_square M T H K hHM hMH hKT hTK]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, trace_add, trace_sub]
  rw [hcycM, hcycT, hcycH, hSK, pow_two T]
  ring

open scoped MatrixOrder

/-- Nonnegativity of the residual uses a congruence and the trace cycle,
without assuming a product of positive matrices is itself Hermitian. -/
theorem residual_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U D : Matrix ι ι ℝ) (hS : S.PosSemidef) (hU : U.PosSemidef)
    (hD : D.IsHermitian) : 0 ≤ trace (S * (D * U * D)) := by
  have hZ : (D * U * D).PosSemidef := by
    simpa only [hD.eq] using hU.mul_mul_conjTranspose_same D
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, mul_assoc, trace_mul_comm Bᴴ]
  exact (hZ.mul_mul_conjTranspose_same B).trace_nonneg

/-- Strong residual inequality at positive definite M and T, expressed
using the usual matrix inverse and no auxiliary inverse hypotheses. -/
theorem residual_pairing_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M T : Matrix ι ι ℝ) (hM : M.PosDef) (hT : T.PosDef) :
    trace ((M - T) * (M - T)) ≤ trace ((M - M⁻¹ * T^3 * M⁻¹) * (M - T)) := by
  have hm := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have ht := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  rw [trace_completion M T M⁻¹ T⁻¹ (M.nonsing_inv_mul hm) (M.mul_nonsing_inv hm)
    (T.nonsing_inv_mul ht) (T.mul_nonsing_inv ht)]
  exact le_add_of_nonneg_right (residual_nonneg _ _ _ (hT.posSemidef.pow 3)
    (hM.posSemidef.add hT.posSemidef)
    (hM.posSemidef.inv.isHermitian.sub hT.posSemidef.inv.isHermitian))

end HebbianEnvelope
