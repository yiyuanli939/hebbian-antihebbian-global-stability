import Mathlib

/-! Exact check of the trace-order step in arXiv:2601.13170v1, Appendix C,
Lemma 6. Both input and feedback are positive definite. -/

namespace HebbianEndpointTraceWitness

open Matrix

def A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![32, 2, 1]
def W : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, -1; 0, 1, 0]
noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, -1/5; -1/5, 1/10]

theorem input_pos : A.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

theorem feedback_pos : M.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  · intro v hv
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hn
      apply hv
      ext i
      fin_cases i <;> simp [hn.1, hn.2]
    rcases h with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1 - 2 * v 0)]
    · by_cases h0 : v 0 = 0
      · rw [h0]
        nlinarith [sq_pos_of_ne_zero h]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1 - 2 * v 0)]

theorem trace_order_values :
    let G := W * Wᵀ
    let S := W * A * Wᵀ
    (G⁻¹ * M⁻¹ * S).trace = -25 ∧ (G⁻¹ * M⁻¹ * G).trace = 60 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![10, 20; 20, 50]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, -1/2; -1/2, 3/2]
  have hm : M⁻¹ = H := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, H, Matrix.mul_apply, Fin.sum_univ_two]
  have w2 : (![1,1,-1] : Fin 3 → ℝ) 2 = -1 := rfl
  have z2 : (![0,1,0] : Fin 3 → ℝ) 2 = 0 := rfl
  have a2 : (![32,2,1] : Fin 3 → ℝ) 2 = 1 := rfl
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have gram : W * Wᵀ = !![3, 1; 1, 1] := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [W, w2, z2]
  have cov : W * A * Wᵀ = !![35, 2; 2, 2] := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [W, A, Matrix.diagonal, w2, z2, a2, n02, n12, Ne.symm n02, Ne.symm n12]
  have hg : (W * Wᵀ)⁻¹ = B := by
    rw [gram]
    apply Matrix.inv_eq_left_inv
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [B]
  dsimp only
  rw [hm, hg, gram, cov]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [B, H]

end HebbianEndpointTraceWitness
