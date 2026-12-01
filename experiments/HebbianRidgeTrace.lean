import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace HebbianRidgeTrace
open Matrix
open scoped MatrixOrder

variable {k n : ℕ}

private theorem trace_psd_pair {m : ℕ} {S T : Matrix (Fin m) (Fin m) ℝ}
    (hs : S.PosSemidef) (ht : T.PosSemidef) : 0 ≤ (S*T).trace := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm Bᴴ]
  exact (ht.mul_mul_conjTranspose_same B).trace_nonneg

private theorem residual_square {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (hs : Gᵀ = G) : ((1-G)*(1-G)).PosSemidef := by
  have htr : (1-G)ᴴ = (1-G) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one, hs]
  have hz := posSemidef_self_mul_conjTranspose (1-G)
  rw [htr] at hz
  exact hz

/-- A square plus the rectangular congruence of the ridge slack. The second term
requires positivity of the slack, with no spectral hypothesis on R alone. -/
theorem input_residual (F : Matrix (Fin k) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hC : (1 + R - F*Fᵀ).PosSemidef) : (1 - Fᵀ * (1 - R) * F).PosSemidef := by
  have hs : (Fᵀ * F)ᵀ = Fᵀ * F := by simp
  have h := (residual_square _ hs).add (hC.conjTranspose_mul_mul_same F)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Trace dimension bound, even when the test matrix Fᵀ(I−R)F is indefinite. -/
theorem trace_cap (F : Matrix (Fin k) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hC : (1 + R - F*Fᵀ).PosSemidef) : (Fᵀ * (1 - R) * F).trace ≤ (k : ℝ) := by
  let G := F*Fᵀ
  have hs : Gᵀ = G := by simp [G]
  have hG : G.PosSemidef := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F
  have hc : 1 - (1-R)*G = (1-G)*(1-G)+(1+R-G)*G := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hn : 0 ≤ (1-(1-R)*G).trace := by
    rw [hc, Matrix.trace_add]
    exact add_nonneg (residual_square G hs).trace_nonneg (trace_psd_pair hC hG)
  have he : (Fᵀ*(1-R)*F).trace = ((1-R)*G).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Fᵀ, Matrix.mul_assoc]
  rw [he]
  simpa only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_nonneg] using hn

/-- Uniform trace deficit from the input dimension gap. With R=aN⁻² the correction
is a tr(N⁻² Q), Q=F A Fᵀ. -/
theorem trace_deficit (F : Matrix (Fin k) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hA : (A - ℓ • 1).PosSemidef) (hC : (1 + R - F*Fᵀ).PosSemidef) :
    ℓ * ((n : ℝ) - (k : ℝ)) ≤ A.trace - (F*A*Fᵀ).trace + (R*(F*A*Fᵀ)).trace := by
  let T := Fᵀ*(1-R)*F
  have hr : (1-T).PosSemidef := input_residual F R hC
  have hdim := mul_le_mul_of_nonneg_left (trace_cap F R hC) hl
  have hp := trace_psd_pair hA hr
  have he : (A*T).trace = (F*A*Fᵀ).trace - (R*(F*A*Fᵀ)).trace := by
    change (A*(Fᵀ*(1-R)*F)).trace = _
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ F]
    simp only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm _ R]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at hp
  rw [he] at hp
  change ℓ * T.trace ≤ ℓ * (k : ℝ) at hdim
  linarith

/-- The endpoint form, with the reciprocal feedback square and the exact
coefficient of the time derivative of tr(N⁻¹). -/
theorem inverse_square_deficit (F : Matrix (Fin k) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {ℓ a : ℝ} (hl : 0 ≤ ℓ)
    (hA : (A - ℓ • 1).PosSemidef) (hC : (1 + a • (N⁻¹ * N⁻¹) - F*Fᵀ).PosSemidef) :
    ℓ * ((n : ℝ) - (k : ℝ)) ≤ A.trace - (F*A*Fᵀ).trace + a * ((N⁻¹*N⁻¹)*(F*A*Fᵀ)).trace := by
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using
    trace_deficit F (a • (N⁻¹ * N⁻¹)) A hl hA hC

end HebbianRidgeTrace
