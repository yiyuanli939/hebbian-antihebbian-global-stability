import HebbianEndpointSecant
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace HebbianConditionalEnergy

open Matrix Set Filter
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEndpointSecant (Mat)
open scoped MatrixOrder
variable {k n : ℕ}

def pair {i j : ℕ} (X Y : Mat i j) : ℝ := (X*Yᵀ).trace

def energy (τ : ℝ) (X : Mat k n) (Y : Mat k k) : ℝ := pair X X-τ*pair Y Y

theorem pair_eq_sum {i j : ℕ} (X Y : Mat i j) :
    pair X Y = ∑ a, ∑ b, X a b * Y a b := by
  simp [pair,Matrix.trace,Matrix.mul_apply]

theorem pair_self_nonneg {i j : ℕ} (X : Mat i j) : 0 ≤ pair X X := by
  rw [pair_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _

theorem self_deriv {i j : ℕ} {K : Set ℝ} {t : ℝ} {X : ℝ → Mat i j} (V : Mat i j)
    (hd : ∀ a b, HasDerivWithinAt (fun u => X u a b) (V a b) K t) :
    HasDerivWithinAt (fun u => pair (X u) (X u)) (2*pair (X t) V) K t := by
  simp only [pair_eq_sum,Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro a _
  apply HasDerivWithinAt.fun_sum
  intro b _
  apply ((hd a b).mul (hd a b)).congr_deriv
  ring

/-- The mixing term from the rectangular and symmetric equations cancels identically.
This algebra applies both to exact two-point differences and tangent vectors. -/
theorem cross_balance {A : Mat n n} {Y B : Mat k k} (hA : A.IsSymm) (hY : Y.IsSymm)
    (D F : Mat k n) :
    2*pair (B*D+Y*F) (D*A) - pair Y (D*A*Fᵀ+F*A*Dᵀ) =
      2*(B*(D*A*Dᵀ)).trace := by
  have h : (Y*(D*A*Fᵀ)).trace = (Y*(F*A*Dᵀ)).trace := by
    calc
      _ = ((Y*(D*A*Fᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = _ := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,hY.eq]
        rw [Matrix.trace_mul_comm _ Y]
        simp only [Matrix.mul_assoc]
  simp only [pair,Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_transpose,hA.eq,
    Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,Matrix.mul_assoc] at h ⊢
  linarith

theorem energy_rate {τ : ℝ} (hτ : 0 < τ) {A : Mat n n} {X D F : Mat k n} {Y B : Mat k k}
    (hA : A.IsSymm) (hY : Y.IsSymm) (hX : X=B*D+Y*F) :
    2*pair X ((2:ℝ) • (D*A-X)) - τ*(2*pair Y (τ⁻¹ • ((D*A*Fᵀ+F*A*Dᵀ)-Y))) +
        4*energy τ X Y =
      4*(B*(D*A*Dᵀ)).trace+2*(1-2*τ)*pair Y Y := by
  have hh := cross_balance (B:=B) hA hY D F
  rw [← hX] at hh
  have expand {i j : ℕ} (c : ℝ) (U V T : Mat i j) :
      pair U (c • (V-T)) = c*(pair U V-pair U T) := by
    simp [pair,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.mul_smul,Matrix.mul_sub]
  rw [expand,expand]
  unfold energy
  field_simp [hτ.ne'] at ⊢
  nlinarith only [hh]

theorem drive_nonneg {A : Mat n n} {B : Mat k k} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (D : Mat k n) : 0 ≤ (B*(D*A*Dᵀ)).trace := by
  have hc : (D*A*Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same D
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hC,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm Cᴴ]
  exact (hc.mul_mul_conjTranspose_same C).trace_nonneg

end HebbianConditionalEnergy
