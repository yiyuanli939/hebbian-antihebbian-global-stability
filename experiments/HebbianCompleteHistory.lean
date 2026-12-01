import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feedback defect bounds on complete orbits

A scalar integrating factor with positive rate tends to zero at the infinite
past. A bounded complete orbit of a matrix relaxation therefore inherits both
Loewner bounds of its forcing. In the Hebbian equation, the relaxation
variable is the defect and its forcing is a multiple of the squared feedback.
-/

namespace HebbianCompleteHistory

open Filter Set Matrix
open scoped Topology

/-- A scalar lower supersolution on the entire real line has nonnegative
values if it is bounded below and the relaxation rate is strictly positive. -/
theorem entire_relaxation_nonneg {f f' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, 0 ≤ f' s + r * f s)
    (hb : ∃ K : ℝ, ∀ s, K ≤ f s) (t : ℝ) : 0 ≤ f t := by
  obtain ⟨K, hK⟩ := hb
  have he (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (r*u))
      (Real.exp (r*s) * r) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul r).exp
  have hm : Monotone (fun s => Real.exp (r*s) * f s) := by
    apply monotone_of_hasDerivAt_nonneg (fun s => (he s).mul (hd s))
    intro s
    dsimp
    nlinarith only [mul_nonneg (Real.exp_pos (r*s)).le (hg s)]
  have hlim : Tendsto (fun s : ℝ => Real.exp (r*s) * K) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr
      (tendsto_id : Tendsto (fun s : ℝ => s) atBot atBot))
    simpa only [Function.comp_apply, zero_mul, id_eq] using h.mul_const K
  have hp : 0 ≤ Real.exp (r*t) * f t := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_le_atBot t] with s hs
    exact (mul_le_mul_of_nonneg_left (hK s) (Real.exp_pos _).le).trans (hm hs)
  exact nonneg_of_mul_nonneg_right hp (Real.exp_pos _)

/-- A bounded complete scalar response remains in the closed interval of
its forcing, including at either endpoint of the interval. -/
theorem entire_scalar_box {f f' : ℝ → ℝ} {r L U : ℝ} (hr : 0 < r)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hl : ∀ s, r*L ≤ f' s + r * f s)
    (hu : ∀ s, f' s + r * f s ≤ r*U)
    (hb : ∃ K : ℝ, ∀ s, |f s| ≤ K) (t : ℝ) : L ≤ f t ∧ f t ≤ U := by
  obtain ⟨K,hK⟩ := hb
  have lo := entire_relaxation_nonneg hr (f := fun s => f s - L)
    (fun s => (hd s).sub_const L)
    (fun s => by linarith [hl s])
    (⟨-K - L,fun s => by linarith [(abs_le.mp (hK s)).1]⟩) t
  have hi := entire_relaxation_nonneg hr (f := fun s => U - f s)
    (fun s => (hd s).const_sub U)
    (fun s => by linarith [hu s])
    (⟨U-K,fun s => by linarith [(abs_le.mp (hK s)).2]⟩) t
  exact ⟨sub_nonneg.mp lo, sub_nonneg.mp hi⟩

variable {k : ℕ}

private def quad (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) : ℝ :=
  star v ⬝ᵥ (B *ᵥ v)

private theorem quad_deriv {C : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {E : Matrix (Fin k) (Fin k) ℝ} {s : ℝ} (v : Fin k → ℝ)
    (hd : ∀ i j, HasDerivAt (fun u => C u i j) (E i j) s) :
    HasDerivAt (fun u => quad (C u) v) (quad E v) s := by
  unfold quad Matrix.mulVec dotProduct
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact (hd i j).mul_const (v j)

/-- In the defect identity, uniform bounds on the feedback square transfer
to the entire history. Only pointwise boundedness of each fixed quadratic
form of the defect is used; its bound may depend on the test vector. -/
theorem defect_complete_history_box
    (C M : ℝ → Matrix (Fin k) (Fin k) ℝ) {τ L U : ℝ} (hτ : τ ≤ 1/2)
    (hsym : ∀ s, (C s).IsHermitian)
    (hd : ∀ s i j, HasDerivAt (fun u => C u i j)
      (((4*(1-2*τ)) • (M s * M s) - (4:ℝ) • C s) i j) s)
    (hmL : ∀ s, (M s * M s - L • 1).PosSemidef)
    (hmU : ∀ s, (U • 1 - M s * M s).PosSemidef)
    (hbound : ∀ v : Fin k → ℝ, ∃ K : ℝ, ∀ s, |star v ⬝ᵥ (C s *ᵥ v)| ≤ K)
    (t : ℝ) :
    (C t - ((1-2*τ)*L) • 1).PosSemidef ∧
    (((1-2*τ)*U) • 1 - C t).PosSemidef := by
  have hα : 0 ≤ 1-2*τ := by linarith
  have box (v : Fin k → ℝ) :
      (1-2*τ)*L*(star v ⬝ᵥ v) ≤ quad (C t) v ∧
      quad (C t) v ≤ (1-2*τ)*U*(star v ⬝ᵥ v) := by
    apply entire_scalar_box (r := 4) (by norm_num) (fun s => quad_deriv v (hd s)) _ _ (hbound v)
    · intro s
      have hh := (hmL s).dotProduct_mulVec_nonneg v
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh ⊢
      nlinarith only [mul_nonneg hα hh]
    · intro s
      have hh := (hmU s).dotProduct_mulVec_nonneg v
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh ⊢
      nlinarith only [mul_nonneg hα hh]
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (hsym t).sub (isHermitian_one.smul (by exact star_trivial _))
    · intro v
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, quad] using (box v).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_one.smul (by exact star_trivial _)).sub (hsym t)
    · intro v
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, quad] using (box v).2

/-- Adding the instantaneous squared-feedback term back to the defect
cancels the two weights and gives the same box for the feedforward Gram matrix. -/
theorem gram_box_of_defect_box {τ L U : ℝ} (hτ : 0 ≤ τ)
    (C M G : Matrix (Fin k) (Fin k) ℝ) (hg : G = C + (2*τ) • (M*M))
    (hcL : (C - ((1-2*τ)*L) • 1).PosSemidef)
    (hcU : (((1-2*τ)*U) • 1 - C).PosSemidef)
    (hmL : (M*M - L • 1).PosSemidef) (hmU : (U • 1 - M*M).PosSemidef) :
    (G - L • 1).PosSemidef ∧ (U • 1 - G).PosSemidef := by
  have ha : 0 ≤ 2*τ := by linarith
  have heqL : G - L • 1 = (C - ((1-2*τ)*L) • 1) + (2*τ) • (M*M - L • 1) := by
    rw [hg]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heqU : U • 1 - G = (((1-2*τ)*U) • 1 - C) + (2*τ) • (U • 1 - M*M) := by
    rw [hg]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heqL, heqU]
  exact ⟨hcL.add (hmL.smul ha), hcU.add (hmU.smul ha)⟩

end HebbianCompleteHistory
