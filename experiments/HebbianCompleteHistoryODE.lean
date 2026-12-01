import HebbianCompleteHistory
import HebbianCone

namespace HebbianCompleteHistory

open Filter Set Matrix
open scoped Topology

variable {k : ℕ}

open OMA.S_aist_hebbian_antihebbian_global_stability

/-- For every real-time translate satisfying the official forward-solution
predicate, the weighted defect identity yields the unweighted, two-sided
entry derivative everywhere. The test time 1 lies inside the half-line. -/
theorem defect_deriv_of_translated_solutions {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (hsol : ∀ t : ℝ, IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)))
    (s : ℝ) (i j : Fin k) :
    HasDerivAt (fun u => HebbianCone.defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (((4*(1-2*τ)) • (Matrix.of (M s) * Matrix.of (M s)) -
        (4:ℝ) • HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s))) i j) s := by
  let D (x : ℝ) := HebbianCone.defect τ (Matrix.of (W x)) (Matrix.of (M x)) i j
  let B := (Matrix.of (M s) * Matrix.of (M s)) i j
  have h := (HebbianCone.weighted_defect_deriv hτ hA (hsol (s-1))
    (t := (1:ℝ)) (by norm_num) i j).hasDerivAt (Ici_mem_nhds (by norm_num))
  have hwd : HasDerivAt (fun u => Real.exp (4*u) * D (s-1+u))
      (4*(1-2*τ)*Real.exp 4 * B) 1 := by
    simpa only [D, B, sub_add_cancel, mul_one] using h
  have he : HasDerivAt (fun u : ℝ => Real.exp (4*u)) (Real.exp 4 * 4) 1 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (1:ℝ)).const_mul (4:ℝ)).exp
  have hq := hwd.div he (Real.exp_ne_zero _)
  have hd : HasDerivAt (fun u => D (s-1+u)) (4*(1-2*τ)*B-4*D s) 1 := by
    have hf : ((fun u => Real.exp (4*u) * D (s-1+u)) / fun u => Real.exp (4*u))
        = fun u => D (s-1+u) := by
      funext u
      exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
    rw [hf] at hq
    apply hq.congr_deriv
    simp only [mul_one,sub_add_cancel]
    field_simp
  have hs : HasDerivAt (fun u : ℝ => u-(s-1)) 1 s := (hasDerivAt_id s).sub_const _
  have hd' : HasDerivAt (fun u => D (s-1+u)) (4*(1-2*τ)*B-4*D s) (s-(s-1)) := by
    simpa only [sub_sub_cancel] using hd
  have hcomp := hd'.comp s hs
  simpa only [Function.comp_def, add_sub_cancel, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, D, B] using hcomp

/-- The complete feedforward Gram box for actual Hebbian trajectories. No
derivative or Hermitian condition on the defect is an additional premise. -/
theorem gram_box_of_translated_solutions {n : ℕ} {τ L U : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (hsol : ∀ t : ℝ, IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)))
    (hL : ∀ s, (Matrix.of (M s) * Matrix.of (M s) - L • 1).PosSemidef)
    (hU : ∀ s, (U • 1 - Matrix.of (M s) * Matrix.of (M s)).PosSemidef)
    (hbound : ∀ v : Fin k → ℝ, ∃ K : ℝ, ∀ s,
      |star v ⬝ᵥ (HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s)) *ᵥ v)| ≤ K)
    (t : ℝ) :
    (Matrix.of (W t) * (Matrix.of (W t))ᵀ - L • 1).PosSemidef ∧
    (U • 1 - Matrix.of (W t) * (Matrix.of (W t))ᵀ).PosSemidef := by
  let C (s : ℝ) := HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s))
  have hsym (s : ℝ) : (C s).IsHermitian := by
    have hm : (Matrix.of (M s)).PosDef := by simpa using (hsol s 0 (by norm_num)).1
    apply isHermitian_iff_isSymm.mpr
    change _ᵀ = _
    simp only [C, HebbianCone.defect, transpose_sub, transpose_smul, transpose_mul,
      transpose_transpose, (isHermitian_iff_isSymm.mp hm.isHermitian).eq]
  have hc := defect_complete_history_box C (fun s => Matrix.of (M s)) hhalf hsym
    (defect_deriv_of_translated_solutions hτ hA W M hsol) hL hU hbound t
  apply gram_box_of_defect_box hτ.le (C t) (Matrix.of (M t)) _ _ hc.1 hc.2 (hL t) (hU t)
  dsimp [C, HebbianCone.defect]
  abel

end HebbianCompleteHistory
