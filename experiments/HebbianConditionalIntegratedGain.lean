import HebbianConditionalGramDerivative
import HebbianConditionalCoordinates
import HebbianConditionalEscape

/-! Integration of the physical conditional Jacobian estimate on any finite
window. Comparing potentially different variational solutions on integer windows
requires no prior choice of one global fundamental matrix. -/
namespace HebbianConditionalIntegratedGain

open Set Filter Matrix MeasureTheory
open HebbianPhysicalPullback (State)
open HebbianConditionalCoordinates (Index EndState weightMatrix)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Sq (k n : ℕ) := Matrix (Index k n) (Index k n) ℝ

/-- The trace multiplier can be chosen separately at every time. Only the
inverse feedback trace, a continuous scalar on the true path, is integrated. -/
theorem finite_gain {T ℓ : ℝ} (hT : 0 ≤ T) (hℓ : 0 ≤ ℓ) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 T)) {J : ℝ → EndState k n} {G V B : ℝ → Sq k n}
    (hinit : (G 0).det=1)
    (hw : ∀ t ∈ Icc 0 T, (G t).PosDef ∧
      ((weightMatrix (J t))ᵀ*weightMatrix (J t)-G t).PosSemidef ∧
      (∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc 0 T) t) ∧
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*weightMatrix (J t))ᵀ*(B t*weightMatrix (J t)))).PosSemidef ∧
      ((n:ℝ)-k)*H t ≤ ((B t)ᵀ*B t).trace) :
    Real.exp (-(2*(k:ℝ)*n)*T+(2*ℓ*((n:ℝ)-k))*(∫ t in 0..T, H t)) ≤
      |(weightMatrix (J T)).det| := by
  let g := 2*ℓ*((n:ℝ)-k)
  let d := 2*(k:ℝ)*n
  let q (t : ℝ) := g * H t-d
  have hi : ContinuousOn q (Icc 0 T) := (continuousOn_const.mul hH).sub continuousOn_const
  have hg := HebbianConditionalGramDerivative.finite_time_det_lower hT hℓ hinit
    (fun t ht => (hw t ht).1) (fun t ht => (hw t ht).2.1)
    (fun t ht => (hw t ht).2.2.1) (fun t ht => (hw t ht).2.2.2.1)
    (q:=q) hi.integrableOn_Icc (fun t ht => by
      have h := mul_le_mul_of_nonneg_left (hw t (Ioo_subset_Icc_self ht)).2.2.2.2
        (show 0 ≤ 4*ℓ by positivity)
      simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      dsimp only [q,g,d]
      linarith only [h])
  have hint : IntervalIntegrable H volume 0 T :=
    (hH.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have he : (∫ t in 0..T, q t) = -d*T+g*(∫ t in 0..T,H t) := by
    dsimp only [q]
    rw [intervalIntegral.integral_sub (hint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [he] at hg
  exact hg

/-- The lower bound on a single true trajectory is independent of which
variational solutions were chosen to differentiate the finite-time maps. -/
theorem growth_of_windows {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hk : 0 < k) (hkn : k < n) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    (hbad : ¬ClaudeHebbianEndgame.HasFloor M) (J : ℕ → ℝ → EndState k n)
    (hb : ∀ m : ℕ, Real.exp (-(2*(k:ℝ)*n)*(m:ℝ)+(2*ℓ*((n:ℝ)-k))*
      (∫ t in (0:ℝ)..(m:ℝ), (Matrix.of (M t))⁻¹.trace)) ≤ |(weightMatrix (J m m)).det|) :
    Tendsto (fun m : ℕ => |(weightMatrix (J m m)).det|) atTop atTop := by
  have hnk : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkn)
  have hh := HebbianConditionalEscape.exp_integral_escape hk hτ hhalf hA sol hbad
    (g:=2*ℓ*((n:ℝ)-k)) (by positivity) (2*(k:ℝ)*n)
  exact tendsto_atTop_mono' atTop (Eventually.of_forall hb) (hh.comp tendsto_natCast_atTop_atTop)

end HebbianConditionalIntegratedGain
