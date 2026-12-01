import HebbianPhaseLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-! A square-root energy argument on a real Banach space. A vanishing
exponential regularizer makes the argument valid even at a finite zero
of the energy gap, with no derivative of the square root taken at zero. -/

namespace HebbianEnergyLength

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
  {x v : ℝ → E} {e de : ℝ → ℝ} {T c K : ℝ}

/-- The energy gap controls the squared speed, and dissipation bounds the same
squared speed below. A finite limiting energy then implies point convergence. -/
theorem finite_length_of_square_gap [NormedSpace ℝ E] [CompleteSpace E] (hc : 0 < c)
    (hx : ∀ t ≥ T, HasDerivAt x (v t) t)
    (he : ∀ t ≥ T, HasDerivAt e (de t) t)
    (hn : ∀ t ≥ T, 0 ≤ e t)
    (hg : ∀ t ≥ T, e t ≤ K * ‖v t‖ ^ 2)
    (hd : ∀ t ≥ T, c * ‖v t‖ ^ 2 ≤ -de t)
    (hlim : Tendsto e atTop (𝓝 0)) :
    ∃ p : E, Tendsto x atTop (𝓝 p) ∧
      (∀ t ≥ T, ‖p - x t‖ ≤ max 1 ((K+1)/c) * Real.sqrt (e t + Real.exp (-t))) ∧
      ∀ (tags : ℕ → ℝ), Monotone tags → T ≤ tags 0 → ∀ m,
        ∑ j ∈ Finset.range m, ‖x (tags (j+1)) - x (tags j)‖ ≤
          max 1 ((K+1)/c) * Real.sqrt (e (tags 0) + Real.exp (-(tags 0))) := by
  let L := max 1 ((K+1)/c)
  have hL : 1 ≤ L := le_max_left ..
  have hLc : K+1 ≤ L*c := (div_le_iff₀ hc).mp (le_max_right ..)
  let q := fun t : ℝ => Real.exp (-t)
  let D := fun t : ℝ => Real.sqrt (e t + q t)
  let D' := fun t : ℝ => (de t - q t) / (2 * D t)
  have hq (t : ℝ) : HasDerivAt q (-q t) t := by
    simpa only [q,mul_neg_one] using (hasDerivAt_neg t).exp
  have hD (t : ℝ) (ht : T ≤ t) : 0 < D t :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hn t ht) (Real.exp_pos _))
  have hD' (t : ℝ) (ht : T ≤ t) : HasDerivAt D (D' t) t := by
    have hp : 0 < e t + q t := add_pos_of_nonneg_of_pos (hn t ht) (Real.exp_pos _)
    simpa only [D,D',Pi.add_apply,sub_eq_add_neg] using ((he t ht).add (hq t)).sqrt hp.ne'
  have hspeed (t : ℝ) (ht : T ≤ t) : ‖v t‖ ≤ -(L * D' t) := by
    have hDsq : (D t)^2 = e t + q t :=
      Real.sq_sqrt (add_nonneg (hn t ht) (Real.exp_pos _).le)
    have hprod := mul_le_mul_of_nonneg_right hLc (sq_nonneg ‖v t‖)
    have hqprod := mul_le_mul_of_nonneg_right hL (Real.exp_pos (-t)).le
    change ‖v t‖ ≤ -(L * ((de t - q t) / (2 * D t)))
    rw [← mul_div_assoc,← neg_div,le_div_iff₀ (mul_pos (by norm_num) (hD t ht))]
    have htail := mul_le_mul_of_nonneg_left (hd t ht) (zero_le_one.trans hL)
    change 1 * q t ≤ L * q t at hqprod
    nlinarith only [sq_nonneg (‖v t‖ - D t), hg t ht, hDsq, hprod, hqprod, htail]
  have eq : Tendsto q atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have ed : Tendsto D atTop (𝓝 0) := by
    simpa [D, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.add eq)
  obtain ⟨p,hp,heq⟩ := HebbianPhaseLimit.phase_limit (lt_of_lt_of_le zero_lt_one hL)
    hx hD' hspeed ed
  refine ⟨p,hp,fun t ht => by simpa only [sub_zero] using heq t ht,?_⟩
  intro tags hm hzero m
  have length (l : ℕ) : ∑ j ∈ Finset.range l, ‖x (tags (j+1)) - x (tags j)‖ ≤
      L * (D (tags 0) - D (tags l)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      have hstep := HebbianPhaseLimit.interval_displacement hx hD' hspeed
        (hzero.trans (hm (Nat.zero_le l))) (hm (Nat.le_succ l))
      linarith only [ih,hstep]
  exact (length m).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (hD _ (hzero.trans (hm (Nat.zero_le m)))).le) (zero_le_one.trans hL))

/-- Quantitative decay of the energy gap with its unregularized exponent. -/
theorem energy_decay (hc : 0 < c) (hK : 0 < K)
    (he : ∀ t ≥ T, HasDerivAt e (de t) t)
    (hg : ∀ t ≥ T, e t ≤ K * ‖v t‖ ^ 2)
    (hd : ∀ t ≥ T, c * ‖v t‖ ^ 2 ≤ -de t)
    (t : ℝ) (ht : T ≤ t) : e t ≤ e T * Real.exp (-(c/K)*(t-T)) := by
  have H := le_gronwallBound_of_liminf_deriv_right_le (a:=T) (b:=t)
    (f:=e) (f':=de) (δ:=e T) (K:=-(c/K)) (ε:=0)
    (fun u hu => (he u hu.1).continuousAt.continuousWithinAt)
    (fun u hu _ hr => (he u hu.1).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
  apply (gronwallBound_ε0 (e T) (-(c/K)) (t-T)) ▸ H _ t ⟨ht,le_rfl⟩
  intro u hu
  have h := mul_le_mul_of_nonneg_left (hg u hu.1) (div_nonneg hc.le hK.le)
  have hcancel : c/K*(K*‖v u‖^2) = c*‖v u‖^2 := by field_simp
  rw [hcancel] at h
  linarith [hd u hu.1]

#print axioms finite_length_of_square_gap
#print axioms energy_decay

end HebbianEnergyLength
