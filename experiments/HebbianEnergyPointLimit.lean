import HebbianPhaseLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A square-root energy error bound suffices for convergence to a single
point, even if the limiting energy is attained at finite time. -/

namespace HebbianEnergyPointLimit

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Apply this to the nonnegative gap between limiting and current energy.
The two inequalities can be verified using an ordinary tubular distance
estimate; no general Łojasiewicz theorem is an assumption. -/
theorem point_of_energy_gap {z v : ℝ → E} {e de : ℝ → ℝ} {T a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (he : ∀ t ≥ T, HasDerivAt e (de t) t) (hn : ∀ t ≥ T, 0 ≤ e t)
    (hd : ∀ t ≥ T, c * ‖v t‖ ^ 2 ≤ -de t)
    (hg : ∀ t ≥ T, Real.sqrt (e t) ≤ a * ‖v t‖)
    (hl : Tendsto e atTop (𝓝 0)) : ∃ p : E, Tendsto z atTop (𝓝 p) := by
  by_cases hit : ∃ s ≥ T, e s = 0
  · obtain ⟨s,hs,hs0⟩ := hit
    have hanti : AntitoneOn e (Ici T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        (fun t ht => (he t ht).continuousAt.continuousWithinAt)
        (fun t ht => (he t (interior_subset ht)).hasDerivWithinAt)
      intro t ht
      have h := hd t (interior_subset ht)
      linarith [mul_nonneg hc.le (sq_nonneg ‖v t‖)]
    have zero (t : ℝ) (ht : s ≤ t) : e t = 0 := le_antisymm
      ((hanti hs (hs.trans ht) ht).trans_eq hs0) (hn t (hs.trans ht))
    have stop (t : ℝ) (ht : s+1 ≤ t) : ‖v t‖ ≤ -(1 * de t) := by
      have st : s < t := by linarith
      have eq : e =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ici_mem_nhds st] with u hu using zero u hu
      have deriv0 := (he t (hs.trans st.le)).unique
        ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq eq)
      have h := hd t (hs.trans st.le)
      rw [deriv0, neg_zero] at h
      have hv : ‖v t‖ = 0 := by
        by_contra nh
        exact (not_lt_of_ge h) (mul_pos hc (sq_pos_of_ne_zero nh))
      simp [deriv0, hv]
    obtain ⟨p,hp,_⟩ := HebbianPhaseLimit.phase_limit (by norm_num : (0:ℝ)<1)
      (fun t ht => hz t (by linarith : T ≤ t))
      (fun t ht => he t (by linarith : T ≤ t)) stop hl
    exact ⟨p,hp⟩
  · have pos (t : ℝ) (ht : T ≤ t) : 0 < e t :=
      lt_of_le_of_ne (hn t ht) (fun eq => hit ⟨t,ht,eq.symm⟩)
    have derivS (t : ℝ) (ht : T ≤ t) := (he t ht).sqrt (pos t ht).ne'
    have control (t : ℝ) (ht : T ≤ t) :
        ‖v t‖ ≤ -((2*a/c) * (de t/(2*Real.sqrt (e t)))) := by
      have hroot := Real.sqrt_pos.2 (pos t ht)
      have h₁ := mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg (v t))
      have h₂ := mul_le_mul_of_nonneg_left (hd t ht) ha.le
      field_simp [hc.ne', hroot.ne']
      nlinarith [mul_le_mul_of_nonneg_left h₁ hc.le]
    have limS : Tendsto (fun t => Real.sqrt (e t)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hl
    obtain ⟨p,hp,_⟩ := HebbianPhaseLimit.phase_limit (K:=2*a/c) (by positivity)
      hz derivS control limS
    exact ⟨p,hp⟩

end HebbianEnergyPointLimit
