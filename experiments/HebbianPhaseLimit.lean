import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Single-point phase from a signed dissipation estimate

On a tubular neighbourhood of a manifold of equilibria, `b` represents the
base point and `D` the signed stable-minus-unstable quadratic energy.
The estimate below uses a norming real linear functional for the displacement.
Only differentiability on the tail is required; no continuity of the
derivative, choice of stable leaves, or sign assumption on `D` is needed.
-/

namespace HebbianPhaseLimit

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b b' : ℝ → E} {D D' : ℝ → ℝ} {T K : ℝ}

/-- Coupled speed and dissipation control the displacement on every tail interval. -/
theorem interval_displacement (hb : ∀ u ≥ T, HasDerivAt b (b' u) u)
    (hD : ∀ u ≥ T, HasDerivAt D (D' u) u)
    (hspd : ∀ u ≥ T, ‖b' u‖ ≤ -(K*D' u))
    {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
    ‖b t - b s‖ ≤ K * (D s-D t) := by
  obtain ⟨L,hn,hval⟩ := exists_dual_vector'' ℝ (b t-b s)
  let q (u : ℝ) := L (b u) + K * D u
  let q' (u : ℝ) := L (b' u) + K * D' u
  have dq (u : ℝ) (hu : T ≤ u) : HasDerivAt q (q' u) u :=
    (L.hasFDerivAt.comp_hasDerivAt u (hb u hu)).add ((hD u hu).const_mul K)
  have hq : AntitoneOn q (Ici T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun u hu => (dq u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dq u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have hL := L.le_opNorm (b' u)
    have hle := mul_le_mul_of_nonneg_right hn (norm_nonneg (b' u))
    have hs' := hspd u (interior_subset hu)
    have hz : L (b' u) ≤ ‖L (b' u)‖ := le_abs_self _
    dsimp [q']
    linarith
  have hst' := hq hs (hs.trans hst) hst
  rw [map_sub, RCLike.ofReal_real_eq_id, id_eq] at hval
  dsimp [q] at hst'
  linarith

/-- A finite limiting energy suffices for a single phase in any real Banach
space. The remaining distance is bounded by the remaining energy loss. -/
theorem phase_limit [CompleteSpace E] (hK : 0 < K)
    (hb : ∀ u ≥ T, HasDerivAt b (b' u) u)
    (hD : ∀ u ≥ T, HasDerivAt D (D' u) u)
    (hspd : ∀ u ≥ T, ‖b' u‖ ≤ -(K*D' u))
    {d : ℝ} (hlim : Tendsto D atTop (𝓝 d)) :
    ∃ p : E, Tendsto b atTop (𝓝 p) ∧ ∀ s ≥ T, ‖p-b s‖ ≤ K*(D s-d) := by
  have chord {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
      dist (b t) (b s) ≤ K * dist (D t) (D s) := by
    rw [dist_eq_norm, dist_comm (D t), Real.dist_eq]
    exact (interval_displacement hb hD hspd hs hst).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hK.le)
  have hc : CauchySeq b := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε/K) (div_pos hε hK)
    refine ⟨max N T, ?_⟩
    intro x hx y hy
    have he : K*dist (D x) (D y) < ε := by
      have hg := (lt_div_iff₀ hK).mp (hN x ((le_max_left ..).trans hx) y ((le_max_left ..).trans hy))
      linarith
    apply lt_of_le_of_lt _ he
    rcases le_total y x with h|h
    · exact chord ((le_max_right ..).trans hy) h
    · simpa only [dist_comm (b y), dist_comm (D y)] using chord ((le_max_right ..).trans hx) h
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p,hp,?_⟩
  intro s hs
  apply le_of_tendsto_of_tendsto (hp.sub_const (b s)).norm
    ((hlim.const_sub (D s)).const_mul K)
  filter_upwards [eventually_ge_atTop s] with t hst
  exact interval_displacement hb hD hspd hs hst

/-- If a physical trajectory differs from its phase by a vanishing normal
displacement, the trajectory converges to the same point of the closed
equilibrium set. The final inequality quantifies both errors. -/
theorem tubular_point_limit [CompleteSpace E] (hK : 0 < K)
    (hb : ∀ u ≥ T, HasDerivAt b (b' u) u)
    (hD : ∀ u ≥ T, HasDerivAt D (D' u) u)
    (hspd : ∀ u ≥ T, ‖b' u‖ ≤ -(K*D' u))
    (hlim : Tendsto D atTop (𝓝 0)) {N : Set E} (hN : IsClosed N)
    (hbase : ∀ᶠ s in atTop, b s ∈ N) (y : ℝ → E)
    (hnormal : Tendsto (fun s => y s-b s) atTop (𝓝 0)) :
    ∃ p ∈ N, Tendsto y atTop (𝓝 p) ∧ ∀ s ≥ T, ‖y s-p‖ ≤ ‖y s-b s‖ + K*D s := by
  obtain ⟨p,hp,herr⟩ := phase_limit hK hb hD hspd hlim
  refine ⟨p,hN.mem_of_tendsto hp hbase,?_,?_⟩
  · simpa only [sub_add_cancel, zero_add] using hnormal.add hp
  · intro s hs
    have he : ‖b s-p‖ ≤ K*D s := by simpa only [norm_sub_rev (b s) p, sub_zero] using herr s hs
    calc ‖y s-p‖ ≤ ‖y s-b s‖ + ‖b s-p‖ := by
           simpa only [dist_eq_norm] using dist_triangle (y s) (b s) p
         _ ≤ _ := by linarith

end HebbianPhaseLimit
