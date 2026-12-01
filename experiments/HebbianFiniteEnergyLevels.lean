import HebbianEnergyPointLimit
import Mathlib.Order.Filter.Finite

/-! Selecting the energy of nearby exact equilibria. The proxy equilibria
used in the matrix rounding proof need not vary continuously with time. -/

namespace HebbianFiniteEnergyLevels

open Filter Set
open scoped Topology

/-- A vanishing error to a finite set of possible values must eventually
give the same bound to the actual limiting level. -/
theorem eventual_limit_level {ι : Type*} {l : Filter ι} {V error : ι → ℝ}
    {h : ℝ} (levels : Finset ℝ) (hV : Tendsto V l (𝓝 h))
    (he : Tendsto error l (𝓝 0))
    (hnear : ∀ᶠ t in l, ∃ a ∈ levels, |V t-a| ≤ error t) :
    ∀ᶠ t in l, |V t-h| ≤ error t := by
  have away : ∀ᶠ t in l, ∀ a ∈ levels, a ≠ h → error t < |V t-a| := by
    rw [eventually_all_finset]
    intro a _
    by_cases ha : a = h
    · exact Eventually.of_forall (fun _ hn => (hn ha).elim)
    · have gap : 0 < |h-a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ha))
      have hh := (hV.sub_const a).abs
      exact (he.eventually_lt hh gap).mono (fun _ ht _ => ht)
  filter_upwards [away,hnear] with t ht happrox
  obtain ⟨a,ha,hd⟩ := happrox
  by_cases same : a = h
  · simpa only [same] using hd
  · exact ((not_lt_of_ge hd) (ht a ha same)).elim

/-- Strong dissipation and quadratic approximation by a finite list of
equilibrium energies select one point of the physical trajectory. -/
theorem point_of_quadratic_rounding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {z v : ℝ → E} {V dV : ℝ → ℝ} {T h a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (hdV : ∀ t ≥ T, HasDerivAt V (dV t) t)
    (hd : ∀ t ≥ T, c * ‖v t‖^2 ≤ dV t)
    (hv : Tendsto v atTop (𝓝 0)) (hV : Tendsto V atTop (𝓝 h))
    (hbelow : ∀ᶠ t in atTop, V t ≤ h) (levels : Finset ℝ)
    (hnear : ∀ᶠ t in atTop, ∃ q ∈ levels, |V t-q| ≤ (a*‖v t‖)^2) :
    ∃ p : E, Tendsto z atTop (𝓝 p) := by
  have he : Tendsto (fun t => (a*‖v t‖)^2) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hv.norm.const_mul a).pow 2)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventual_limit_level levels hV he hnear).and hbelow)
  let S := max R T
  have hT {s : ℝ} (hs : S ≤ s) := (le_max_right R T).trans hs
  have hbound {s : ℝ} (hs : S ≤ s) := hR s ((le_max_left R T).trans hs)
  apply HebbianEnergyPointLimit.point_of_energy_gap (T:=S) (e:=fun t => h-V t)
    (de:=fun t => -dV t) ha hc (fun t ht => hz t (hT ht))
  · intro t ht
    simpa using (hdV t (hT ht)).const_sub h
  · intro t ht
    exact sub_nonneg.mpr (hbound ht).2
  · intro t ht
    simpa only [neg_neg] using hd t (hT ht)
  · intro t ht
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg ha.le (norm_nonneg _),?_⟩
    have hh := (hbound ht).1
    rwa [abs_of_nonpos (sub_nonpos.mpr (hbound ht).2), neg_sub] at hh
  · simpa only [sub_self] using hV.const_sub h

end HebbianFiniteEnergyLevels
