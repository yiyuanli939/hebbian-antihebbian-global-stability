import HebbianStrictTransverseMode
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace HebbianMissingInputVolume

open Matrix Filter Set
open HebbianEndpointSecant (Mat)
open scoped Topology

/-- The fundamental determinant of the missing-input block grows faster than
any polynomial when the physical inverse trace diverges. The feedback eigenbasis
may vary arbitrarily, as may the speed at which the inverse trace diverges. -/
theorem determinant_outgrows_polynomials {k : ℕ} {P J : ℝ → Mat k k}
    {c g : ℝ} (hc : 0 ≤ c) (hg : 0 < g)
    (hJ : ∀ s ≥ 1, ∀ i j, HasDerivWithinAt (fun u => J u i j)
      ((((c/s) • (1 : Mat k k) + g • P s)*J s) i j) (Ici 1) s)
    (hpos : ∀ s ≥ 1, 0 < (J s).det)
    (hlim : Tendsto (fun s => s*(P s).trace) atTop atTop) (d : ℕ) :
    Tendsto (fun s : ℝ => (J s).det / s^d) atTop atTop := by
  let L (s : ℝ) := Real.log (J s).det
  let rate (s : ℝ) := (c/s)*(k:ℝ)+g*(P s).trace
  have hL (s : ℝ) (hs : 1 ≤ s) : HasDerivWithinAt L (rate s) (Ici 1) s := by
    have hd := HebbianEigenvolume.det_deriv_of_left_mul (hJ s hs)
    apply (hd.log (hpos s hs).ne').congr_deriv
    simp [rate,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul, (hpos s hs).ne']
  let p : ℝ := d+1
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hlim.eventually_ge_atTop (p/g)).and
    (eventually_ge_atTop (1:ℝ)))
  have hT1 := (hT T le_rfl).2
  have hMon : MonotoneOn (fun s => L s-p*Real.log s) (Ici T) := by
    have hd (s : ℝ) (hs : T ≤ s) := ((hL s (hT1.trans hs)).mono (Ici_subset_Ici.mpr hT1)).sub
      ((Real.hasDerivAt_log (zero_lt_one.trans_le (hT1.trans hs)).ne').hasDerivWithinAt.const_mul p)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    intro s hs
    have ht := hT s (interior_subset hs)
    have hsp := zero_lt_one.trans_le ht.2
    have hpg := (div_le_iff₀' hg).mp ht.1
    have hp : p/s ≤ g*(P s).trace := (div_le_iff₀ hsp).mpr (by linarith only [hpg])
    have hnon : 0 ≤ c/s*(k:ℝ) := by positivity
    dsimp only [rate]
    rw [← div_eq_mul_inv]
    linarith
  have hb : Tendsto (fun s : ℝ => L s-(d:ℝ)*Real.log s) atTop atTop := by
    have hl : Tendsto (fun s : ℝ => (L T-p*Real.log T)+Real.log s) atTop atTop :=
      tendsto_const_nhds.add_atTop Real.tendsto_log_atTop
    apply tendsto_atTop_mono' atTop _ hl
    filter_upwards [eventually_ge_atTop T] with s hs
    have hm := hMon (a:=T) (b:=s) (by simp) hs hs
    dsimp [p] at hm ⊢
    linarith
  apply (Real.tendsto_exp_atTop.comp hb).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  simp only [Function.comp_def,L,Real.exp_sub,Real.exp_log (hpos s hs),
    Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hs)]

end HebbianMissingInputVolume
