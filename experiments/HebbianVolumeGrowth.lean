import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HebbianVolumeGrowth

open Set

/-- A trace barrier for the logarithm of the positive-density flow Jacobian.
The hypotheses encode its differential identity and the eventual upper bound
on the active trace.  All derivative assumptions are on the closed time tail. -/
theorem log_volume_lower {a U p T : ℝ} {L B D dB dD : ℝ → ℝ}
    (hT : 0 < T)
    (hL : ∀ t ∈ Ici T, HasDerivWithinAt L (D t * (a - dB t)) (Ici T) t)
    (hB : ∀ t ∈ Ici T, HasDerivWithinAt B (dB t) (Ici T) t)
    (hD : ∀ t ∈ Ici T, HasDerivWithinAt D (dD t) (Ici T) t)
    (hBn : ∀ t ∈ Ici T, B t ≤ U * t)
    (hDn : ∀ t ∈ Ici T, 0 ≤ D t)
    (hDd : ∀ t ∈ Ici T, dD t ≤ 0)
    (hr : ∀ t ∈ Ici T, p / t ≤ (a - U) * D t)
    {s : ℝ} (hs : T ≤ s) :
    L T + D T * (B T - U*T) - p * Real.log T + p * Real.log s ≤ L s := by
  let f := fun t => L t + D t * (B t - U * t) - p * Real.log t
  have hf (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivWithinAt f ((a-U)*D t + dD t*(B t-U*t) - p/t) (Ici T) t := by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht).ne'
    have hd := ((hL t ht).add ((hD t ht).mul
      ((hB t ht).sub ((hasDerivWithinAt_id t (Ici T)).const_mul U)))).sub
      (((Real.hasDerivAt_log ht0).hasDerivWithinAt (s := Ici T)).const_mul p)
    apply hd.congr_deriv
    simp only [id_eq, Pi.sub_apply, mul_one, div_eq_mul_inv]
    ring
  have hm : MonotoneOn f (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    intro t ht
    have hx := interior_subset ht
    linarith [hr t hx, mul_nonneg_of_nonpos_of_nonpos (hDd t hx) (sub_nonpos.mpr (hBn t hx))]
  have h := hm self_mem_Ici hs hs
  dsimp [f] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos (hDn s hs) (sub_nonpos.mpr (hBn s hs))]

end HebbianVolumeGrowth
