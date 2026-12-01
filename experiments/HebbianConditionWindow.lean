import Mathlib

namespace HebbianConditionWindow

/-- Absorb the residual terms after measuring z in units of ρ³. -/
private theorem rescaled_absorption {ρ q r u L : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr6 : r ≤ 6)
    (hL : q^2 - 288*q*u + (ρ/200)*r^2 - 4*ρ*r*u - r*q^2/25 + 90000*u^2 ≤ L) :
    51/100*q^2 + (ρ/400)*r^2 + 5456*u^2 ≤ L := by
  have hq : 288*q*u ≤ q^2/4 + 82944*u^2 := by
    nlinarith [sq_nonneg (q - 576*u)]
  have hr : 4*r*u ≤ r^2/400 + 1600*u^2 := by
    nlinarith [sq_nonneg (r - 800*u)]
  have hry := mul_le_mul_of_nonneg_left hr hρ.le
  have hu := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg u)
  have hrq := mul_le_mul_of_nonneg_right hr6 (sq_nonneg q)
  linarith only [hL, hq, hry, hu, hrq]

/-- For 0<ρ≤1 and δ≤ρ⁴/500000, the stated three differential estimates
give a strict lower bound for the derivative of J − (ρ/400)r²/2 − (30000/ρ⁶)z²/2.
Here dJ, dR and dZ denote the derivatives of J, r²/2 and z²/2. -/
theorem absorb {ρ δ q r z dJ dR dZ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr : 0 ≤ r) (hr6 : r ≤ 6) (hz : 0 ≤ z) (hδ : δ ≤ ρ^4/500000)
    (hJ : q^2 - 288*q*(z/ρ^3) ≤ dJ)
    (hR : dR ≤ -2*r^2 + 832*r*(z/ρ^3) + (16/ρ)*r*q^2)
    (hZ : dZ ≤ -(4-4352*(δ/ρ^3))*z^2 + 32*δ*r*z) :
    51/100*q^2 + (ρ/400)*r^2 + 5456*(z/ρ^3)^2 ≤
      dJ - (ρ/400)*dR - (30000/ρ^6)*dZ := by
  let u := z/ρ^3
  let e := δ/ρ^3
  have hu : 0 ≤ u := div_nonneg hz (by positivity)
  have he : e ≤ ρ/500000 := by
    apply (div_le_iff₀ (by positivity : 0 < ρ^3)).mpr
    linarith only [hδ]
  have he1 : 4352*e ≤ 1 := by linarith only [he, hρ1]
  have hnoise := mul_le_mul_of_nonneg_right he (mul_nonneg hr hu)
  have hrest := mul_le_mul_of_nonneg_right he1 (sq_nonneg u)
  have hRscaled := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ ρ/400)
  have hZscaled := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 30000/ρ^6)
  have hRalg : (ρ/400)*(-2*r^2 + 832*r*(z/ρ^3) + (16/ρ)*r*q^2) =
      -(ρ/200)*r^2 + (832/400)*ρ*r*u + r*q^2/25 := by
    unfold u
    field_simp
    ring
  have hZalg : (30000/ρ^6)*(-(4-4352*(δ/ρ^3))*z^2 + 32*δ*r*z) =
      -120000*u^2 + 30000*(4352*e)*u^2 + 960000*e*r*u := by
    unfold u e
    field_simp
    ring
  rw [hRalg] at hRscaled
  rw [hZalg] at hZscaled
  change q^2 - 288*q*u ≤ dJ at hJ
  apply rescaled_absorption hρ hρ1 hr6
  linarith only [hJ, hRscaled, hZscaled, hnoise, hrest]

end HebbianConditionWindow
