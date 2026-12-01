import Mathlib

namespace HebbianLyapunovWindow

/-- Combine the three differential estimates for J, r²/2 and z²/2.
All constants are exact rationals. It suffices to assume nonnegativity of r and z.
The variables q and d need no lower bounds in this implication. -/
theorem absorb {q r z d dJ dR dZ : ℝ}
    (hr : 0 ≤ r) (hz : 0 ≤ z) (hr20 : r ≤ 20) (hd : d ≤ 1/20000)
    (hJ : q^2/3 - 28*q*z ≤ dJ)
    (hR : dR ≤ -2*r^2 + 218*r*z + 5*r*q^2)
    (hZ : dZ ≤ -(4-1872*d)*z^2 + 50*d*r*z) :
    7/75*q^2 + 1/1000*r^2 + 3297/5*z^2 ≤ dJ - dR/1000 - 1000*dZ := by
  have rq := mul_le_mul_of_nonneg_right hr20 (sq_nonneg q)
  have dz := mul_le_mul_of_nonneg_right hd (sq_nonneg z)
  have drz := mul_le_mul_of_nonneg_right hd (mul_nonneg hr hz)
  have young_q : 28*q*z ≤ (14/100)*q^2 + 1400*z^2 := by
    nlinarith [sq_nonneg (q - 100*z)]
  have young_r : (2718/1000)*r*z ≤ (1/1000)*r^2 + 1847*z^2 := by
    nlinarith [sq_nonneg (r - 1359*z), sq_nonneg z]
  nlinarith [sq_nonneg q, sq_nonneg z]

end HebbianLyapunovWindow
