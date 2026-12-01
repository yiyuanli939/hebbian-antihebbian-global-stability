import Mathlib

/-!
Exact arithmetic for the three-input, two-output example in CodexFbKernel.md.
The theorem evaluates the derived trace formula for every real penalty weight.
-/

namespace CheckFb

open Matrix

def stateM : Matrix (Fin 2) (Fin 2) ℝ := !![6,2;2,1]
noncomputable def stateH : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,-1;-1,3]
def stateS : Matrix (Fin 2) (Fin 2) ℝ := !![125,0;0,1]
def stateT : Matrix (Fin 2) (Fin 2) ℝ := !![5,0;0,1]
noncomputable def stateQ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![783725/4,57925/2;57925/2,4910]
noncomputable def stateK (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/5+b/75,2*b/31;2*b/31,1]

theorem eval_derivative (b : ℝ) :
    2 * trace (stateQ * (stateK b * stateH + stateH * stateK b))
      + 4 * trace (stateM * stateM)
      - 4 * trace (stateS * (stateK b + stateH))
      + 2*b * trace ((stateM - stateT) * (stateM - stateH * stateS * stateH))
        = -3827/2 - 666789/31*b := by
  simp [trace, diag, Matrix.mul_apply, Fin.sum_univ_two, stateM, stateH, stateS, stateT,
    stateQ, stateK]
  ring

end CheckFb
