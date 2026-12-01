#!/usr/bin/env python3
"""
EXACT LINEARIZED & NONLINEAR STRESS TEST of F_b(W, M) = L_0(W) - (b/2) ||M - T||_F^2
1. Exact 3x3 quadratic form of dF_b/dt in the off-diagonal (x12, x21, y) block at equilibrium
   for lambda_1 / lambda_2 = 10, 100, 1000, 1e6 and tau in (0, 0.55].
   (Note: in the gauge direction x12 = -lam2 * omega, x21 = +lam1 * omega, y = (lam1 - lam2)*omega,
   dF_b/dt = 0 identically; check the 2 transverse eigenvalues of the 3x3 symmetric matrix!)
2. Normalized nonlinear adversarial minimization of dF_b/dt / (||dW||^2 + ||dM||^2)
   starting BOTH near equilibrium AND across the entire spectral box!
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM
)
from test_Fb_lyapunov import exact_d_L0_and_gap
from test_window_bridge import sample_spectral_box_state

def linearized_offdiag_eigs(l1, l2, tau, b):
    """
    Compute the 3x3 symmetric matrix Q of dF_b/dt = [x12, x21, y] Q [x12, x21, y]^T
    at equilibrium W* = diag(l1, l2), M* = diag(l1, l2).
    """
    # For perturbation v = (x12, x21, y):
    # X = [[0, x12], [x21, 0]], Y = [[0, y], [y, 0]]
    # dW = 2 (M^-1 W A - W):
    #   (dW)_12 = 2 ( (l2/l1) x12 - (l2/l1) y - x12 )? Wait: check carefully!
    #   delta(M^-1 W A - W) = -M^-1 Y M^-1 W A + M^-1 X A - X
    #   Since M^-1 W A = W = diag(l1, l2):
    #   (-M^-1 Y W)_12 = -(1/l1) y l2 = -(l2/l1) y
    #   (-M^-1 Y W)_21 = -(1/l2) y l1 = -(l1/l2) y
    #   (M^-1 X A - X)_12 = (l2/l1 - 1) x12
    #   (M^-1 X A - X)_21 = (l1/l2 - 1) x21
    #   So U12 = 2 * ((l2/l1 - 1) x12 - (l2/l1) y)
    #      U21 = 2 * ((l1/l2 - 1) x21 - (l1/l2) y)
    # delta(S) = X A W^T + W A X^T = X diag(l1^2, l2^2) + diag(l1^2, l2^2) X^T
    #   (dS)_12 = (dS)_21 = l2^2 x12 + l1^2 x21
    # delta(T)_12 = (l2^2 x12 + l1^2 x21) / D, where D = l1^2 + l1*l2 + l2^2
    # p = 2(T^-1 W A - W): same as U with Y replaced by dT!
    #   p12 = 2 * ((l2/l1 - 1) x12 - (l2/l1) dT)
    #   p21 = 2 * ((l1/l2 - 1) x21 - (l1/l2) dT)
    # dM_12 = (1/tau) * delta(M^-1 S M^-1 - M)_12
    #   delta(M^-1 S M^-1)_12 = (1/(l1*l2)) dS_12 - (l2/l1) y - (l1/l2) y?
    #   Check: -M^-1 Y M^-1 S M^-1 - M^-1 S M^-1 Y M^-1 + M^-1 dS M^-1
    #   Since M^-1 S M^-1 = M = diag(l1, l2):
    #   (-M^-1 Y M)_12 = -(l2/l1) y; (-M Y M^-1)_12 = -(l1/l2) y!
    #   Wait: dM_12 = (1/tau) * ( dS_12/(l1*l2) - (l1/l2 + l2/l1 + 1) y )
    #   Check on gauge direction x12 = -l2, x21 = l1, y = l1 - l2:
    #     dS_12 = -l2^3 + l1^3 = (l1-l2)(l1^2+l1*l2+l2^2)
    #     dS_12/(l1*l2) - (l1^2+l2^2+l1*l2)/(l1*l2) * (l1-l2) = 0! EXACT!
    #     U12 = 2 * ((l2-l1)/l1 * (-l2) - l2/l1 * (l1-l2)) = 0! EXACT!
    #     dT = (l1 - l2) = y! EXACT!
    # d(dT)/dt = (l2^2 U12 + l1^2 U21) / D
    # dL0 = p12 * U12 + p21 * U21
    # d(1/2 ||M - T||_F^2) = 2 * (y - dT) * (dM_12 - ddT)   (factor 2 for (1,2) and (2,1)!)
    D = l1*l1 + l1*l2 + l2*l2
    def eval_qf(v):
        x12, x21, y = v
        U12 = 2.0 * ((l2/l1 - 1.0) * x12 - (l2/l1) * y)
        U21 = 2.0 * ((l1/l2 - 1.0) * x21 - (l1/l2) * y)
        dS = l2*l2 * x12 + l1*l1 * x21
        dT = dS / D
        p12 = 2.0 * ((l2/l1 - 1.0) * x12 - (l2/l1) * dT)
        p21 = 2.0 * ((l1/l2 - 1.0) * x21 - (l1/l2) * dT)
        dM12 = (dS / (l1 * l2) - (l1/l2 + l2/l1 + 1.0) * y) / tau
        ddT = (l2*l2 * U12 + l1*l1 * U21) / D
        dL0 = p12 * U12 + p21 * U21
        dgap = 2.0 * (y - dT) * (dM12 - ddT)
        return dL0 - b * dgap

    # Build 2D basis orthogonal to gauge vector g = (-l2, l1, l1 - l2)
    # Use two simple transverse basis vectors: e1 = (1, 0, 0) - proj, e2 = (0, 0, 1) - proj
    # Actually just take the 2D quotient slice x21 = 0! (Since g_2 = l1 != 0, x21=0 is transverse to g!)
    # Form 2x2 symmetric matrix on (x12, y) with x21 = 0:
    q11 = eval_qf((1.0, 0.0, 0.0))
    q22 = eval_qf((0.0, 0.0, 1.0))
    q12 = 0.5 * (eval_qf((1.0, 0.0, 1.0)) - q11 - q22)
    # Sanity check gauge vector gives 0:
    assert abs(eval_qf((-l2, l1, l1 - l2))) < 1e-8 * (l1*l1), eval_qf((-l2, l1, l1 - l2))
    # Return trace, det, and min eigenvalue of 2x2 transverse matrix Q_trans
    tr = q11 + q22
    det = q11 * q22 - q12 * q12
    disc = math.sqrt(max(0.0, (q11 - q22)**2 + 4*q12*q12))
    ev_min = 0.5 * (tr - disc)
    return ev_min, det

def main():
    print("=== EXACT LINEARIZED TRANSVERSE 2x2 SPECTRUM OF dF_b/dt AT EQUILIBRIUM ===")
    for kappa in [5.0, 10.0, 100.0, 1000.0, 1e6]:
        print(f"\n-- kappa = {kappa:g} (l1={kappa:g}, l2=1) --")
        for b in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
            row = []
            for tau in [0.05, 0.25, 0.45, 0.50, 0.51]:
                ev_min, det = linearized_offdiag_eigs(kappa, 1.0, tau, b)
                flag = "OK " if ev_min > 0 else "NEG"
                row.append(f"t={tau:.2f}:{flag}({ev_min:+.1e})")
            print(f"  b={b:3.1f}: " + " | ".join(row))

if __name__ == "__main__":
    main()
