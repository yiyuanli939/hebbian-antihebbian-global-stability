#!/usr/bin/env python3
"""
Test G1(W, M) = tr(M^-1 S) + tr(M F A^-1 F^T) - 2 tr(P) = (1/4) ||M^{-1/2} dW/dt A^{-1/2}||_F^2
for square systems k = n = 2 (and k = n = 3) across tau in (0, 0.55].
Also test whether violations at tau < 0.25 occur only when P has eigenvalues < 1/2 (i.e. 2*tau <= p < 1/2)
or anywhere on P >= 2*tau*I!
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM
)
from adversarial_lyapunov_search import make_absorbing_state
from check_frob_yz import exact_d_terms

def test_g1_tau_sweep():
    rng = random.Random(31415)
    A = diag_mat([1000.0, 1.0])
    print("=== G1 exact dG1/dt sweep for k=n=2, A=diag(1000, 1), 10000 extreme states on P >= 2*tau*I ===")
    print(f"  {'tau':>6} {'viol/10000':>12} {'max_dG1':>14} {'max_dG1/G1':>14} {'min_p_at_viol':>15}")
    for tau in [0.05, 0.10, 0.20, 0.24, 0.25, 0.26, 0.35, 0.45, 0.49, 0.50, 0.51]:
        viol = 0
        max_dg = -1e99
        max_ratio = -1e99
        max_pmin_viol = -1.0
        for _ in range(10000):
            W, M = make_absorbing_state(rng, 2, tau, extreme=True)
            val, dv = exact_d_terms(W, M, A, tau)["G1_dWnorm"]
            if dv > max_dg:
                max_dg = dv
            if val > 1e-12 and dv / val > max_ratio:
                max_ratio = dv / val
            if dv > 1e-9:
                viol += 1
                Minv = inv2(M)
                F = mat_mul(Minv, W)
                P = mat_mul(F, mat_T(F))
                pmin, _ = eigvals_sym2(P)
                max_pmin_viol = max(max_pmin_viol, pmin)
        pstr = f"{max_pmin_viol:.4f}" if viol > 0 else "none"
        print(f"  {tau:6.2f} {viol:12d} {max_dg:+14.4e} {max_ratio:+14.4e} {pstr:>15}")

    # Also test WITHOUT P >= 2*tau*I constraint (arbitrary W, M) at tau = 0.25, 0.4, 0.5!
    print("\n=== G1 on COMPLETELY ARBITRARY (W, M) (NO P >= 2*tau*I constraint!), k=n=2 ===")
    for tau in [0.25, 0.35, 0.50]:
        viol = 0
        max_dg = -1e99
        max_ratio = -1e99
        for _ in range(10000):
            W, M = make_absorbing_state(rng, 2, 0.001, extreme=True)
            val, dv = exact_d_terms(W, M, A, tau)["G1_dWnorm"]
            if dv > max_dg: max_dg = dv
            if val > 1e-12 and dv / val > max_ratio: max_ratio = dv / val
            if dv > 1e-9: viol += 1
        print(f"  tau={tau:4.2f}: viol={viol:5d}/10000, max_dG1={max_dg:+.3e}, max_dG1/G1={max_ratio:+.3e}")

    # Check if there's an adversarial state near equilibrium for tau=0.25, 0.35, 0.49
    print("\n=== Local / near-equilibrium adversarial check on k=n=2 ===")
    for tau in [0.10, 0.25, 0.35, 0.49, 0.50, 0.51]:
        viol = 0
        max_ratio = -1e99
        for _ in range(10000):
            th = rng.uniform(0, 2*math.pi)
            c, s = math.cos(th), math.sin(th)
            U = [[c, -s], [s, c]]
            # Equilibrium: F* = U, M* = U A U^T, W* = U A
            Mstar = mat_mul(mat_mul(U, A), mat_T(U))
            Wstar = mat_mul(U, A)
            eps_s = 10.0 ** rng.uniform(-4, -0.5)
            dW0 = [[rng.gauss(0, eps_s * (1000.0 if j == 0 else 1.0)) for j in range(2)] for i in range(2)]
            dM0 = [[rng.gauss(0, eps_s * 100.0), rng.gauss(0, eps_s * 10.0)], [0.0, rng.gauss(0, eps_s)]]
            dM0[1][0] = dM0[0][1]
            W = mat_add(Wstar, dW0)
            M = mat_add(Mstar, dM0)
            ev1, _ = eigvals_sym2(M)
            if ev1 <= 1e-6:
                continue
            val, dv = exact_d_terms(W, M, A, tau)["G1_dWnorm"]
            if val > 1e-14:
                r = dv / val
                if r > max_ratio: max_ratio = r
                if dv > 1e-12: viol += 1
        print(f"  near-eq tau={tau:4.2f}: viol={viol:5d}, max_dG1/G1={max_ratio:+.4e}")

if __name__ == "__main__":
    test_g1_tau_sweep()
