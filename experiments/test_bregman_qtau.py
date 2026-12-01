#!/usr/bin/env python3
"""
Test scale-invariant nonlinear lifts of Codex's transverse linearization block L_{ij}:
  Q_tilde(W,M)   = 2 tr((P - I)^2) + (1/tau - 2) tr((M^-1 S - I)^2)
  Breg_tau(W,M)  = 2 Breg(P || I) + (1/tau - 2) Breg(M^-1/2 S M^-1/2 || I)
  RevBreg(W,M)   = 2 Breg(I || P) + (1/tau - 2) Breg(I || M^-1/2 S M^-1/2)
  MixBreg(W,M)   = 2 Breg(P || I) + (1/tau - 2) Breg(I || M^-1/2 S M^-1/2)
  Jeff_tau(W,M)  = 2 Jeff(P, I) + (1/tau - 2) Jeff(M^-1/2 S M^-1/2, I)
on k = n = 2 (and k = 2, n = 3) for 0 < tau <= 1/2 on P >= 2*tau*I and along actual trajectories!
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM, rk4_step
)
from adversarial_lyapunov_search import make_absorbing_state

def eval_family(W, M, A, tau):
    Minv = inv2(M)
    F = mat_mul(Minv, W)
    P = mat_mul(F, mat_T(F))
    S = mat_mul(mat_mul(F, A), mat_T(F))
    Pinv = inv2(P)
    MS = mat_mul(Minv, S)
    detP = det2(P)
    detMS = det2(MS)
    if detP <= 1e-15 or detMS <= 1e-15:
        raise ValueError("Non-SPD P or MS")
    MSinv = inv2(MS)  # S^-1 M
    I2 = diag_mat([1.0, 1.0])
    PmI = mat_add(P, I2, 1.0, -1.0)
    MSmI = mat_add(MS, I2, 1.0, -1.0)

    a = 1.0 / tau - 2.0
    bP = mat_tr(P) - math.log(detP) - 2.0
    rbP = mat_tr(Pinv) + math.log(detP) - 2.0
    bU = mat_tr(MS) - math.log(detMS) - 2.0
    rbU = mat_tr(MSinv) + math.log(detMS) - 2.0
    qP = mat_tr(mat_mul(PmI, PmI))
    qU = mat_tr(mat_mul(MSmI, MSmI))

    return {
        "Q_tilde": 2.0 * qP + a * qU,
        "Breg_tau": 2.0 * bP + a * bU,
        "RevBreg_tau": 2.0 * rbP + a * rbU,
        "Mix_bP_rbU": 2.0 * bP + a * rbU,
        "Mix_rbP_bU": 2.0 * rbP + a * bU,
        "Jeff_tau": 2.0 * (bP + rbP) + a * (bU + rbU),
        "Breg_2a": 2.0 * bP + 2.0 * a * bU,
        "Breg_halfa": 2.0 * bP + 0.5 * a * bU,
    }

def exact_d_family(W, M, A, tau):
    dW, dM = rhs_WM(W, M, A, tau)
    # Use tiny adaptive eps relative to state norms
    scale = max(1.0, math.sqrt(mat_frob_sq(dW) + mat_frob_sq(dM)))
    eps = 1e-7 / scale
    vp = eval_family(mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps), A, tau)
    vm = eval_family(mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps), A, tau)
    v0 = eval_family(W, M, A, tau)
    return {k: (v0[k], (vp[k] - vm[k]) / (2.0 * eps)) for k in v0}

def main():
    rng = random.Random(777)
    A = diag_mat([100.0, 1.0])
    print("=== Adversarial test on P >= 2*tau*I, k=n=2, A=diag(100,1), 4000 states ===")
    for tau in [0.10, 0.25, 0.45]:
        print(f"\n-- tau = {tau} (a = {1/tau - 2:.2f}) --")
        stats = {}
        ok = 0
        for _ in range(4000):
            W, M = make_absorbing_state(rng, 2, tau, extreme=True)
            try:
                res = exact_d_family(W, M, A, tau)
            except ValueError:
                continue
            ok += 1
            for k, (val, dv) in res.items():
                if k not in stats:
                    stats[k] = [0, -1e99]
                if dv > 1e-7:
                    stats[k][0] += 1
                if val > 1e-9 and dv / val > stats[k][1]:
                    stats[k][1] = dv / val
        print(f"  {'Functional':16s} {'viol/ok':>12} {'max dV/V':>14}")
        for k, (v, mx) in stats.items():
            print(f"  {k:16s} {v:5d}/{ok:<6d} {mx:+14.4e}")

    print("\n=== Local neighborhood test around E_0 (k=n=2, A=diag(1000,1), radius=0.05) ===")
    A_big = diag_mat([1000.0, 1.0])
    for tau in [0.05, 0.25, 0.45, 0.49, 0.51]:
        stats = {}
        ok = 0
        for _ in range(2000):
            th = rng.uniform(0, 2*math.pi)
            c, s = math.cos(th), math.sin(th)
            U = [[c, -s], [s, c]]
            Mstar = mat_mul(mat_mul(U, A_big), mat_T(U))
            Wstar = mat_mul(U, A_big)
            # Scale-relative perturbation in U-frame
            dF = [[rng.gauss(0, 0.02) for _ in range(2)] for _ in range(2)]
            F = mat_add(U, mat_mul(U, dF))
            dM_rel = [[rng.gauss(0, 0.02), rng.gauss(0, 0.02)], [0.0, rng.gauss(0, 0.02)]]
            dM_rel[1][0] = dM_rel[0][1]
            # M = U (A^{1/2} (I + dM_rel) A^{1/2}) U^T
            A12 = diag_mat([math.sqrt(1000.0), 1.0])
            M = mat_mul(mat_mul(U, mat_mul(A12, mat_mul(mat_add(diag_mat([1.0,1.0]), dM_rel), A12))), mat_T(U))
            W = mat_mul(M, F)
            try:
                res = exact_d_family(W, M, A_big, tau)
            except ValueError:
                continue
            ok += 1
            for k, (val, dv) in res.items():
                if k not in stats:
                    stats[k] = [0, -1e99]
                if dv > 1e-9:
                    stats[k][0] += 1
                if val > 1e-12 and dv / val > stats[k][1]:
                    stats[k][1] = dv / val
        print(f"  tau={tau:4.2f} (ok={ok}): Q_tilde viol={stats['Q_tilde'][0]:4d} (max={stats['Q_tilde'][1]:+.2e}) | Breg_tau viol={stats['Breg_tau'][0]:4d} (max={stats['Breg_tau'][1]:+.2e}) | Jeff_tau viol={stats['Jeff_tau'][0]:4d} (max={stats['Jeff_tau'][1]:+.2e})")

if __name__ == "__main__":
    main()
