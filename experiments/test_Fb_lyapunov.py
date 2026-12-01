#!/usr/bin/env python3
"""
RUTHLESS ADVERSARIAL TEST of the brand-new kappa-independent Lyapunov candidate:
  F_b(W, M) = L_0(W) - (b/2) ||M - T||_F^2 = (3/2) tr(S^{2/3}) - tr(W W^T) - (b/2) ||M - S^{1/3}||_F^2
where S = W A W^T, T = S^{1/3}.
For k = 1, F_3 is an EXACT global kappa-independent Lyapunov function for ALL (w, m) and ALL 0 < tau <= 9/4!
Now test k = 2, n = 3 (non-commuting M and T!) with kappa = 100 and 1000 across tau in (0, 0.55]:
1. On Codex's exact counterexample A=diag(257,4,1), tau=0.25.
2. On 5,000 random states in the exact spectral box AND completely arbitrary (W, M).
3. Direct adversarial hill-climbing minimizing dF_b/dt on the exact spectral box!
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM, random_spd2
)
from test_window_bridge import sym2_eigh, sym2_pow, sample_spectral_box_state

def eval_Fb(W, M, A, b):
    G = mat_mul(W, mat_T(W))
    Sw = mat_mul(mat_mul(W, A), mat_T(W))
    T = sym2_pow(Sw, 1.0 / 3.0)
    T2 = mat_mul(T, T)
    L0 = 1.5 * mat_tr(T2) - mat_tr(G)
    dm = mat_add(M, T, 1.0, -1.0)
    return L0 - 0.5 * b * mat_frob_sq(dm)

def exact_d_L0_and_gap(W, M, A, tau):
    """Exact analytic dL0/dt and d/dt (1/2 ||M - T||_F^2) using Daleckii-Krein Frechet derivative of S^{1/3}."""
    dW, dM = rhs_WM(W, M, A, tau)
    Sw = mat_mul(mat_mul(W, A), mat_T(W))
    (s1, s2), Q = sym2_eigh(Sw)
    if s1 <= 1e-18:
        raise ValueError("singular S")
    t1, t2 = s1 ** (1.0 / 3.0), s2 ** (1.0 / 3.0)
    T = mat_mul(mat_mul(Q, diag_mat([t1, t2])), mat_T(Q))
    Tinv = mat_mul(mat_mul(Q, diag_mat([1.0 / t1, 1.0 / t2])), mat_T(Q))

    # dL0/dt = <2(T^-1 W A - W), dW>
    p = mat_add(mat_mul(mat_mul(Tinv, W), A), W, 2.0, -2.0)
    dL0 = sum(p[i][j] * dW[i][j] for i in range(2) for j in range(len(A)))

    # dS/dt = dW A W^T + W A dW^T
    dS = mat_add(mat_mul(mat_mul(dW, A), mat_T(W)), mat_mul(mat_mul(W, A), mat_T(dW)))
    # Frechet derivative dT of S^{1/3} in Q-eigenbasis:
    # (Q^T dT Q)_{ij} = (Q^T dS Q)_{ij} / (t_i^2 + t_i t_j + t_j^2)
    dS_q = mat_mul(mat_mul(mat_T(Q), dS), Q)
    denom = [[t1*t1 + t1*t1 + t1*t1, t1*t1 + t1*t2 + t2*t2],
             [t2*t2 + t2*t1 + t1*t1, t2*t2 + t2*t2 + t2*t2]]
    dT_q = [[dS_q[i][j] / denom[i][j] for j in range(2)] for i in range(2)]
    dT = mat_mul(mat_mul(Q, dT_q), mat_T(Q))

    dm = mat_add(M, T, 1.0, -1.0)
    d_dm = mat_add(dM, dT, 1.0, -1.0)
    d_gap = sum(dm[i][j] * d_dm[i][j] for i in range(2) for j in range(2))
    return dL0, d_gap

def check_codex_ce():
    print("=== Test 1: Codex's counterexample A=diag(257,4,1), tau=0.25 ===")
    A = diag_mat([257.0, 4.0, 1.0])
    M = diag_mat([4.0 / 3.0, 4.0])
    W = [[math.sqrt(18.0) / 16.0, 0.0, math.sqrt(2286.0) / 16.0], [0.0, 4.0, 0.0]]
    dL0, dgap = exact_d_L0_and_gap(W, M, A, 0.25)
    for b in [0.5, 1.0, 2.0, 3.0]:
        print(f"  b={b:3.1f}: dF_b/dt = {dL0 - b * dgap:+.4f} (dL0={dL0:+.4f}, dgap={dgap:+.4f})")

def test_sweep_and_hillclimb():
    rng = random.Random(2026)
    for diagA in [[100.0, 10.0, 1.0], [1000.0, 10.0, 1.0]]:
        A = diag_mat(diagA)
        print(f"\n=== Test 2: Spectral box 5000 states, A={diagA} ===")
        for tau in [0.05, 0.25, 0.45, 0.50]:
            counts = {b: [0, 1e99] for b in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]}
            for _ in range(5000):
                W, M = sample_spectral_box_state(rng, A, tau)
                try:
                    dL0, dgap = exact_d_L0_and_gap(W, M, A, tau)
                except ValueError:
                    continue
                for b in counts:
                    v = dL0 - b * dgap
                    if v < -1e-7: counts[b][0] += 1
                    if v < counts[b][1]: counts[b][1] = v
            s = " | ".join(f"b={b}:{counts[b][0]}({counts[b][1]:+.1e})" for b in [1.0, 1.5, 2.0, 2.5, 3.0])
            print(f"  tau={tau:4.2f}: {s}")

    print("\n=== Test 3: COMPLETELY ARBITRARY (W, M) (NO box, NO cone!) A=[1000,10,1], 5000 states ===")
    A = diag_mat([1000.0, 10.0, 1.0])
    for tau in [0.05, 0.25, 0.45, 0.50, 0.55]:
        counts = {b: [0, 1e99] for b in [1.0, 1.5, 2.0, 2.5, 3.0]}
        for _ in range(5000):
            M = random_spd2(rng, 1e-2, 1e3)
            W = [[rng.gauss(0, 5.0) for _ in range(3)] for _ in range(2)]
            try:
                dL0, dgap = exact_d_L0_and_gap(W, M, A, tau)
            except ValueError:
                continue
            for b in counts:
                v = dL0 - b * dgap
                if v < -1e-7: counts[b][0] += 1
                if v < counts[b][1]: counts[b][1] = v
        s = " | ".join(f"b={b}:{counts[b][0]}({counts[b][1]:+.1e})" for b in [1.0, 1.5, 2.0, 2.5, 3.0])
        print(f"  tau={tau:4.2f}: {s}")

    print("\n=== Test 4: ADVERSARIAL HILLCLIMB minimizing dF_b/dt on exact spectral box, A=[1000,10,1] ===")
    A = diag_mat([1000.0, 10.0, 1.0])
    lmin, lmax = 1.0, 1000.0
    for b in [1.0, 1.5, 2.0, 2.5, 3.0]:
        for tau in [0.05, 0.25, 0.45, 0.50]:
            best = 1e99
            best_st = None
            for r in range(50):
                W, M = sample_spectral_box_state(rng, A, tau)
                dL0, dgap = exact_d_L0_and_gap(W, M, A, tau)
                cur = dL0 - b * dgap
                step = 0.35
                for s in range(300):
                    scaleW = max(1e-2, math.sqrt(mat_frob_sq(W)))
                    scaleM = max(1e-2, math.sqrt(mat_frob_sq(M)))
                    W2 = [[W[i][j] + rng.gauss(0, step*scaleW) for j in range(3)] for i in range(2)]
                    d00 = rng.gauss(0, step*scaleM); d11 = rng.gauss(0, step*scaleM); d01 = rng.gauss(0, step*scaleM)
                    M2 = [[M[0][0]+d00, M[0][1]+d01], [M[1][0]+d01, M[1][1]+d11]]
                    # Enforce exact spectral box + cone!
                    em1, em2 = eigvals_sym2(M2)
                    if em1 < lmin or em2 > lmax: continue
                    G2 = mat_mul(W2, mat_T(W2))
                    eg1, eg2 = eigvals_sym2(G2)
                    if eg1 < lmin*lmin or eg2 > lmax*lmax: continue
                    C2 = mat_add(G2, mat_mul(M2, M2), 1.0, -2.0*tau)
                    ec1, _ = eigvals_sym2(C2)
                    if ec1 < 0.0: continue
                    try:
                        dL02, dgap2 = exact_d_L0_and_gap(W2, M2, A, tau)
                    except ValueError:
                        continue
                    v2 = dL02 - b * dgap2
                    if v2 < cur:
                        W, M, cur = W2, M2, v2
                    if s % 60 == 59:
                        step *= 0.45
                if cur < best:
                    best = cur
                    best_st = (W, M)
            print(f"  b={b:3.1f}, tau={tau:4.2f}: hillclimb min dF_b/dt = {best:+.6e}")
            if best < -1e-6 and tau <= 0.50:
                W, M = best_st
                G = mat_mul(W, mat_T(W))
                Sw = mat_mul(mat_mul(W, A), mat_T(W))
                T = sym2_pow(Sw, 1.0/3.0)
                print(f"    VIOL: eig(M)={eigvals_sym2(M)}, eig(B)={[math.sqrt(x) for x in eigvals_sym2(G)]}, eig(T)={eigvals_sym2(T)}")

if __name__ == "__main__":
    check_codex_ce()
    test_sweep_and_hillclimb()
