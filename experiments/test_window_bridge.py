#!/usr/bin/env python3
"""
Test bridging Codex's left window (tau * kappa <= 2 via Phi = 2 L0 - L)
and right window (tau -> 1/2^- via polar Lyapunov L = tr(S) - alpha/2 ||M-S||^2 - beta/2 ||G-M^2||^2)
on the EXACT spectral box of complete interior orbits:
  lam_min I <= M <= lam_max I,
  lam_min I <= B = (W W^T)^{1/2} <= lam_max I,
  W W^T >= 2 * tau * M^2.

Tests:
1. Exact polar Lyapunov family L_{alpha, beta} across tau in (0, 0.5] for kappa = 5, 10, 100.
2. Alternative envelope gap functions L_0(W) - beta * h(M, T) (where T = (W A W^T)^{1/3})
   that avoid the -||U||^2 overshoot penalty of L(W, M) - L_0(W).
3. Hybrid envelope + polar Lyapunov candidates.
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM
)

def sym2_eigh(X):
    """Exact eigendecomposition of 2x2 symmetric matrix X = Q diag(l1, l2) Q^T."""
    a, b, d = X[0][0], X[0][1], X[1][1]
    tr = a + d
    diff = a - d
    disc = math.sqrt(max(0.0, diff * diff + 4.0 * b * b))
    l1 = 0.5 * (tr - disc)
    l2 = 0.5 * (tr + disc)
    if abs(b) < 1e-15:
        if a <= d:
            Q = [[1.0, 0.0], [0.0, 1.0]]
        else:
            Q = [[0.0, 1.0], [1.0, 0.0]]
    else:
        # eigenvector for l1: (a - l1) x + b y = 0 => [-b, a - l1]
        vx, vy = -b, a - l1
        nv = math.hypot(vx, vy)
        vx /= nv; vy /= nv
        Q = [[vx, -vy], [vy, vx]]
    return (l1, l2), Q

def sym2_pow(X, p):
    (l1, l2), Q = sym2_eigh(X)
    if l1 <= 1e-15:
        raise ValueError(f"Non-SPD sym2_pow l1={l1}")
    D = diag_mat([l1 ** p, l2 ** p])
    return mat_mul(mat_mul(Q, D), mat_T(Q))

def sym2_log(X):
    (l1, l2), Q = sym2_eigh(X)
    if l1 <= 1e-15:
        raise ValueError(f"Non-SPD sym2_log l1={l1}")
    D = diag_mat([math.log(l1), math.log(l2)])
    return mat_mul(mat_mul(Q, D), mat_T(Q))

def sample_spectral_box_state(rng, A, tau):
    """
    Sample (W, M) strictly inside the exact complete-orbit spectral box:
      l I <= M <= a I,  l I <= B = (W W^T)^{1/2} <= a I,  B^2 >= 2*tau*M^2.
    """
    n = len(A)
    eigsA = [A[i][i] for i in range(n)]
    lmin, lmax = min(eigsA), max(eigsA)
    # Sample M in [lmin, lmax]
    m1 = math.exp(rng.uniform(math.log(lmin), math.log(lmax)))
    m2 = math.exp(rng.uniform(math.log(lmin), math.log(lmax)))
    thM = rng.uniform(0, math.pi)
    cM, sM = math.cos(thM), math.sin(thM)
    M = [[m1*cM*cM + m2*sM*sM, (m1-m2)*cM*sM], [(m1-m2)*cM*sM, m1*sM*sM + m2*cM*cM]]
    # Sample G = B^2 such that lmin^2 I <= G <= lmax^2 I and G >= 2*tau*M^2
    # Construct G = 2*tau*M^2 + (1 - 2*tau)*M_avg^2 (EXACTLY the form on complete orbits!)
    # where M_avg^2 is a convex combination of SPD matrices with spectrum in [lmin^2, lmax^2]!
    if rng.random() < 0.7:
        # Exact complete-orbit convex hull representation!
        m1b = math.exp(rng.uniform(math.log(lmin), math.log(lmax)))
        m2b = math.exp(rng.uniform(math.log(lmin), math.log(lmax)))
        thB = rng.uniform(0, math.pi)
        cB, sB = math.cos(thB), math.sin(thB)
        Mbar2 = [[m1b*m1b*cB*cB + m2b*m2b*sB*sB, (m1b*m1b - m2b*m2b)*cB*sB],
                 [(m1b*m1b - m2b*m2b)*cB*sB, m1b*m1b*sB*sB + m2b*m2b*cB*cB]]
        M2 = mat_mul(M, M)
        G = mat_add(M2, Mbar2, 2.0 * tau, 1.0 - 2.0 * tau)
    else:
        # Extreme boundary: Mbar2 = lmin^2 I or lmax^2 I or rank-1 mix
        M2 = mat_mul(M, M)
        val = lmin * lmin if rng.random() < 0.5 else lmax * lmax
        G = mat_add(M2, diag_mat([val, val]), 2.0 * tau, 1.0 - 2.0 * tau)
    B = sym2_pow(G, 0.5)
    # Random 2 x n orthonormal U (Stiefel)
    v1 = [rng.gauss(0, 1) for _ in range(n)]
    n1 = math.sqrt(sum(x*x for x in v1))
    v1 = [x/n1 for x in v1]
    v2 = [rng.gauss(0, 1) for _ in range(n)]
    dot = sum(x*y for x, y in zip(v1, v2))
    v2 = [y - dot*x for x, y in zip(v1, v2)]
    n2 = math.sqrt(sum(x*x for x in v2))
    v2 = [x/n2 for x in v2]
    U = [v1, v2]
    W = mat_mul(B, U)
    return W, M

def eval_candidates(W, M, A, tau):
    G = mat_mul(W, mat_T(W))
    B = sym2_pow(G, 0.5)
    Binv = sym2_pow(G, -0.5)
    U = mat_mul(Binv, W)
    S_polar = mat_mul(mat_mul(U, A), mat_T(U))
    J = mat_tr(S_polar)
    R = mat_add(M, S_polar, 1.0, -1.0)
    D = mat_add(G, mat_mul(M, M), 1.0, -1.0)
    r2 = 0.5 * mat_frob_sq(R)
    z2 = 0.5 * mat_frob_sq(D)

    # Envelope quantities: Sw = W A W^T, T = Sw^{1/3}
    Sw = mat_mul(mat_mul(W, A), mat_T(W))
    T = sym2_pow(Sw, 1.0 / 3.0)
    T2 = mat_mul(T, T)
    L0 = 1.5 * mat_tr(T2) - mat_tr(G)
    Minv = inv2(M)
    L_sad = mat_tr(mat_mul(Minv, Sw)) + 0.5 * mat_tr(mat_mul(M, M)) - mat_tr(G)
    gap_L = L_sad - L0  # >= 0

    # Alternative gap functions between M and T (all degree 2, zero & critical at M = T):
    # 1. Quadratic: 1/2 ||M - T||_F^2
    dm = mat_add(M, T, 1.0, -1.0)
    gap_quad = 0.5 * mat_frob_sq(dm)
    # 2. Scale-relative Frobenius: 1/2 ||T^{-1/2} M T^{-1/2} - I||_F^2? (degree 0)
    #    Better degree 2: tr(T^2 (log T - log M))? No, non-commuting log is subtle;
    #    Try Bregman of M^2 vs T^2 or M^3/3 - M^2 T + 2/3 T^3 (Wait: tr(M^3/3 - M^2 T) is degree 3!)
    #    Scale-free degree 2: tr(M T^-1 M) - ... wait:
    #    Symmetrized degree 2: tr(T^-1 M^3)? No, tr(T M^-1 T^2) = tr(M^-1 T^3) IS gap_L!
    #    Dual (swapping M <-> T in gap_L): tr(T^-1 M^3) + 1/2 tr(T^2) - 3/2 tr(M^2)?
    #    Wait: at M=T, grad_M(tr(T^-1 M^3) - 3/2 tr(M^2)) = 3 T^-1 M^2 - 3 M = 0!
    #    And for scalar m, t > 0: m^3/t + t^2/2 - 3 m^2/2 = (m - t)^2 (2m + t)/(2t) >= 0!!
    Tinv = sym2_pow(Sw, -1.0 / 3.0)
    M2 = mat_mul(M, M)
    M3 = mat_mul(M2, M)
    gap_dual = mat_tr(mat_mul(Tinv, M3)) + 0.5 * mat_tr(T2) - 1.5 * mat_tr(M2)

    # 3. Squared-root gap: tr(M^2 + T^2 - 2 M^{1/2} T M^{1/2}) = ||M - T||? No:
    #    Try ||M^{3/2} - T^{3/2}||? Degree 3. Try ||M^{1/2} - T^{1/2}||_F^2? Degree 1.
    #    Try tr(M T^-1 M T^-1 ...) no, degree 2: tr(M^2 T^-1 M)? No.
    #    Try 1/2 ||M^{1/2} T^{-1/2} M^{1/2} - T||?
    #    Try degree-2 geometric mean: tr(M^2/2 + T^2/2 - M T) = gap_quad.
    #    Try mixed (1/2) gap_L + (1/2) gap_dual!
    #    Try tr(S^{1/2} M^{-1} S^{1/2})... that's tr(M^{-1} S) = gap_L.
    #    Try weighted-by-T: tr((M - T) T (M - T)) (degree 3) or tr((M - T) T^{-1} (M - T)) (degree 1)
    #    Wait: ALSO check log-det gap weighted by tr(T^2) or scale-free L0/tr(G)? No, L0 = (3/2)tr(T^2)-tr(G)
    #    Check L_0(W) with M-vs-B gap: ||M - B||_F^2!
    #    Note at equilibrium M = B = T!
    dMB = mat_add(M, B, 1.0, -1.0)
    gap_MB = 0.5 * mat_frob_sq(dMB)
    #    And log-spectral gap: tr(M^2) - 2 tr(M B) + tr(B^2) = 2 gap_MB.
    #    Check exact cone defect tr(G - 2 tau M^2) or ||G - M^2||^2.
    return {
        "J": J, "r2": r2, "z2": z2,
        "L0": L0, "gap_L": gap_L, "gap_quad": gap_quad,
        "gap_dual": gap_dual, "gap_MB": gap_MB,
    }

def deriv_candidates(W, M, A, tau):
    dW, dM = rhs_WM(W, M, A, tau)
    scale = max(1.0, math.sqrt(mat_frob_sq(dW) + mat_frob_sq(dM)))
    eps = 1e-7 / scale
    vp = eval_candidates(mat_add(W, dW, 1, eps), mat_add(M, dM, 1, eps), A, tau)
    vm = eval_candidates(mat_add(W, dW, 1, -eps), mat_add(M, dM, 1, -eps), A, tau)
    return {k: (vp[k] - vm[k]) / (2.0 * eps) for k in vp}

def test_case(diagA, taus, n_samples=2500):
    rng = random.Random(2026)
    A = diag_mat(diagA)
    kappa = max(diagA) / min(diagA)
    print(f"\n================ A = {diagA} (kappa = {kappa:.1f}, left window tau <= {2/kappa:.3f}) ================")
    for tau in taus:
        # Collect derivative vectors to check multiple combinations at once!
        dlist = []
        for _ in range(n_samples):
            W, M = sample_spectral_box_state(rng, A, tau)
            try:
                d = deriv_candidates(W, M, A, tau)
                dlist.append(d)
            except ValueError:
                continue
        N = len(dlist)
        # 1. Check Codex envelope: L0 - gap_L = 2 L0 - L
        v_env = sum(1 for d in dlist if d["L0"] - d["gap_L"] < -1e-7)
        # 2. Check L0 - beta * gap_quad for best beta in grid
        best_quad = (N, None)
        for b in [0.1, 0.3, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0]:
            v = sum(1 for d in dlist if d["L0"] - b * d["gap_quad"] < -1e-7)
            if v < best_quad[0]: best_quad = (v, b)
        # 3. Check L0 - beta * gap_dual
        best_dual = (N, None)
        for b in [0.1, 0.3, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0]:
            v = sum(1 for d in dlist if d["L0"] - b * d["gap_dual"] < -1e-7)
            if v < best_dual[0]: best_dual = (v, b)
        # 4. Check L0 - b1*gap_L - b2*gap_dual (symmetrized!)
        best_mix = (N, None)
        for b1 in [0.0, 0.25, 0.5, 1.0]:
            for b2 in [0.0, 0.25, 0.5, 1.0, 2.0]:
                if b1 == 0 and b2 == 0: continue
                v = sum(1 for d in dlist if d["L0"] - b1 * d["gap_L"] - b2 * d["gap_dual"] < -1e-7)
                if v < best_mix[0]: best_mix = (v, (b1, b2))
        # 5. Check Polar Lyapunov J - a*r2 - b*z2 over grid
        best_pol = (N, None)
        for a in [1e-4, 1e-3, 5e-3, 0.02, 0.05, 0.1, 0.25]:
            for b in [1e-3, 1e-2, 0.05, 0.2, 1.0, 5.0, 25.0]:
                v = sum(1 for d in dlist if d["J"] - a * d["r2"] - b * d["z2"] < -1e-7)
                if v < best_pol[0]: best_pol = (v, (a, b))
        # 6. Check Hybrid: L0 + c*J - b1*gap_L - b2*gap_dual - b3*z2
        best_hyb = (N, None)
        for cJ in [0.0, 0.5, 2.0]:
            for bq in [0.5, 1.0, 2.0]:
                for bz in [0.0, 0.05, 0.2, 1.0]:
                    v = sum(1 for d in dlist if d["L0"] + cJ * d["J"] - bq * d["gap_quad"] - bz * d["z2"] < -1e-7)
                    if v < best_hyb[0]: best_hyb = (v, (cJ, bq, bz))
        print(f"  tau={tau:4.2f} (N={N}): env={v_env:4d} | L0-b*quad={best_quad[0]:4d}(b={best_quad[1]}) | L0-b*dual={best_dual[0]:4d}(b={best_dual[1]}) | L0-mix={best_mix[0]:4d}{best_mix[1]} | polar={best_pol[0]:4d}{best_pol[1]} | hyb={best_hyb[0]:4d}{best_hyb[1]}")

if __name__ == "__main__":
    test_case([5.0, 4.0, 1.0], [0.25, 0.40, 0.45, 0.48, 0.50], 1500)
    test_case([10.0, 4.0, 1.0], [0.20, 0.30, 0.40, 0.48, 0.50], 1500)
    test_case([100.0, 10.0, 1.0], [0.05, 0.20, 0.35, 0.48, 0.50], 1500)
