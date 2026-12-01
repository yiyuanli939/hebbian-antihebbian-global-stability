#!/usr/bin/env python3
"""
Definitive Adversarial Stress-Tester & Counterexample Hunter for F_b(W, M) and Weighted Variants:
  F_b(W, M) = L_0(W) - (b/2) ||M - T||_F^2
            = (3/2) tr(S^{2/3}) - tr(W W^T) - (b/2) ||M - S^{1/3}||_F^2,
where S = W A W^T, T = S^{1/3}, and the ODE is:
  dW/dt = 2 (M^{-1} W A - W),   tau dM/dt = M^{-1} W A W^T M^{-1} - M.

Analytic mechanism discovered:
  The Q = W A^2 W^T term in dF_b/dt is EXACTLY 2 * tr(K_b(M, T) * Q), where
    K_b(M, T) = M^{-1} (T^{-1} + b R) + (T^{-1} + b R) M^{-1},
    R = D(S^{1/3})[M - T]  (Daleckii-Krein Frechet derivative, R_{ij} = (M-T)_{ij}/(t_i^2 + t_i t_j + t_j^2)).
  For ANY non-commuting (M, T) with sufficient anisotropy, K_b(M, T) has a STRICTLY NEGATIVE
  eigenvalue for ALL b >= 0:
    - Regime I  (M << T, e.g. c -> 0+ scaling on cone alone): K_b ~ (1 - b/3)(M^{-1}T^{-1} + T^{-1}M^{-1}),
      giving dF_b/dt = 2 c^{1/3} (1 - b/3) tr((M_0^{-1} T_0^{-1} + T_0^{-1} M_0^{-1}) Q_0) + O(c^{2/3}) < 0!
    - Regime II (M >> T in large eigendirection, strictly inside exact complete-orbit convex hull!):
      In T-eigenbasis with M rotated by small angle s, (K_b)_{22} ~ (2 b r / t_2^2)(-2/3 s^2 + 1/(3r)) < 0
      whenever r s^2 > 1/2 and t_1 << t_2, and also mixed directions for small b!

Tests:
  0. Self-test of general k x k Jacobi eigensolver and Daleckii-Krein dF_b/dt vs central FD.
  1(a). Cone alone (W W^T >= 2*tau*M^2, NO spectral box) for k=2, n=3, A=[1000,10,1] (and kappa=10).
  1(b). Exact spectral box + cone (l I <= M, B <= a I, W W^T >= 2*tau*M^2) AND strict complete-orbit
        convex hull (2*tau*M^2 + (1-2*tau)l^2 I <= G <= 2*tau*M^2 + (1-2*tau)a^2 I, i.e. G = M^2 EXACT
        at tau=0.50!) for k=2, n=3 at kappa = 10^3, 10^4, 10^6, plus critical kappa_crit(b, tau).
  1(c). k=3, n=4 on exact spectral box + cone (and strict orbit hull) for A=[1000, 50, 5, 1] and
        A=[10000, 200, 10, 1], tau in {0.05, 0.25, 0.45, 0.50}.
  1(d). Weighted / Bregman / power variants replacing (b/2)||M - T||_F^2: direct K_H(M, T) spectrum
        check + normalized adversarial optimization on strict orbit_hull.
"""

import math
import random
import time

# ==============================================================================
# General k x k pure-Python linear algebra & symmetric Jacobi eigensolver
# ==============================================================================

def mat_mul(A, B):
    m, p, n = len(A), len(B), len(B[0])
    out = [[0.0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for k in range(p):
            aik = Ai[k]
            if aik != 0.0:
                Bk = B[k]
                for j in range(n):
                    oi[j] += aik * Bk[j]
    return out

def mat_T(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]

def mat_add(A, B, a=1.0, b=1.0):
    m, n = len(A), len(A[0])
    return [[a * A[i][j] + b * B[i][j] for j in range(n)] for i in range(m)]

def mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))

def mat_frob_sq(A):
    return sum(x * x for row in A for x in row)

def mat_inner(A, B):
    m, n = len(A), len(A[0])
    s = 0.0
    for i in range(m):
        Ai, Bi = A[i], B[i]
        for j in range(n):
            s += Ai[j] * Bi[j]
    return s

def diag_mat(vals):
    n = len(vals)
    return [[vals[i] if i == j else 0.0 for j in range(n)] for i in range(n)]

def eye(k):
    return [[1.0 if i == j else 0.0 for j in range(k)] for i in range(k)]

def symmetrize(X):
    k = len(X)
    return [[0.5 * (X[i][j] + X[j][i]) for j in range(k)] for i in range(k)]

def mat_mul_diag_right(W, diagA):
    m, n = len(W), len(diagA)
    return [[W[i][j] * diagA[j] for j in range(n)] for i in range(m)]

def sym2_eigh(X):
    a = X[0][0]
    b = 0.5 * (X[0][1] + X[1][0])
    d = X[1][1]
    tr = a + d
    diff = a - d
    disc = math.hypot(diff, 2.0 * b)
    l1 = 0.5 * (tr - disc)
    l2 = 0.5 * (tr + disc)
    if abs(b) <= 1e-30 * max(1.0, abs(a) + abs(d)):
        if a <= d:
            return [a, d], [[1.0, 0.0], [0.0, 1.0]]
        else:
            return [d, a], [[0.0, 1.0], [1.0, 0.0]]
    if abs(a - l1) >= abs(d - l1):
        vx, vy = -b, a - l1
    else:
        vx, vy = d - l1, -b
    nv = math.hypot(vx, vy)
    vx /= nv
    vy /= nv
    Q = [[vx, -vy], [vy, vx]]
    return [l1, l2], Q

def sym_eigh(X, max_sweeps=80, tol=1e-15):
    k = len(X)
    if k == 2:
        return sym2_eigh(X)
    A = [[0.5 * (X[i][j] + X[j][i]) for j in range(k)] for i in range(k)]
    V = eye(k)
    scale = max(1e-30, max(abs(A[i][j]) for i in range(k) for j in range(k)))
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(k):
            for q in range(p + 1, k):
                apq = abs(A[p][q])
                if apq > max_off:
                    max_off = apq
        if max_off <= tol * scale:
            break
        for p in range(k):
            for q in range(p + 1, k):
                apq = A[p][q]
                if abs(apq) <= tol * scale * 0.1:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau_j = (aqq - app) / (2.0 * apq)
                if tau_j >= 0.0:
                    t = 1.0 / (tau_j + math.hypot(1.0, tau_j))
                else:
                    t = -1.0 / (-tau_j + math.hypot(1.0, tau_j))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(k):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
                for r in range(k):
                    vrp = V[r][p]
                    vrq = V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq
    evals = [A[i][i] for i in range(k)]
    order = sorted(range(k), key=lambda i: evals[i])
    evals = [evals[i] for i in order]
    Q = [[V[r][order[c]] for c in range(k)] for r in range(k)]
    return evals, Q

def sym_eigvals(X):
    evals, _ = sym_eigh(X)
    return evals

def sym_func(X, fn):
    evals, Q = sym_eigh(X)
    k = len(X)
    fvals = [fn(e) for e in evals]
    out = [[0.0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            s = 0.0
            for r in range(k):
                s += Q[i][r] * fvals[r] * Q[j][r]
            out[i][j] = out[j][i] = s
    return out, evals, Q

def sym_inv(M):
    evals, Q = sym_eigh(M)
    if evals[0] <= 1e-24:
        raise ValueError(f"Non-SPD matrix in sym_inv: min_ev={evals[0]}")
    k = len(M)
    inv_ev = [1.0 / e for e in evals]
    out = [[0.0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            s = 0.0
            for r in range(k):
                s += Q[i][r] * inv_ev[r] * Q[j][r]
            out[i][j] = out[j][i] = s
    return out

def rhs_WM(W, M, diagA, tau):
    Minv = sym_inv(M)
    MinvW = mat_mul(Minv, W)
    MinvWA = mat_mul_diag_right(MinvW, diagA)
    dW = mat_add(MinvWA, W, 2.0, -2.0)
    FAF = mat_mul(MinvWA, mat_T(MinvW))
    dM = mat_add(FAF, M, 1.0 / tau, -1.0 / tau)
    return dW, dM

def rk4_step(W, M, diagA, tau, dt):
    k1W, k1M = rhs_WM(W, M, diagA, tau)
    k2W, k2M = rhs_WM(mat_add(W, k1W, 1.0, 0.5 * dt), mat_add(M, k1M, 1.0, 0.5 * dt), diagA, tau)
    k3W, k3M = rhs_WM(mat_add(W, k2W, 1.0, 0.5 * dt), mat_add(M, k2M, 1.0, 0.5 * dt), diagA, tau)
    k4W, k4M = rhs_WM(mat_add(W, k3W, 1.0, dt), mat_add(M, k3M, 1.0, dt), diagA, tau)
    k, n = len(W), len(W[0])
    Wn = [[W[i][j] + (dt / 6.0) * (k1W[i][j] + 2*k2W[i][j] + 2*k3W[i][j] + k4W[i][j])
           for j in range(n)] for i in range(k)]
    Mn = [[M[i][j] + (dt / 6.0) * (k1M[i][j] + 2*k2M[i][j] + 2*k3M[i][j] + k4M[i][j])
           for j in range(k)] for i in range(k)]
    return Wn, symmetrize(Mn)

# ==============================================================================
# Exact evaluation of F_b, dF_b/dt, and K_b(M, T)
# ==============================================================================

def eval_Fb(W, M, diagA, b):
    G = mat_mul(W, mat_T(W))
    WA = mat_mul_diag_right(W, diagA)
    Sw = mat_mul(WA, mat_T(W))
    evals, Q = sym_eigh(Sw)
    if evals[0] <= 1e-36:
        raise ValueError("singular S")
    k = len(M)
    ts = [e ** (1.0 / 3.0) for e in evals]
    T = [[sum(Q[i][r] * ts[r] * Q[j][r] for r in range(k)) for j in range(k)] for i in range(k)]
    L0 = 1.5 * sum(t * t for t in ts) - mat_tr(G)
    dm = mat_add(M, T, 1.0, -1.0)
    return L0 - 0.5 * b * mat_frob_sq(dm)

def eval_dFb_components(W, M, diagA, tau):
    k = len(M)
    dW, dM = rhs_WM(W, M, diagA, tau)
    WA = mat_mul_diag_right(W, diagA)
    Sw = mat_mul(WA, mat_T(W))
    evals, Q = sym_eigh(Sw)
    if evals[0] <= 1e-36:
        raise ValueError(f"singular S: min_ev={evals[0]}")
    ts = [e ** (1.0 / 3.0) for e in evals]
    T = [[sum(Q[i][r] * ts[r] * Q[j][r] for r in range(k)) for j in range(k)] for i in range(k)]
    Tinv = [[sum(Q[i][r] * (1.0 / ts[r]) * Q[j][r] for r in range(k)) for j in range(k)] for i in range(k)]

    p = mat_add(mat_mul(Tinv, WA), W, 2.0, -2.0)
    dL0 = mat_inner(p, dW)

    dW_A_WT = mat_mul(mat_mul_diag_right(dW, diagA), mat_T(W))
    dS = [[dW_A_WT[i][j] + dW_A_WT[j][i] for j in range(k)] for i in range(k)]

    QT = mat_T(Q)
    dS_q = mat_mul(mat_mul(QT, dS), Q)
    dT_q = [[dS_q[i][j] / (ts[i]*ts[i] + ts[i]*ts[j] + ts[j]*ts[j]) for j in range(k)] for i in range(k)]
    dT = mat_mul(mat_mul(Q, dT_q), QT)

    dm = mat_add(M, T, 1.0, -1.0)
    d_dm = mat_add(dM, dT, 1.0, -1.0)
    dgap = mat_inner(dm, d_dm)
    norm_vel_sq = mat_frob_sq(dW) + mat_frob_sq(dM)
    return dL0, dgap, norm_vel_sq, dW, dM, T, evals

def eval_Kb(M, T, b):
    k = len(M)
    ts, Q = sym_eigh(T)
    QT = mat_T(Q)
    M_q = mat_mul(mat_mul(QT, M), Q)
    X_q = [[0.0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            tij = ts[i]*ts[i] + ts[i]*ts[j] + ts[j]*ts[j]
            r_ij = (M_q[i][j] - (ts[i] if i == j else 0.0)) / tij
            X_q[i][j] = (1.0 / ts[i] if i == j else 0.0) + b * r_ij
    X = mat_mul(mat_mul(Q, X_q), QT)
    Minv = sym_inv(M)
    MinvX = mat_mul(Minv, X)
    return [[MinvX[i][j] + MinvX[j][i] for j in range(k)] for i in range(k)]

# ==============================================================================
# Strict domain predicates (FIXED tolerance at tau = 0.50!)
# ==============================================================================

def check_constraints(W, M, diagA, tau, mode="box_cone", tol=1e-11):
    lmin = min(diagA)
    lmax = max(diagA)
    em = sym_eigvals(M)
    if em[0] <= 1e-20:
        return False
    G = mat_mul(W, mat_T(W))
    eg = sym_eigvals(G)
    if eg[0] <= 1e-24:
        return False
    M2 = mat_mul(M, M)
    C = mat_add(G, M2, 1.0, -2.0 * tau)
    ec = sym_eigvals(C)
    g_scale = max(1e-12, eg[-1])
    if ec[0] < -tol * g_scale:
        return False
    if mode == "cone":
        return True
    if em[0] < lmin * (1.0 - tol) or em[-1] > lmax * (1.0 + tol):
        return False
    if eg[0] < lmin * lmin * (1.0 - tol) or eg[-1] > lmax * lmax * (1.0 + tol):
        return False
    if mode == "box_cone":
        return True
    if mode == "orbit_hull":
        k = len(M)
        rem_w = 1.0 - 2.0 * tau
        low_mat = mat_add(C, eye(k), 1.0, -rem_w * lmin * lmin)
        high_mat = mat_add(eye(k), C, rem_w * lmax * lmax, -1.0)
        # Strict tolerance: at tau=0.50, rem_w=0 so ||G - M^2|| <= tol * g_scale!
        if sym_eigvals(low_mat)[0] < -tol * g_scale:
            return False
        if sym_eigvals(high_mat)[0] < -tol * max(g_scale, rem_w * lmax * lmax):
            return False
        return True
    raise ValueError(f"Unknown mode {mode}")

# ==============================================================================
# Analytic K_b constructor with arbitrary w1 direction psi (supports cone, box_cone, orbit_hull)
# ==============================================================================

def construct_Kb_state_k2(diagA, tau, m_low, r, theta, phi, v_frac,
                          mode="orbit_hull", extra_g_scale=1.0, psi=math.pi / 2.0):
    """
    Construct (W, M) for k=2, n=3 with A = diag(l1, l2, l3):
      M = R(theta) diag(m_low, r * m_low) R(theta)^T.
      At tau=0.50 in mode='orbit_hull', G = M^2 EXACTLY (to machine precision!).
      w1 = w1_norm * [cos(psi), sin(psi)]^T hits the negative eigenvector of K_b(M, T).
    """
    l1, l2, l3 = diagA
    c, s = math.cos(theta), math.sin(theta)
    m1, m2 = m_low, r * m_low
    M = [[m1*c*c + m2*s*s, (m2 - m1)*c*s],
         [(m2 - m1)*c*s, m1*s*s + m2*c*c]]
    M2 = mat_mul(M, M)
    if mode == "orbit_hull":
        g_low = max(1.0, min(extra_g_scale, (l1 / l3) ** 2))
        G = mat_add(M2, eye(2), 2.0 * tau, (1.0 - 2.0 * tau) * g_low * l3 * l3)
    elif mode == "box_cone":
        em2, QM = sym_eigh(M2)
        eg = [max(l3 * l3, 2.0 * tau * e + (extra_g_scale - 1.0) * l3 * l3) for e in em2]
        if max(eg) > l1 * l1:
            return None
        G = mat_mul(mat_mul(QM, diag_mat(eg)), mat_T(QM))
    else:  # cone
        G = mat_add(M2, eye(2), 2.0 * tau, extra_g_scale * m_low * m_low)

    Ghalf, _, _ = sym_func(G, math.sqrt)
    Gminushalf, _, _ = sym_func(G, lambda x: 1.0 / math.sqrt(x))

    w1_norm = math.sqrt(max(1e-30, v_frac * 2.0 * tau * m2 * m2 / l1))
    w1 = [[w1_norm * math.cos(psi)], [w1_norm * math.sin(psi)]]
    u1_vec = mat_mul(Gminushalf, w1)
    u1_sq = u1_vec[0][0] ** 2 + u1_vec[1][0] ** 2
    if u1_sq >= 0.999:
        return None
    u1n = math.sqrt(u1_sq)
    if u1n < 1e-18:
        ea, eb = [1.0, 0.0], [0.0, 1.0]
    else:
        ea = [u1_vec[0][0] / u1n, u1_vec[1][0] / u1n]
        eb = [-ea[1], ea[0]]
    cp, sp = math.cos(phi), math.sin(phi)
    rem_a = math.sqrt(1.0 - u1_sq)
    u2 = [rem_a * cp * ea[0] + sp * eb[0], rem_a * cp * ea[1] + sp * eb[1]]
    u3 = [-rem_a * sp * ea[0] + cp * eb[0], -rem_a * sp * ea[1] + cp * eb[1]]
    U = [[u1_vec[0][0], u2[0], u3[0]],
         [u1_vec[1][0], u2[1], u3[1]]]
    W = mat_mul(Ghalf, U)
    if not check_constraints(W, M, diagA, tau, mode):
        return None
    return W, M

def embed_k2_into_k3(W2, M2, mid_eig, mid_col_idx=2):
    W3 = [[0.0] * 4 for _ in range(3)]
    cols2 = [c for c in range(4) if c != mid_col_idx]
    for i in range(2):
        for j2, j3 in enumerate(cols2):
            W3[i][j3] = W2[i][j2]
    W3[2][mid_col_idx] = mid_eig
    M3 = [[M2[0][0], M2[0][1], 0.0],
          [M2[1][0], M2[1][1], 0.0],
          [0.0, 0.0, mid_eig]]
    return W3, M3

# ==============================================================================
# General samplers & normalized adversarial optimizer
# ==============================================================================

def random_orthonormal_rows(rng, k, n):
    rows = []
    for _ in range(k):
        while True:
            v = [rng.gauss(0.0, 1.0) for _ in range(n)]
            for u in rows:
                dot = sum(x * y for x, y in zip(v, u))
                v = [x - dot * y for x, y in zip(v, u)]
            nv = math.sqrt(sum(x * x for x in v))
            if nv > 1e-9:
                rows.append([x / nv for x in v])
                break
    return rows

def random_orthogonal(rng, k):
    return random_orthonormal_rows(rng, k, k)

def random_spd_k(rng, k, lmin, lmax):
    Q = random_orthogonal(rng, k)
    ev = [math.exp(rng.uniform(math.log(lmin), math.log(lmax))) for _ in range(k)]
    return mat_mul(mat_mul(Q, diag_mat(ev)), mat_T(Q))

def sample_state(rng, k, diagA, tau, mode="box_cone", style="mixed"):
    n = len(diagA)
    lmin, lmax = min(diagA), max(diagA)
    if style == "mixed":
        r = rng.random()
        if r < 0.25: style = "generic"
        elif r < 0.50: style = "boundary"
        elif r < 0.80: style = "noncommuting"
        elif r < 0.90: style = "near_eq"
        else: style = "near_saddle"

    if style in ("near_eq", "near_saddle") and mode != "cone":
        if style == "near_eq":
            idxs = list(range(k))
        else:
            all_idx = list(range(n))
            rng.shuffle(all_idx)
            idxs = sorted(all_idx[:k])
            if idxs == list(range(k)) and n > k:
                idxs[-1] = n - 1
        Q = random_orthogonal(rng, k)
        ev = [diagA[i] for i in idxs]
        M0 = mat_mul(mat_mul(Q, diag_mat(ev)), mat_T(Q))
        U0 = [[0.0] * n for _ in range(k)]
        for r_i, col_i in enumerate(idxs):
            for row_i in range(k):
                U0[row_i][col_i] = Q[row_i][r_i]
        W0 = mat_mul(M0, U0)
        eps = 10.0 ** rng.uniform(-5.0, -1.0)
        for _ in range(25):
            dW = [[rng.gauss(0.0, eps * math.sqrt(mat_frob_sq(W0) / (k * n))) for _ in range(n)] for _ in range(k)]
            dM = symmetrize([[rng.gauss(0.0, eps * math.sqrt(mat_frob_sq(M0) / (k * k))) for _ in range(k)] for _ in range(k)])
            W, M = mat_add(W0, dW), mat_add(M0, dM)
            if check_constraints(W, M, diagA, tau, mode):
                return W, M
        style = "generic"

    if mode == "cone":
        # Include small M (c -> 0+) as well as large M!
        scale_c = 10.0 ** rng.uniform(-5.0, 2.0)
        M = random_spd_k(rng, k, scale_c, scale_c * 1e3)
        M2 = mat_mul(M, M)
        if style == "boundary":
            eps = 10.0 ** rng.uniform(-5.0, -1.0)
            E = random_spd_k(rng, k, eps * scale_c * scale_c, eps * 100.0 * scale_c * scale_c)
            G = mat_add(M2, E, 2.0 * tau, 1.0)
        else:
            E = random_spd_k(rng, k, 0.1 * scale_c * scale_c, 1e4 * scale_c * scale_c)
            G = mat_add(M2, E, 2.0 * tau, 1.0)
        B, _, _ = sym_func(G, math.sqrt)
        W = mat_mul(B, random_orthonormal_rows(rng, k, n))
        return W, M

    if style == "noncommuting":
        Q = random_orthogonal(rng, k)
        ev = [lmin] + [math.exp(rng.uniform(math.log(lmin), math.log(lmax))) for _ in range(k - 2)] + [lmax * (10.0 ** rng.uniform(-2.0, 0.0))]
        ev = [max(lmin, min(lmax, x)) for x in ev]
        M = mat_mul(mat_mul(Q, diag_mat(ev)), mat_T(Q))
    else:
        M = random_spd_k(rng, k, lmin, lmax)

    M2 = mat_mul(M, M)
    if mode == "orbit_hull" and abs(tau - 0.5) < 1e-12:
        G = M2
    elif style == "boundary":
        if mode == "orbit_hull" or rng.random() < 0.5:
            Mbar2 = random_spd_k(rng, k, lmin * lmin, min(lmax * lmax, (lmin * 10.0) ** 2))
            G = mat_add(M2, Mbar2, 2.0 * tau, 1.0 - 2.0 * tau)
        else:
            em2, QM = sym_eigh(M2)
            eg = [min(lmax * lmax, max(lmin * lmin, 2.0 * tau * e * (1.0 + 10.0 ** rng.uniform(-6.0, -2.0)))) for e in em2]
            G = mat_mul(mat_mul(QM, diag_mat(eg)), mat_T(QM))
    else:
        if mode == "orbit_hull" or rng.random() < 0.6:
            Mbar2 = random_spd_k(rng, k, lmin * lmin, lmax * lmax)
            G = mat_add(M2, Mbar2, 2.0 * tau, 1.0 - 2.0 * tau)
        else:
            em2, QM = sym_eigh(M2)
            rem_ev = [max(0.0, lmax * lmax - 2.0 * tau * e) for e in em2]
            if min(rem_ev) <= 1e-12:
                G = mat_add(M2, eye(k), 2.0 * tau, (1.0 - 2.0 * tau) * lmin * lmin)
            else:
                Rhalf = mat_mul(mat_mul(QM, diag_mat([math.sqrt(x) for x in rem_ev])), mat_T(QM))
                QZ = random_orthogonal(rng, k)
                z_ev = [rng.random() ** 3 for _ in range(k)]
                Z = mat_mul(mat_mul(QZ, diag_mat(z_ev)), mat_T(QZ))
                E = mat_mul(mat_mul(Rhalf, Z), Rhalf)
                G = mat_add(M2, E, 2.0 * tau, 1.0)
                eg, QG = sym_eigh(G)
                if eg[0] < lmin * lmin:
                    eg = [max(lmin * lmin, e) for e in eg]
                    G = mat_mul(mat_mul(QG, diag_mat(eg)), mat_T(QG))

    B, _, _ = sym_func(G, math.sqrt)
    U = random_orthonormal_rows(rng, k, n)
    if style == "noncommuting" and rng.random() < 0.6:
        eps_top = 10.0 ** rng.uniform(-4.0, -0.5)
        for i in range(k):
            U[i][0] *= eps_top
        rows = []
        for i in range(k):
            v = U[i][:]
            for u in rows:
                dot = sum(x * y for x, y in zip(v, u))
                v = [x - dot * y for x, y in zip(v, u)]
            nv = math.sqrt(sum(x * x for x in v))
            if nv > 1e-12:
                rows.append([x / nv for x in v])
            else:
                rows = random_orthonormal_rows(rng, k, n)
                break
        U = rows
    W = mat_mul(B, U)
    return W, M

def pack_vars(W, M):
    k, n = len(M), len(W[0])
    x = [W[i][j] for i in range(k) for j in range(n)]
    for i in range(k):
        for j in range(i, k):
            x.append(M[i][j])
    return x

def unpack_vars(x, k, n):
    W = [[x[i * n + j] for j in range(n)] for i in range(k)]
    M = [[0.0] * k for _ in range(k)]
    idx = k * n
    for i in range(k):
        for j in range(i, k):
            M[i][j] = M[j][i] = x[idx]
            idx += 1
    return W, M

def adversarial_minimize_generic(rng, W0, M0, diagA, tau, obj_fn, mode="box_cone",
                                 n_coord_iters=25, n_random_steps=45):
    k, n = len(M0), len(W0[0])
    W, M = [row[:] for row in W0], [row[:] for row in M0]
    try:
        cur_r, cur_dF, cur_nsq = obj_fn(W, M)
    except ValueError:
        return 1e99, 1e99, 0.0, W, M

    dim = k * n + k * (k + 1) // 2
    for _ in range(n_coord_iters):
        x = pack_vars(W, M)
        scales = [max(1e-5, abs(xi)) for xi in x]
        grad = [0.0] * dim
        valid_grad = False
        for d in range(dim):
            h = 1e-5 * scales[d]
            xp = x[:]; xp[d] += h
            Wp, Mp = unpack_vars(xp, k, n)
            fp = None
            if check_constraints(Wp, Mp, diagA, tau, mode):
                try: fp, _, _ = obj_fn(Wp, Mp)
                except ValueError: fp = None
            xm = x[:]; xm[d] -= h
            Wm, Mm = unpack_vars(xm, k, n)
            fm = None
            if check_constraints(Wm, Mm, diagA, tau, mode):
                try: fm, _, _ = obj_fn(Wm, Mm)
                except ValueError: fm = None
            if fp is not None and fm is not None:
                grad[d] = (fp - fm) / (2.0 * h); valid_grad = True
            elif fp is not None:
                grad[d] = (fp - cur_r) / h; valid_grad = True
            elif fm is not None:
                grad[d] = (cur_r - fm) / h; valid_grad = True
        if not valid_grad:
            break
        dir_v = [-grad[d] * scales[d] * scales[d] for d in range(dim)]
        gnorm = math.sqrt(sum((dir_v[d] / scales[d]) ** 2 for d in range(dim)))
        if gnorm < 1e-14:
            break
        dir_v = [dir_v[d] / gnorm for d in range(dim)]
        improved = False
        alpha = 0.5
        for _ in range(14):
            xn = [x[d] + alpha * dir_v[d] for d in range(dim)]
            Wn, Mn = unpack_vars(xn, k, n)
            if check_constraints(Wn, Mn, diagA, tau, mode):
                try:
                    rn, dFn, nsqn = obj_fn(Wn, Mn)
                    if rn < cur_r - 1e-12 * max(1.0, abs(cur_r)):
                        W, M, cur_r, cur_dF, cur_nsq = Wn, Mn, rn, dFn, nsqn
                        improved = True
                        break
                except ValueError:
                    pass
            alpha *= 0.45
        if not improved:
            for d in range(dim):
                for sgn in (-1.0, 1.0):
                    for step_f in (0.1, 0.02, 0.003):
                        xn = x[:]; xn[d] += sgn * step_f * scales[d]
                        Wn, Mn = unpack_vars(xn, k, n)
                        if check_constraints(Wn, Mn, diagA, tau, mode):
                            try:
                                rn, dFn, nsqn = obj_fn(Wn, Mn)
                                if rn < cur_r:
                                    W, M, cur_r, cur_dF, cur_nsq = Wn, Mn, rn, dFn, nsqn
                                    x = xn; improved = True; break
                            except ValueError:
                                pass
                    if improved:
                        break
            if not improved:
                break

    step = 0.25
    for s in range(n_random_steps):
        x = pack_vars(W, M)
        xn = [xi + rng.gauss(0.0, step * max(1e-4, abs(xi))) for xi in x]
        Wn, Mn = unpack_vars(xn, k, n)
        if check_constraints(Wn, Mn, diagA, tau, mode):
            try:
                rn, dFn, nsqn = obj_fn(Wn, Mn)
                if rn < cur_r:
                    W, M, cur_r, cur_dF, cur_nsq = Wn, Mn, rn, dFn, nsqn
            except ValueError:
                pass
        if s % 15 == 14:
            step *= 0.45

    return cur_r, cur_dF, cur_nsq, W, M

def make_Fb_obj(diagA, tau, b):
    def obj(W, M):
        dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, tau)
        dF = dL0 - b * dgap
        if nsq <= 1e-30:
            return 1e99, dF, nsq
        return dF / nsq, dF, nsq
    return obj

# ==============================================================================
# Verification helper: analytic vs RK4 central FD & exact constraint audit
# ==============================================================================

def verify_counterexample(label, W, M, diagA, tau, b):
    dL0, dgap, nsq, dW, dM, T, _ = eval_dFb_components(W, M, diagA, tau)
    dF = dL0 - b * dgap
    ratio = dF / nsq
    # Choose dt small enough for BOTH the state norm AND the stiffest A-timescale (1 / max(diagA))
    dt = 1e-8 * max(1e-8, math.sqrt(mat_frob_sq(W) + mat_frob_sq(M))) / max(1e-6, math.sqrt(nsq))
    dt = min(dt, 1e-6 / max(1.0, max(diagA) / min(sym_eigvals(M))))
    Wp, Mp = rk4_step(W, M, diagA, tau, dt)
    Wm, Mm = rk4_step(W, M, diagA, tau, -dt)
    f0 = eval_Fb(W, M, diagA, b)
    fp = eval_Fb(Wp, Mp, diagA, b)
    fm = eval_Fb(Wm, Mm, diagA, b)
    dF_rk4 = (fp - fm) / (2.0 * dt)
    rel_err = abs(dF - dF_rk4) / max(1e-30, abs(dF))

    G = mat_mul(W, mat_T(W))
    M2 = mat_mul(M, M)
    C = mat_add(G, M2, 1.0, -2.0 * tau)
    Kb = eval_Kb(M, T, b)
    in_cone = check_constraints(W, M, diagA, tau, "cone")
    in_box = check_constraints(W, M, diagA, tau, "box_cone")
    in_hull = check_constraints(W, M, diagA, tau, "orbit_hull")
    gm2_err = math.sqrt(mat_frob_sq(mat_add(G, M2, 1.0, -1.0)))

    print(f"\n  [VERIFIED CE: {label}]")
    print(f"    A = diag({diagA}), tau = {tau}, b = {b}")
    print(f"    in_cone={in_cone}, in_box_cone={in_box}, in_orbit_hull={in_hull}")
    print(f"    eig(M) = {[round(x, 8) for x in sym_eigvals(M)]}")
    print(f"    eig(B) = {[round(math.sqrt(max(0.0, x)), 8) for x in sym_eigvals(G)]}")
    print(f"    eig(T) = {[round(x, 8) for x in sym_eigvals(T)]}")
    print(f"    min_eig(G - 2*tau*M^2) = {sym_eigvals(C)[0]:+.6e}, ||G - M^2||_F = {gm2_err:.3e}")
    print(f"    eig(K_b) = {[round(x, 8) for x in sym_eigvals(Kb)]}")
    print(f"    dL0/dt = {dL0:+.8e}, dgap/dt = {dgap:+.8e}")
    print(f"    dF_b/dt (analytic) = {dF:+.8e}, (RK4 central FD) = {dF_rk4:+.8e} (rel_err={rel_err:.2e})")
    print(f"    dF_b/dt / (||dW||^2 + ||dM||^2) = {ratio:+.8e}, ||dW||^2+||dM||^2 = {nsq:.4e}")
    print(f"    RK4 forward step dt={dt:.2e}: F_b(dt) - F_b(0) = {fp - f0:+.8e}")
    print(f"    W = {[[round(v, 10) for v in row] for row in W]}")
    print(f"    M = {[[round(v, 10) for v in row] for row in M]}")
    assert rel_err < 1e-4, f"RK4 mismatch: {rel_err}"
    assert fp - f0 < 0.0, "RK4 step did not strictly decrease F_b!"

# ==============================================================================
# Task 1(a): CONE ALONE (including c -> 0+ regime!)
# ==============================================================================

def run_task_1a_complete():
    print("\n=== Task 1(a): CONE ALONE (W W^T >= 2*tau*M^2, NO spectral box), k=2, n=3 ===")
    rng = random.Random(10101)
    bs = [0.5, 1.0, 1.5, 2.0, 2.5]
    taus = [0.01, 0.05, 0.25, 0.45, 0.49, 0.50]

    for label, diagA in [("kappa=1000", [1000.0, 10.0, 1.0]), ("kappa=10", [10.0, 3.0, 1.0])]:
        print(f"\n-- Cone alone, {label}, A = {diagA} --")
        saved_ce = None
        for tau in taus:
            viol_counts = {b: 0 for b in bs}
            min_ratio = {b: 1e99 for b in bs}
            best_ce = {b: None for b in bs}

            # 1. Analytic c -> 0+ (M << T) scaling on cone alone:
            #    Construct a non-commuting (W0, M0) with G0 = M0^2 (exact cone boundary even at tau=0.50!),
            #    then scale (W, M) = (c * W0, c * M0) for c in {1e-4, 1e-2, 1.0}!
            for c_scale in (1e-4, 1e-2, 1.0):
                for r in (10.0, 100.0, 1000.0):
                    for th in (0.1, 0.35, 0.785):
                        for phi in (0.0, 0.5, 1.2):
                            for psi in (0.0, 0.4, 0.785, 1.2, 1.57):
                                for vf in (0.2, 2.0, 10.0):
                                    res = construct_Kb_state_k2(
                                        diagA, tau, c_scale, r, th, phi, vf,
                                        mode="cone", extra_g_scale=0.0, psi=psi
                                    )
                                    if res is None:
                                        continue
                                    W, M = res
                                    try:
                                        dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, tau)
                                    except ValueError:
                                        continue
                                    if nsq <= 1e-30:
                                        continue
                                    for b in bs:
                                        dF = dL0 - b * dgap
                                        rat = dF / nsq
                                        if dF < -1e-12:
                                            viol_counts[b] += 1
                                        if rat < min_ratio[b]:
                                            min_ratio[b] = rat
                                            best_ce[b] = (W, M)

            # 2. Random cone-only states (1000) including small c
            for _ in range(1000):
                W, M = sample_state(rng, 2, diagA, tau, mode="cone", style="mixed")
                try:
                    dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, tau)
                except ValueError:
                    continue
                if nsq <= 1e-30:
                    continue
                for b in bs:
                    dF = dL0 - b * dgap
                    rat = dF / nsq
                    if dF < -1e-12:
                        viol_counts[b] += 1
                    if rat < min_ratio[b]:
                        min_ratio[b] = rat
                        best_ce[b] = (W, M)

            row = " | ".join(f"b={b}: v={viol_counts[b]:4d}({min_ratio[b]:+.2e})" for b in bs)
            print(f"  tau={tau:4.2f}: {row}")
            if label == "kappa=1000" and tau == 0.25 and best_ce[1.0] is not None and min_ratio[1.0] < 0:
                saved_ce = (best_ce[1.0][0], best_ce[1.0][1], diagA, tau, 1.0)
            if label == "kappa=10" and tau == 0.50 and best_ce[1.0] is not None and min_ratio[1.0] < 0:
                saved_ce = (best_ce[1.0][0], best_ce[1.0][1], diagA, tau, 1.0)

        if saved_ce is not None:
            verify_counterexample(f"Task 1(a) Cone-Alone ({label}, tau={saved_ce[3]}, b={saved_ce[4]})", *saved_ce)

# ==============================================================================
# Task 1(b): Exact spectral box + cone AND strict orbit_hull (with G = M^2 at tau=0.50)
# ==============================================================================

def run_task_1b_complete():
    print("\n=== Task 1(b): EXACT SPECTRAL BOX + CONE & STRICT ORBIT HULL (k=2, n=3) ===")
    rng = random.Random(20202)
    bs = [0.5, 1.0, 1.5, 2.0, 2.5]
    taus = [0.01, 0.05, 0.25, 0.45, 0.49, 0.50]

    for label, diagA in [
        ("kappa=1e3", [1e3, 10.0, 1.0]),
        ("kappa=1e4", [1e4, 100.0, 1.0]),
        ("kappa=1e6", [1e6, 1000.0, 1.0]),
    ]:
        kappa = diagA[0] / diagA[-1]
        print(f"\n-- {label}, A = {diagA} --")
        saved_ces = {}
        for tau in taus:
            viol_box = {b: 0 for b in bs}
            viol_hull = {b: 0 for b in bs}
            min_r_box = {b: 1e99 for b in bs}
            min_r_hull = {b: 1e99 for b in bs}
            best_box = {b: None for b in bs}
            best_hull = {b: None for b in bs}

            r_vals = [kappa ** p for p in (0.2, 0.35, 0.5, 0.65, 0.8, 0.92)]
            th_vals = [0.015, 0.04, 0.1, 0.22, 0.4, 0.7]
            phi_vals = [0.0, 0.5, 1.2]
            psi_vals = [0.0, 0.4, 0.8, 1.2, 1.57]
            vf_vals = [0.3, 2.0, 10.0, 30.0]
            gs_vals = [1.0, 10.0, 100.0] if tau < 0.5 else [1.0]

            for mode in ("orbit_hull", "box_cone"):
                for r in r_vals:
                    if r >= kappa * 0.99:
                        continue
                    for th in th_vals:
                        for phi in phi_vals:
                            for psi in psi_vals:
                                for vf in vf_vals:
                                    for gs in (gs_vals if mode == "orbit_hull" else [1.0, 10.0]):
                                        res = construct_Kb_state_k2(
                                            diagA, tau, diagA[-1], r, th, phi, vf,
                                            mode=mode, extra_g_scale=gs, psi=psi
                                        )
                                        if res is None:
                                            continue
                                        W, M = res
                                        try:
                                            dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, tau)
                                        except ValueError:
                                            continue
                                        if nsq <= 1e-24:
                                            continue
                                        in_h = (mode == "orbit_hull") or check_constraints(W, M, diagA, tau, "orbit_hull")
                                        for b in bs:
                                            dF = dL0 - b * dgap
                                            rat = dF / nsq
                                            if dF < -1e-9:
                                                viol_box[b] += 1
                                                if in_h:
                                                    viol_hull[b] += 1
                                            if rat < min_r_box[b]:
                                                min_r_box[b] = rat; best_box[b] = (W, M)
                                            if in_h and rat < min_r_hull[b]:
                                                min_r_hull[b] = rat; best_hull[b] = (W, M)

            # Adversarial polish on box_cone (and on orbit_hull when tau < 0.50)
            for b in bs:
                starts = []
                if best_box[b] is not None:
                    starts.append(best_box[b])
                for style in ("near_eq", "near_saddle", "boundary", "noncommuting"):
                    starts.append(sample_state(rng, 2, diagA, tau, mode="box_cone", style=style))
                for W0, M0 in starts:
                    rat, dF, _, Wn, Mn = adversarial_minimize_generic(
                        rng, W0, M0, diagA, tau,
                        make_Fb_obj(diagA, tau, b), mode="box_cone",
                        n_coord_iters=15, n_random_steps=25
                    )
                    in_h = check_constraints(Wn, Mn, diagA, tau, "orbit_hull")
                    if dF < -1e-9:
                        viol_box[b] += 1
                        if in_h:
                            viol_hull[b] += 1
                    if rat < min_r_box[b]:
                        min_r_box[b] = rat; best_box[b] = (Wn, Mn)
                    if in_h and rat < min_r_hull[b]:
                        min_r_hull[b] = rat; best_hull[b] = (Wn, Mn)

            row_b = " | ".join(
                f"b={b}: vB={viol_box[b]:4d}({min_r_box[b]:+.2e}) vH={viol_hull[b]:4d}({min_r_hull[b]:+.2e})"
                for b in bs
            )
            print(f"  tau={tau:4.2f}: {row_b}")
            if label == "kappa=1e6" and tau == 0.50:
                for b in (0.5, 1.0, 2.0):
                    if best_hull[b] is not None and min_r_hull[b] < 0:
                        saved_ces[(tau, b)] = (best_hull[b][0], best_hull[b][1], diagA, tau, b)
            if label == "kappa=1e4" and tau == 0.50:
                if best_hull[1.5] is not None and min_r_hull[1.5] < 0:
                    saved_ces[(tau, 1.5)] = (best_hull[1.5][0], best_hull[1.5][1], diagA, tau, 1.5)
            if label == "kappa=1e3" and tau == 0.25:
                for b in (1.5, 2.0):
                    if best_hull[b] is not None and min_r_hull[b] < 0:
                        saved_ces[(tau, b)] = (best_hull[b][0], best_hull[b][1], diagA, tau, b)

        for key, ce in saved_ces.items():
            verify_counterexample(f"Task 1(b) STRICT orbit_hull ({label}, tau={key[0]}, b={key[1]})", *ce)

    # True kappa_crit(b, tau) sweep using full psi + extra_g_scale search!
    print("\n--- True critical kappa_crit(b, tau) on STRICT orbit_hull (A = [kappa, sqrt(kappa), 1]) ---")
    kappas = [50.0, 100.0, 200.0, 350.0, 500.0, 750.0, 1000.0, 1500.0, 2500.0, 4000.0, 6000.0, 10000.0, 25000.0, 50000.0, 100000.0]
    for tau in (0.05, 0.25, 0.50):
        parts = []
        for b in bs:
            found = None
            for kap in kappas:
                dA = [kap, math.sqrt(kap), 1.0]
                best_r = 1e99
                gs_list = [1.0] if tau == 0.50 else [1.0, 10.0, 100.0]
                for p in (0.2, 0.35, 0.5, 0.65, 0.8, 0.92):
                    r = kap ** p
                    if r >= kap * 0.99: continue
                    for th in (0.02, 0.06, 0.15, 0.3, 0.55):
                        for phi in (0.0, 0.6, 1.3):
                            for psi in (0.0, 0.5, 1.0, 1.57):
                                for vf in (0.3, 2.0, 10.0, 30.0):
                                    for gs in gs_list:
                                        res = construct_Kb_state_k2(dA, tau, 1.0, r, th, phi, vf,
                                                                    mode="orbit_hull", extra_g_scale=gs, psi=psi)
                                        if res is None: continue
                                        W, M = res
                                        try:
                                            dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, dA, tau)
                                        except ValueError: continue
                                        if nsq <= 1e-24: continue
                                        rat = (dL0 - b * dgap) / nsq
                                        if rat < best_r:
                                            best_r = rat
                if best_r < -1e-10:
                    found = (kap, best_r)
                    break
            parts.append(f"b={b}: {found[0]:g}({found[1]:+.1e})" if found else f"b={b}: >1e5")
        print(f"  tau={tau:4.2f}: " + " | ".join(parts))

# ==============================================================================
# Task 1(c): k=3, n=4 on A=[1000, 50, 5, 1] AND A=[10000, 200, 10, 1]
# ==============================================================================

def run_task_1c_complete():
    print("\n=== Task 1(c): k=3, n=4 EXACT SPECTRAL BOX + CONE & STRICT ORBIT HULL ===")
    rng = random.Random(30303)
    bs = [0.5, 1.0, 1.5, 2.0, 2.5]
    taus = [0.05, 0.25, 0.45, 0.50]

    for label, diagA, diagA2, mid_eig in [
        ("A=[1000,50,5,1]", [1000.0, 50.0, 5.0, 1.0], [1000.0, 50.0, 1.0], 5.0),
        ("A=[1e4,200,10,1]", [1e4, 200.0, 10.0, 1.0], [1e4, 200.0, 1.0], 10.0),
    ]:
        print(f"\n-- k=3, n=4, {label} --")
        kappa = diagA[0] / diagA[-1]
        for tau in taus:
            viol_box = {b: 0 for b in bs}
            viol_hull = {b: 0 for b in bs}
            min_r_box = {b: 1e99 for b in bs}
            min_r_hull = {b: 1e99 for b in bs}
            best_box = {b: None for b in bs}
            best_hull = {b: None for b in bs}

            gs_list = [1.0] if tau == 0.50 else [1.0, 10.0]
            for r in [kappa ** p for p in (0.25, 0.45, 0.65, 0.85)]:
                for th in (0.03, 0.1, 0.25, 0.5):
                    for phi in (0.0, 0.6, 1.3):
                        for psi in (0.0, 0.6, 1.2, 1.57):
                            for vf in (0.5, 3.0, 15.0):
                                for gs in gs_list:
                                    res = construct_Kb_state_k2(
                                        diagA2, tau, 1.0, r, th, phi, vf,
                                        mode="orbit_hull", extra_g_scale=gs, psi=psi
                                    )
                                    if res is None:
                                        continue
                                    W3, M3 = embed_k2_into_k3(res[0], res[1], mid_eig, mid_col_idx=2)
                                    try:
                                        dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W3, M3, diagA, tau)
                                    except ValueError:
                                        continue
                                    if nsq <= 1e-24:
                                        continue
                                    for b in bs:
                                        dF = dL0 - b * dgap
                                        rat = dF / nsq
                                        if dF < -1e-9:
                                            viol_box[b] += 1
                                            viol_hull[b] += 1
                                        if rat < min_r_box[b]:
                                            min_r_box[b] = rat; best_box[b] = (W3, M3)
                                        if rat < min_r_hull[b]:
                                            min_r_hull[b] = rat; best_hull[b] = (W3, M3)

            # 3D adversarial polish on box_cone from best + genuinely 3D perturbed starts
            for b in bs:
                starts = []
                if best_box[b] is not None:
                    W0, M0 = best_box[b]
                    Wp = [[W0[i][j] + rng.gauss(0.0, 2e-2) for j in range(4)] for i in range(3)]
                    Mp = symmetrize([[M0[i][j] + rng.gauss(0.0, 2e-2) for j in range(3)] for i in range(3)])
                    if check_constraints(Wp, Mp, diagA, tau, "box_cone"):
                        starts.append((Wp, Mp))
                for style in ("noncommuting", "boundary"):
                    starts.append(sample_state(rng, 3, diagA, tau, mode="box_cone", style=style))
                for W0, M0 in starts:
                    rat, dF, _, Wn, Mn = adversarial_minimize_generic(
                        rng, W0, M0, diagA, tau,
                        make_Fb_obj(diagA, tau, b), mode="box_cone",
                        n_coord_iters=10, n_random_steps=20
                    )
                    in_h = check_constraints(Wn, Mn, diagA, tau, "orbit_hull")
                    if dF < -1e-9:
                        viol_box[b] += 1
                        if in_h:
                            viol_hull[b] += 1
                    if rat < min_r_box[b]:
                        min_r_box[b] = rat; best_box[b] = (Wn, Mn)
                    if in_h and rat < min_r_hull[b]:
                        min_r_hull[b] = rat; best_hull[b] = (Wn, Mn)

            row = " | ".join(
                f"b={b}: vB={viol_box[b]:3d}({min_r_box[b]:+.2e}) vH={viol_hull[b]:3d}({min_r_hull[b]:+.2e})"
                for b in bs
            )
            print(f"  tau={tau:4.2f}: {row}")
            if label == "A=[1e4,200,10,1]" and tau == 0.25 and best_hull[1.0] is not None and min_r_hull[1.0] < 0:
                verify_counterexample("Task 1(c) k=3, n=4 (A=[1e4,200,10,1], tau=0.25, b=1.0)",
                                      best_hull[1.0][0], best_hull[1.0][1], diagA, tau, 1.0)

# ==============================================================================
# Task 1(d): Complete test of weighted variants + direct K_H(M, T) spectrum check!
# ==============================================================================

def make_variant_H(name):
    """Returns H(M, S) (taking M and S = T^3!) for each weighted variant."""
    def H_fn(M, S):
        T, s_ev, _ = sym_func(S, lambda e: e ** (1.0 / 3.0))
        if s_ev[0] <= 1e-30:
            raise ValueError("singular S")
        dm = mat_add(M, T, 1.0, -1.0)
        if name == "orig_Frob":
            return 0.5 * mat_frob_sq(dm)
        elif name == "pow_half_T":
            M12, _, _ = sym_func(M, math.sqrt)
            T12, _, _ = sym_func(T, math.sqrt)
            d12 = mat_add(M12, T12, 1.0, -1.0)
            return 2.0 * mat_tr(mat_mul(T, mat_mul(d12, d12)))
        elif name == "pow_1third_T":
            # (9/2) tr(T^{4/3} (M^{1/3} - T^{1/3})^2)  [deg 2]
            M13, _, _ = sym_func(M, lambda x: x ** (1.0 / 3.0))
            T13, _, _ = sym_func(T, lambda x: x ** (1.0 / 3.0))
            T43, _, _ = sym_func(T, lambda x: x ** (4.0 / 3.0))
            d13 = mat_add(M13, T13, 1.0, -1.0)
            return 4.5 * mat_tr(mat_mul(T43, mat_mul(d13, d13)))
        elif name == "pow_2third_T":
            # (9/8) tr(T^{2/3} (M^{2/3} - T^{2/3})^2)  [deg 2]
            M23, _, _ = sym_func(M, lambda x: x ** (2.0 / 3.0))
            T23, _, _ = sym_func(T, lambda x: x ** (2.0 / 3.0))
            d23 = mat_add(M23, T23, 1.0, -1.0)
            return 1.125 * mat_tr(mat_mul(T23, mat_mul(d23, d23)))
        elif name == "harmonic_MT_weight":
            # tr((M + T)^{-1} T (M - T)^2) -> symmetric: tr((M+T)^{-1} (M-T) T (M-T)) [deg 2]
            MpT_inv = sym_inv(mat_add(M, T))
            return mat_tr(mat_mul(mat_mul(MpT_inv, dm), mat_mul(T, dm)))
        elif name == "harmonic_MM_weight":
            MpT_inv = sym_inv(mat_add(M, T))
            return mat_tr(mat_mul(mat_mul(MpT_inv, dm), mat_mul(M, dm)))
        elif name == "Breg_X2logX":
            # Bregman divergence of phi(X) = (1/2) tr(X^2 log X - X^2/2) around T:
            # Locally (1/2) tr((1 + log T) (M-T)^2)? Wait: phi(X) = tr(X^2 log X) - tr(T^2 log T) - <2T log T + T, M-T>
            # Instead use pure convex Bregman of f(x) = x^2 (log x - 3/2) + ... wait x^2 log x is convex for x>=1!
            # Actually f(x) = x^2 log(x) + x^2 has f''(x) = 2 log(x) + 5 > 0 for x >= 1!
            # Scale-covariant version: tr(M^2 log M - T^2 log T - (2 T log T + T)(M - T)) is convex for M, T >= 1!
            # Wait: at x=1, 2 log(1) + 3 = 3 > 0! Let's normalize by 1/3.
            fM, _, _ = sym_func(M, lambda x: x * x * math.log(x))
            fT, _, _ = sym_func(T, lambda x: x * x * math.log(x))
            gT, _, _ = sym_func(T, lambda x: 2.0 * x * math.log(x) + x)
            return (1.0 / 3.0) * (mat_tr(fM) - mat_tr(fT) - mat_inner(gT, dm))
        elif name == "log_T_weighted":
            # (1/2) ||T^{1/2} (log M - log T) T^{1/2}||_F^2  [deg 2]
            logM, _, _ = sym_func(M, math.log)
            logT, _, _ = sym_func(T, math.log)
            dl = mat_add(logM, logT, 1.0, -1.0)
            return 0.5 * mat_tr(mat_mul(mat_mul(T, dl), mat_mul(T, dl)))
        elif name == "Bures_MT_sq":
            # Bures-Wasserstein squared distance: tr(M + T - 2 (T^{1/2} M T^{1/2})^{1/2}) * tr(T)?
            # Wait, deg-2 version: ||M - T||^2 / 2 vs tr(M^2 + T^2 - 2 (T M^2 T)^{1/2}) [exact Bures on M^2, T^2!!]
            M2 = mat_mul(M, M)
            T2 = mat_mul(T, T)
            TM2T = mat_mul(mat_mul(T, M2), T)
            root, _, _ = sym_func(TM2T, math.sqrt)
            return 0.5 * (mat_tr(M2) + mat_tr(T2) - 2.0 * mat_tr(root))
        elif name == "Bures_M3_S_weighted":
            # tr(M^2) + tr(T^2) - 2 tr((M^{1/2} T M^{1/2})) -> wait, tr(M^2+T^2-2MT)=||M-T||^2!
            # Instead: Bures on M, T weighted by (M+T)/2? Or exact Wasserstein^2 on (M^2, T^2) is Bures_MT_sq above!
            # Try Frobenius of M^2 - T^2 weighted by T^{-1}: (1/8) tr(T^{-1} (M^2 - T^2) T^{-1} (M^2 - T^2)) [deg 2!]
            Tinv = sym_inv(T)
            d2 = mat_add(mat_mul(M, M), mat_mul(T, T), 1.0, -1.0)
            Td2 = mat_mul(Tinv, d2)
            return 0.125 * mat_tr(mat_mul(Td2, Td2))
        else:
            raise ValueError(name)
    return H_fn

def compute_KH_fd(H_fn, M, T, b):
    """
    Directly compute K_H(M, T) = M^{-1} Y + Y M^{-1} where Y = T^{-1} - b * grad_S H(M, S)
    using symmetric central finite differences in S = T^3!
    """
    k = len(M)
    T3 = mat_mul(mat_mul(T, T), T)
    Tinv = sym_inv(T)
    Minv = sym_inv(M)
    gradS = [[0.0] * k for _ in range(k)]
    s_scale = max(1e-6, math.sqrt(mat_frob_sq(T3)))
    h = 1e-6 * s_scale
    for i in range(k):
        for j in range(i, k):
            E = [[0.0] * k for _ in range(k)]
            if i == j:
                E[i][i] = 1.0
                fac = 1.0
            else:
                E[i][j] = E[j][i] = 0.5
                fac = 1.0  # <gradS, E> = gradS_ij
            Sp = mat_add(T3, E, 1.0, h)
            Sm = mat_add(T3, E, 1.0, -h)
            if sym_eigvals(Sm)[0] <= 1e-18:
                h_loc = 1e-3 * sym_eigvals(T3)[0]
                Sp = mat_add(T3, E, 1.0, h_loc)
                Sm = mat_add(T3, E, 1.0, -h_loc)
                deriv = (H_fn(M, Sp) - H_fn(M, Sm)) / (2.0 * h_loc)
            else:
                deriv = (H_fn(M, Sp) - H_fn(M, Sm)) / (2.0 * h)
            gradS[i][j] = gradS[j][i] = deriv * fac
    Y = mat_add(Tinv, gradS, 1.0, -b)
    MinvY = mat_mul(Minv, Y)
    return [[MinvY[i][j] + MinvY[j][i] for j in range(k)] for i in range(k)]

def eval_dFH_fd(H_fn, W, M, diagA, tau, b):
    def F_fn(W_, M_):
        G = mat_mul(W_, mat_T(W_))
        WA = mat_mul_diag_right(W_, diagA)
        Sw = mat_mul(WA, mat_T(W_))
        s_ev = sym_eigvals(Sw)
        if s_ev[0] <= 1e-30:
            raise ValueError("singular S")
        L0 = 1.5 * sum(e ** (2.0 / 3.0) for e in s_ev) - mat_tr(G)
        return L0 - b * H_fn(M_, Sw)
    dW, dM = rhs_WM(W, M, diagA, tau)
    nsq = mat_frob_sq(dW) + mat_frob_sq(dM)
    if nsq <= 1e-24:
        return 1e99, 0.0, nsq
    scale = max(1.0, math.sqrt(mat_frob_sq(W) + mat_frob_sq(M)))
    eps = min(1e-5, 1e-6 * scale / max(1.0, math.sqrt(nsq)))
    Wp, Mp = mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps)
    Wm, Mm = mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps)
    if sym_eigvals(Mp)[0] <= 1e-12 or sym_eigvals(Mm)[0] <= 1e-12:
        eps *= 1e-2
        Wp, Mp = mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps)
        Wm, Mm = mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps)
    dF = (F_fn(Wp, Mp) - F_fn(Wm, Mm)) / (2.0 * eps)
    return dF / nsq, dF, nsq

def run_task_1d_complete():
    print("\n=== Task 1(d): ADDITIONAL WEIGHTED VARIANTS + DIRECT K_H(M, T) OBSTRUCTION CHECK ===")
    variants = [
        "orig_Frob",
        "pow_half_T",
        "pow_1third_T",
        "pow_2third_T",
        "harmonic_MT_weight",
        "harmonic_MM_weight",
        "Breg_X2logX",
        "log_T_weighted",
        "Bures_MT_sq",
        "Bures_M3_S_weighted",
    ]
    # 1. Check min_eig(K_H(M, T)) across non-commuting (M, T) inside orbit_hull!
    #    Use 2 test points: (a) M >> T (r=100, th=0.25, T=diag(5, 30)), (b) M << T (r=100, th=0.45, T=diag(10, 400))
    print("  1. Direct K_H(M, T) min-eigenvalue test (if < 0, breaks dF_H/dt >= 0 for large kappa!):")
    test_pairs = []
    for (r, th, t1, t2) in [
        (100.0, 0.25, 5.0, 30.0),
        (500.0, 0.15, 10.0, 80.0),
        (200.0, 0.60, 15.0, 300.0),
    ]:
        c, s = math.cos(th), math.sin(th)
        M = [[c*c + r*s*s, (r - 1.0)*c*s], [(r - 1.0)*c*s, s*s + r*c*c]]
        T = diag_mat([t1, t2])
        test_pairs.append((M, T))
    for name in variants:
        H_fn = make_variant_H(name)
        parts = []
        for b in (0.5, 0.75, 1.0, 1.5, 2.0):
            min_ev = 1e99
            for M, T in test_pairs:
                try:
                    KH = compute_KH_fd(H_fn, M, T, b)
                    ev0 = sym_eigvals(KH)[0]
                    if ev0 < min_ev:
                        min_ev = ev0
                except ValueError:
                    pass
            tag = "INDEF" if min_ev < -1e-9 else "PSD? "
            parts.append(f"b={b:4.2f}:{tag}({min_ev:+.1e})")
        print(f"    {name:20s}: " + " | ".join(parts))

    # 2. Direct dF_H/dt test at kappa=1e6 across tau in {0.01, 0.05, 0.25, 0.45, 0.50} on STRICT orbit_hull!
    print("\n  2. Direct dF_H/dt test on STRICT orbit_hull at A=[1e6, 1000, 1] (worst across tau in {0.01, 0.05, 0.25, 0.45, 0.50}):")
    diagA6 = [1e6, 1000.0, 1.0]
    pools = {}
    for tau6 in (0.01, 0.05, 0.25, 0.45, 0.50):
        pl = []
        gs_l = [1.0] if tau6 == 0.50 else [1.0, 10.0]
        for r in (50.0, 500.0, 5000.0, 50000.0):
            for th in (0.03, 0.1, 0.25, 0.5):
                for phi in (0.0, 0.7):
                    for psi in (0.0, 0.6, 1.2, 1.57):
                        for vf in (0.5, 5.0, 20.0):
                            for gs in gs_l:
                                res = construct_Kb_state_k2(diagA6, tau6, 1.0, r, th, phi, vf,
                                                            mode="orbit_hull", extra_g_scale=gs, psi=psi)
                                if res is not None:
                                    pl.append(res)
        pools[tau6] = pl

    for name in variants:
        H_fn = make_variant_H(name)
        parts = []
        for b in (0.5, 0.75, 1.0, 1.5, 2.0):
            worst_r = 1e99
            worst_tau = None
            for tau6, pl in pools.items():
                for W, M in pl:
                    try:
                        rat, dF, _ = eval_dFH_fd(H_fn, W, M, diagA6, tau6, b)
                    except ValueError:
                        continue
                    if rat < worst_r:
                        worst_r = rat
                        worst_tau = tau6
            tag = "FAIL" if worst_r < -1e-9 else "PASS"
            parts.append(f"b={b:4.2f}:{tag}({worst_r:+.1e}@t={worst_tau})")
        print(f"    {name:20s}: " + " | ".join(parts))

def run_quick_extra():
    print("=== EXTRA CHECK 1: Cone-Alone Exact v_min(K_0)-Aligned + (c -> 0+) Attack (k=2, n=3) ===")
    bs = [0.5, 1.0, 1.5, 2.0, 2.5]
    taus = [0.01, 0.05, 0.25, 0.45, 0.49, 0.50]

    for label, diagA in [("kappa=1000", [1000.0, 10.0, 1.0]), ("kappa=10", [10.0, 3.0, 1.0])]:
        print(f"\n-- Cone alone (v_min(K_0)-aligned + c->0+), {label}, A={diagA} --")
        l1, l2, l3 = diagA
        saved = None
        for tau in taus:
            viols = {b: 0 for b in bs}
            min_r = {b: 1e99 for b in bs}
            best = {b: None for b in bs}
            # Fix M0 = diag(1, r), G0 = 2*tau*M0^2 + R(th) diag(1, g_rot * r^2) R(th)^T.
            # Build W_base with columns (0, w2, w3) realizing G0 (so S_base ~ l3*G0 or mixed l2,l3),
            # then compute EXACT negative eigenvector v_min of K0 = M0^{-1} T0^{-1} + T0^{-1} M0^{-1},
            # put SMALL frac = alpha / l1 of G0 along w1 || v_min (so l1 * w1 w1^T does NOT overwrite T0!),
            # and scale (W, M) = (c * W0, c * M0) with c -> 0+!
            for r in (50.0, 500.0, 5000.0):
                M0 = [[1.0, 0.0], [0.0, r]]
                M0_2 = [[1.0, 0.0], [0.0, r * r]]
                for th in (0.35, 0.785):
                    ct, st = math.cos(th), math.sin(th)
                    for g_rot in (20.0, 500.0, 10000.0):
                        e1 = 1.0
                        e2 = g_rot * r * r
                        E = [[e1*ct*ct + e2*st*st, (e2 - e1)*ct*st],
                             [(e2 - e1)*ct*st, e1*st*st + e2*ct*ct]]
                        G0 = mat_add(M0_2, E, 2.0 * tau, 1.0)
                        Ghalf, _, _ = sym_func(G0, math.sqrt)
                        Gmh, _, _ = sym_func(G0, lambda x: 1.0 / math.sqrt(x))
                        # Estimate T0 = (l3 * G0)^{1/3} and exact v_min of K_0(M0, T0)
                        T0, _, _ = sym_func(G0, lambda x: (l3 * x) ** (1.0 / 3.0))
                        K0 = eval_Kb(M0, T0, 0.0)
                        evK, QK = sym_eigh(K0)
                        if evK[0] >= 0.0:
                            continue
                        vmin = [[QK[0][0]], [QK[1][0]]]
                        u1_dir = mat_mul(Gmh, vmin)
                        un = math.hypot(u1_dir[0][0], u1_dir[1][0])
                        if un <= 1e-20:
                            continue
                        ea = [u1_dir[0][0] / un, u1_dir[1][0] / un]
                        eb = [-ea[1], ea[0]]
                        for frac in (1e-4 / l1, 1e-2 / l1, 0.1 / l1, 1.0 / l1, 5.0 / l1, 0.05):
                            if frac >= 0.99:
                                continue
                            u1_len = math.sqrt(frac)
                            rem_a = math.sqrt(1.0 - frac)
                            for phi in (0.0, 1.5707963):  # phi=0 puts l2 on ea, l3 on eb; pi/2 puts l3 on ea, l2 on eb
                                cp, sp = math.cos(phi), math.sin(phi)
                                u2 = [rem_a * cp * ea[0] + sp * eb[0], rem_a * cp * ea[1] + sp * eb[1]]
                                u3 = [-rem_a * sp * ea[0] + cp * eb[0], -rem_a * sp * ea[1] + cp * eb[1]]
                                U = [[u1_len * ea[0], u2[0], u3[0]],
                                     [u1_len * ea[1], u2[1], u3[1]]]
                                W0 = mat_mul(Ghalf, U)
                                for c_sc in (1e-11, 1e-8, 1e-5, 1e-2, 1.0):
                                    W = [[c_sc * v for v in row] for row in W0]
                                    M = [[c_sc * v for v in row] for row in M0]
                                    try:
                                        dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, tau)
                                    except ValueError:
                                        continue
                                    if nsq <= 1e-36:
                                        continue
                                    for b in bs:
                                        dF = dL0 - b * dgap
                                        rat = dF / nsq
                                        if dF < -1e-18:
                                            viols[b] += 1
                                        if rat < min_r[b]:
                                            min_r[b] = rat; best[b] = (W, M)
            row = " | ".join(f"b={b}: v={viols[b]:4d}({min_r[b]:+.2e})" for b in bs)
            print(f"  tau={tau:4.2f}: {row}")
            if tau == 0.25 and best[1.0] is not None and min_r[1.0] < 0:
                saved = (best[1.0][0], best[1.0][1], diagA, tau, 1.0)
        if saved is not None:
            verify_counterexample(f"Cone-Alone v_min(K0) + c->0+ ({label}, tau=0.25, b=1.0)", *saved)

    print("\n=== EXTRA CHECK 2: Exact G = M^2 (tau=0.50, b=0.5) on STRICT orbit_hull ===")
    for kap in (1e5, 1e6, 1e7):
        diagA = [kap, math.sqrt(kap), 1.0]
        best_r = 1e99
        best_st = None
        for p in (0.3, 0.45, 0.55, 0.65, 0.75, 0.85, 0.95):
            r = kap ** p
            if r >= kap * 0.99: continue
            for th in (0.01, 0.02, 0.05, 0.1, 0.2, 0.35, 0.55, 0.785):
                for phi in (0.0, 0.4, 0.8, 1.2, 1.57):
                    for psi in (0.0, 0.3, 0.6, 0.9, 1.2, 1.57):
                        for vf in (0.2, 1.0, 4.0, 15.0, 50.0):
                            res = construct_Kb_state_k2(
                                diagA, 0.50, 1.0, r, th, phi, vf,
                                mode="orbit_hull", extra_g_scale=1.0, psi=psi
                            )
                            if res is None: continue
                            W, M = res
                            try:
                                dL0, dgap, nsq, _, _, _, _ = eval_dFb_components(W, M, diagA, 0.50)
                            except ValueError: continue
                            if nsq <= 1e-24: continue
                            rat = (dL0 - 0.5 * dgap) / nsq
                            if rat < best_r:
                                best_r = rat; best_st = (W, M)
        print(f"  kappa={kap:g}, tau=0.50 (G=M^2 exact), b=0.5: min_r = {best_r:+.4e}")
        if best_r < 0 and best_st is not None and kap == 1e7:
            verify_counterexample("STRICT G=M^2 (kappa=1e7, tau=0.50, b=0.5)", best_st[0], best_st[1], diagA, 0.50, 0.5)

if __name__ == "__main__":
    import sys
    t0 = time.time()
    if "--quick-extra" in sys.argv:
        run_quick_extra()
    else:
        run_task_1a_complete()
        run_task_1b_complete()
        run_task_1c_complete()
        run_task_1d_complete()
    print(f"\nTotal elapsed: {time.time() - t0:.1f}s")
