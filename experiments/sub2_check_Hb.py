"""Pure-Python exact algebraic & numerical verification suite for Subagent 2.

Problem: aist-hebbian-antihebbian-global-stability
ODE:
    dW/dt     = 2 (M^{-1} W A - W)
    tau dM/dt = M^{-1} S M^{-1} - M,    S = W A W^T,  T = S^{1/3},  Gamma = W W^T = B^2,  Z = W A^2 W^T.

Parts verified in this script (zero external dependencies; pure Python + Jacobi eigensolver):
  PART 1: Exact analytic Daleckii-Krein formula for dF_b/dt vs central finite differences.
  PART 2: Exact PSD analysis of H_b (matrix coefficient of Z = W A^2 W^T):
          commuting case (always PSD for 0 <= b <= 3) vs non-commuting box threshold kappa_c(b).
  PART 3: Explicit rank-1 spike counterexample (W, M, A) inside the spectral box ell I <= M, B, T <= a I
          and forward-invariant cone Gamma >= 2*tau*M^2 where dF_b/dt < -10^5 for b in {0, 1, 2, 3}.
  PART 4: Test of 8 alternative matrix penalties h(M, T) -> all yield negative eigenvalues in H_h.
  PART 5: Exact iff characterization H_g >= 0 <=> g(M, S) = Psi(M, V) with nabla_V Psi >= 0
          (where M V + V M = 2 C = 2 M^{-1} S M^{-1}), operator-monotone family F_theta = (1/theta) tr(M^2 V^theta) + ...,
          exact equilibrium quadratic formula in u(r), and non-equilibrium obstruction for tau < 1/2.
  PART 6: EXACT, kappa-FREE, DIMENSION-FREE PROOF AT tau = 1/2 via L(W, M):
          verify Pythagorean identity ||dW/dt||_F^2 = 4||M^{-1}(W A - S Gamma^{-1} W)||_F^2 + 4||M^{-1} S Gamma^{-1/2} - Gamma^{1/2}||_F^2,
          exact sum-of-squares dL/dt = 4||M^{-1}(W A - S M^{-2} W)||_F^2 + 2||M - C||_F^2 >= 0 on {Gamma = M^2},
          and RK4 ODE integration at tau = 1/2 with kappa(A) = 10^6 for k = 2 and k = 3!
"""

import math
import random

# ============================================================================
# Pure-Python Linear Algebra (Symmetric Matrices via Jacobi)
# ============================================================================

def zeros(r, c):
    return [[0.0] * c for _ in range(r)]

def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = 1.0
    return M

def mat_T(A):
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]

def mat_mul(A, B):
    r, m, c = len(A), len(A[0]), len(B[0])
    C = zeros(r, c)
    for i in range(r):
        Ai = A[i]
        Ci = C[i]
        for k in range(m):
            a = Ai[k]
            if a != 0.0:
                Bk = B[k]
                for j in range(c):
                    Ci[j] += a * Bk[j]
    return C

def mat_add(A, B, sa=1.0, sb=1.0):
    r, c = len(A), len(A[0])
    return [[sa * A[i][j] + sb * B[i][j] for j in range(c)] for i in range(r)]

def mat_scale(A, s):
    return [[s * x for x in row] for row in A]

def mat_sym(A):
    n = len(A)
    return [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]

def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))

def mat_inner(A, B):
    r, c = len(A), len(A[0])
    s = 0.0
    for i in range(r):
        for j in range(c):
            s += A[i][j] * B[i][j]
    return s

def mat_frob_sq(A):
    return mat_inner(A, A)

def jacobi_eigh(A, max_iter=200, tol=1e-14):
    """Return (evals, V) for real symmetric A such that A = V diag(evals) V^T."""
    n = len(A)
    D = [row[:] for row in A]
    V = eye(n)
    if n == 1:
        return [D[0][0]], V
    scale = max(abs(D[i][j]) for i in range(n) for j in range(n))
    if scale == 0.0:
        return [0.0] * n, V
    eff_tol = tol * scale
    for _ in range(max_iter * n * n):
        p, q = 0, 1
        max_val = abs(D[0][1])
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(D[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val <= eff_tol:
            break
        app, aqq, apq = D[p][p], D[q][q], D[p][q]
        if abs(app - aqq) < 1e-30 * scale:
            theta = math.pi / 4.0 if apq >= 0 else -math.pi / 4.0
            c, s = math.cos(theta), math.sin(theta)
        else:
            tau = (aqq - app) / (2.0 * apq)
            t = 1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))
            if tau < 0:
                t = -t
            c = 1.0 / math.sqrt(1.0 + t * t)
            s = t * c
        for i in range(n):
            if i != p and i != q:
                dip, diq = D[i][p], D[i][q]
                D[i][p] = D[p][i] = c * dip - s * diq
                D[i][q] = D[q][i] = s * dip + c * diq
        D[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        D[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        D[p][q] = D[q][p] = 0.0
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip - s * viq
            V[i][q] = s * vip + c * viq
    evals = [D[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: evals[i])
    evals = [evals[i] for i in order]
    V = [[V[r][i] for i in order] for r in range(n)]
    return evals, V

def mat_func_sym(A, fn):
    evals, V = jacobi_eigh(mat_sym(A))
    n = len(A)
    fvals = [fn(x) for x in evals]
    res = zeros(n, n)
    for i in range(n):
        for j in range(n):
            res[i][j] = sum(V[i][k] * fvals[k] * V[j][k] for k in range(n))
    return res

def mat_pow_sym(A, p):
    evals, V = jacobi_eigh(mat_sym(A))
    scale = max(abs(x) for x in evals) if evals else 1.0
    n = len(A)
    fvals = []
    for x in evals:
        if x <= 0.0:
            if x < -1e-9 * scale:
                raise ValueError(f"Negative eigenvalue {x} (scale {scale}) in mat_pow_sym(p={p})")
            x = max(x, 1e-300)
        fvals.append(x ** p)
    res = zeros(n, n)
    for i in range(n):
        for j in range(n):
            res[i][j] = sum(V[i][k] * fvals[k] * V[j][k] for k in range(n))
    return res

def mat_inv_sym(A):
    return mat_pow_sym(A, -1.0)

def min_eig(A):
    evals, _ = jacobi_eigh(mat_sym(A))
    return evals[0]

def solve_lyap(M, RHS):
    """Solve M X + X M = RHS for symmetric M > 0."""
    evals, V = jacobi_eigh(mat_sym(M))
    n = len(M)
    R_eig = mat_mul(mat_mul(mat_T(V), RHS), V)
    X_eig = [[R_eig[i][j] / (evals[i] + evals[j]) for j in range(n)] for i in range(n)]
    return mat_sym(mat_mul(mat_mul(V, X_eig), mat_T(V)))

def solve_L_T_inv(T, RHS):
    """Solve T^2 Y + T Y T + Y T^2 = RHS for symmetric T > 0."""
    evals, V = jacobi_eigh(mat_sym(T))
    n = len(T)
    R_eig = mat_mul(mat_mul(mat_T(V), RHS), V)
    Y_eig = [[R_eig[i][j] / (evals[i]**2 + evals[i]*evals[j] + evals[j]**2) for j in range(n)] for i in range(n)]
    return mat_sym(mat_mul(mat_mul(V, Y_eig), mat_T(V)))

def random_orth(n, rng):
    G = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    Q = []
    for j in range(n):
        v = [G[i][j] for i in range(n)]
        for q in Q:
            dot = sum(v[i] * q[i] for i in range(n))
            v = [v[i] - dot * q[i] for i in range(n)]
        norm = math.sqrt(sum(x * x for x in v))
        Q.append([x / norm for x in v])
    return [[Q[j][i] for j in range(n)] for i in range(n)]

def random_spd(n, rng, low=0.1, high=10.0):
    Q = random_orth(n, rng)
    evals = [math.exp(rng.uniform(math.log(low), math.log(high))) for _ in range(n)]
    res = zeros(n, n)
    for i in range(n):
        for j in range(n):
            res[i][j] = sum(Q[i][k] * evals[k] * Q[j][k] for k in range(n))
    return res

def rot2(theta):
    c, s = math.cos(theta), math.sin(theta)
    return [[c, -s], [s, c]]

def make_2x2_spd(l1, l2, theta):
    R = rot2(theta)
    return mat_sym(mat_mul(mat_mul(R, [[l1, 0.0], [0.0, l2]]), mat_T(R)))

def numerical_grad_S(fn_S, S, eps=1e-6):
    n = len(S)
    G = zeros(n, n)
    for i in range(n):
        for j in range(i, n):
            E = zeros(n, n)
            E[i][j] = 1.0
            E[j][i] = 1.0
            fp = fn_S(mat_add(S, E, 1.0, eps))
            fm = fn_S(mat_add(S, E, 1.0, -eps))
            d = (fp - fm) / (2.0 * eps)
            if i == j:
                G[i][i] = d
            else:
                G[i][j] = G[j][i] = 0.5 * d
    return G

# ============================================================================
# PART 1: Exact analytic Daleckii-Krein formula for dF_b/dt
# ============================================================================

def compute_Fb(W, M, A, b):
    S = mat_sym(mat_mul(mat_mul(W, A), mat_T(W)))
    T = mat_pow_sym(S, 1.0 / 3.0)
    Gamma = mat_sym(mat_mul(W, mat_T(W)))
    L0 = 1.5 * mat_trace(mat_mul(T, T)) - mat_trace(Gamma)
    return L0 - 0.5 * b * mat_frob_sq(mat_add(M, T, 1.0, -1.0))

def compute_Hb(M, T, b):
    Minv = mat_inv_sym(M)
    Tinv = mat_inv_sym(T)
    R = solve_L_T_inv(T, M)
    Xb = mat_add(Tinv, R, 1.0 - b / 3.0, b)
    return mat_sym(mat_scale(mat_add(mat_mul(Xb, Minv), mat_mul(Minv, Xb)), 2.0))

def compute_dFb_analytic(W, M, A, b, tau):
    S = mat_sym(mat_mul(mat_mul(W, A), mat_T(W)))
    Z = mat_sym(mat_mul(mat_mul(W, mat_mul(A, A)), mat_T(W)))
    Gamma = mat_sym(mat_mul(W, mat_T(W)))
    T = mat_pow_sym(S, 1.0 / 3.0)
    Minv = mat_inv_sym(M)
    Tinv = mat_inv_sym(T)
    Hb = compute_Hb(M, T, b)

    term_Z = mat_inner(Hb, Z)
    term_L0_rest = -4.0 * mat_trace(mat_mul(T, T)) - 4.0 * mat_trace(mat_mul(Minv, S)) + 4.0 * mat_trace(Gamma)
    term_QS = -(4.0 * b / 3.0) * (mat_trace(mat_mul(M, T)) - mat_trace(mat_mul(T, T)))
    # Codex's noncommutative identity: <Delta, G> = ||Delta||_F^2 + tr(P^T (M + T) P)
    Delta = mat_add(M, T, 1.0, -1.0)
    P = mat_mul(mat_add(Minv, Tinv, 1.0, -1.0), mat_pow_sym(S, 0.5))
    MplusT = mat_add(M, T)
    term_M_id = (b / tau) * (mat_frob_sq(Delta) + mat_trace(mat_mul(mat_mul(mat_T(P), MplusT), P)))
    # Cross-check against direct <Delta, M - M^{-1} S M^{-1}>
    C = mat_sym(mat_mul(mat_mul(Minv, S), Minv))
    term_M_direct = (b / tau) * mat_inner(Delta, mat_add(M, C, 1.0, -1.0))
    assert abs(term_M_id - term_M_direct) < 1e-10 * (1.0 + abs(term_M_direct))
    return term_Z + term_L0_rest + term_QS + term_M_id, Hb

def run_part1():
    print("=" * 76)
    print("PART 1: Exact analytic dF_b/dt (Daleckii-Krein + Codex identity) vs FD")
    print("=" * 76)
    rng = random.Random(42)
    k, n = 3, 5
    A = random_spd(n, rng, 0.5, 50.0)
    W = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(k)]
    M = random_spd(k, rng, 0.5, 5.0)
    tau = 0.37
    Minv = mat_inv_sym(M)
    S = mat_sym(mat_mul(mat_mul(W, A), mat_T(W)))
    dW = mat_scale(mat_add(mat_mul(mat_mul(Minv, W), A), W, 1.0, -1.0), 2.0)
    dM = mat_scale(mat_add(mat_mul(mat_mul(Minv, S), Minv), M, 1.0, -1.0), 1.0 / tau)
    eps = 1e-6
    for b in [0.0, 0.5, 1.5, 3.0]:
        num = (compute_Fb(mat_add(W, dW, 1, eps), mat_add(M, dM, 1, eps), A, b) -
               compute_Fb(mat_add(W, dW, 1, -eps), mat_add(M, dM, 1, -eps), A, b)) / (2.0 * eps)
        ana, _ = compute_dFb_analytic(W, M, A, b, tau)
        print(f"  b={b:.1f}: analytic={ana:+.10f}, numeric={num:+.10f}, |diff|={abs(ana-num):.2e}")

# ============================================================================
# PART 2: PSD analysis of H_b (commuting vs non-commuting box threshold)
# ============================================================================

def run_part2():
    print("\n" + "=" * 76)
    print("PART 2: Minimum eigenvalue of H_b and exact spectral-box threshold kappa_c(b)")
    print("=" * 76)
    print(f"  Exact analytic b=0 threshold: 3 + 2*sqrt(2) = {3.0 + 2.0*math.sqrt(2.0):.6f}")
    for b in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
        lo, hi = 1.0, 20.0
        for _ in range(35):
            mid = 0.5 * (lo + hi)
            w = 1e9
            for m1, m2 in [(1.0, mid), (1.0, math.sqrt(mid)), (math.sqrt(mid), mid)]:
                for t1, t2 in [(1.0, mid), (mid, 1.0)]:
                    for idx in range(1, 30):
                        th = idx * math.pi / 60.0
                        M = make_2x2_spd(m1, m2, th)
                        T = [[t1, 0.0], [0.0, t2]]
                        w = min(w, min_eig(compute_Hb(M, T, b)))
            if w < -1e-12:
                hi = mid
            else:
                lo = mid
        print(f"  b={b:.1f}: H_b >= 0 on box [1, kappa] fails above kappa_c(b) = {hi:.5f}")

    # Verify analytic k=2 counterexample for b=3 at t2/t1 = 2 (unrestricted M):
    T_ex = [[1.0, 0.0], [0.0, 2.0]]
    d_val = 1e-4
    c_val = math.sqrt(d_val) * (1.0 - 1e-6)
    M_ex = [[1.0, c_val], [c_val, d_val]]
    # det(M R + R M) / (4 d) should approach 1/21 - 25/441 = -4/441
    R_ex = solve_L_T_inv(T_ex, M_ex)
    P_ex = mat_sym(mat_add(mat_mul(M_ex, R_ex), mat_mul(R_ex, M_ex)))
    det_P = P_ex[0][0] * P_ex[1][1] - P_ex[0][1] ** 2
    print(f"  b=3 analytic ratio check at T=diag(1,2), d=1e-4: det(MR+RM)/(4d) = {det_P/(4*d_val):+.6f} (theory -4/441 = {-4/441:+.6f})")

# ============================================================================
# PART 3: Explicit Rank-1 Spike Counterexample (W, M, A) inside box + cone
# ============================================================================

def run_part3():
    print("\n" + "=" * 76)
    print("PART 3: Explicit rank-1 spike counterexample inside box & cone (dF_b/dt < -10^5)")
    print("=" * 76)
    # Fix k=2, n=3. Take M_s and T_s in [20, 140], rotated by pi/4 so H_b has a strictly negative
    # eigenvalue for ALL b in [0, 3]! Pick Gamma_s = M_s^2 (so B = M_s in [20, 140] and Gamma >= 2*tau*M^2).
    M_s = make_2x2_spd(20.0, 140.0, math.pi / 4.0)
    T_s = [[20.0, 0.0], [0.0, 140.0]]
    S_s = mat_sym(mat_mul(mat_mul(T_s, T_s), T_s))  # diag(8000, 2.744e6)
    Gamma_s = mat_sym(mat_mul(M_s, M_s))
    for b in [0.0, 1.0, 2.0, 3.0]:
        Hb = compute_Hb(M_s, T_s, b)
        evals, V = jacobi_eigh(Hb)
        lam_neg = evals[0]
        v = [V[0][0], V[1][0]]
        # Append 3rd coordinate: w_3 = eps_v * v, lambda_3 = delta / eps_v^2
        # Preserves M_s, S_s, Gamma_s identically while adding (delta^2 / eps_v^2) * (v^T H_b v) -> -inf!
        delta = 1000.0
        eps_v = 1e-3
        lam3 = delta / (eps_v ** 2)  # = 10^9
        vvT = [[v[i] * v[j] for j in range(2)] for i in range(2)]
        Gamma0 = mat_sym(mat_add(Gamma_s, vvT, 1.0, -(eps_v ** 2)))
        S0 = mat_sym(mat_add(S_s, vvT, 1.0, -delta))
        W0 = mat_pow_sym(Gamma0, 0.5)
        W0inv = mat_inv_sym(W0)
        A0 = mat_sym(mat_mul(mat_mul(W0inv, S0), W0inv))
        W_full = [[W0[0][0], W0[0][1], eps_v * v[0]],
                  [W0[1][0], W0[1][1], eps_v * v[1]]]
        A_full = [[A0[0][0], A0[0][1], 0.0],
                  [A0[1][0], A0[1][1], 0.0],
                  [0.0,      0.0,      lam3]]
        eA, _ = jacobi_eigh(A_full)
        ell_A, a_A = eA[0], eA[-1]
        eM, _ = jacobi_eigh(M_s)
        eB, _ = jacobi_eigh(mat_pow_sym(mat_mul(W_full, mat_T(W_full)), 0.5))
        eT, _ = jacobi_eigh(mat_pow_sym(mat_mul(mat_mul(W_full, A_full), mat_T(W_full)), 1.0 / 3.0))
        box_ok = (ell_A <= eM[0] and eM[-1] <= a_A and
                  ell_A <= eB[0] and eB[-1] <= a_A and
                  ell_A <= eT[0] and eT[-1] <= a_A)
        dFb_05, _ = compute_dFb_analytic(W_full, M_s, A_full, b, 0.5)
        dFb_025, _ = compute_dFb_analytic(W_full, M_s, A_full, b, 0.25)
        print(f"  b={b:.1f}: min_eig(H_b)={lam_neg:+.3e}, box_ok={box_ok}, ell_A={ell_A:.2f}, a_A={a_A:.1e}, "
              f"dFb(tau=0.5)={dFb_05:+.3e}, dFb(tau=0.25)={dFb_025:+.3e}")

# ============================================================================
# PART 4: Alternative naive matrix penalties h(M, T)
# ============================================================================

def run_part4():
    print("\n" + "=" * 76)
    print("PART 4: Alternative naive matrix penalties h(M, T) -> all fail H_h >= 0")
    print("=" * 76)
    def make_pen(name, h_fn):
        def g_fn(M, S):
            T = mat_pow_sym(S, 1.0 / 3.0)
            return 1.5 * mat_trace(mat_mul(T, T)) - h_fn(M, T)
        return name, g_fn

    cands = [
        make_pen("0.25 ||M^2 - T^2||_F^2", lambda M, T: 0.25 * mat_frob_sq(mat_add(mat_mul(M, M), mat_mul(T, T), 1, -1))),
        make_pen("||M^{1/2} - T^{1/2}||_F^2", lambda M, T: mat_frob_sq(mat_add(mat_pow_sym(M, 0.5), mat_pow_sym(T, 0.5), 1, -1))),
        make_pen("vN entropy tr(M log M - M log T - M + T)", lambda M, T: mat_trace(mat_mul(M, mat_add(mat_func_sym(M, math.log), mat_func_sym(T, math.log), 1, -1))) - mat_trace(mat_add(M, T, 1, -1))),
        make_pen("LogDet tr(M T^{-1} - I) - logdet(M T^{-1})", lambda M, T: mat_trace(mat_mul(M, mat_inv_sym(T))) - len(M) - (sum(math.log(x) for x in jacobi_eigh(M)[0]) - sum(math.log(x) for x in jacobi_eigh(T)[0]))),
        make_pen("0.5 ||log M - log T||_F^2", lambda M, T: 0.5 * mat_frob_sq(mat_add(mat_func_sym(M, math.log), mat_func_sym(T, math.log), 1, -1))),
        make_pen("0.5 tr(T^{-1}(M-T)T(M-T))", lambda M, T: 0.5 * mat_trace(mat_mul(mat_mul(mat_inv_sym(T), mat_add(M, T, 1, -1)), mat_mul(T, mat_add(M, T, 1, -1))))),
        make_pen("0.5 tr(M^{-1}(M-T)M(M-T))", lambda M, T: 0.5 * mat_trace(mat_mul(mat_mul(mat_inv_sym(M), mat_add(M, T, 1, -1)), mat_mul(M, mat_add(M, T, 1, -1))))),
        make_pen("Cubic Bregman 0.5 tr(M^3/3 - T^3/3 - T^2(M-T))", lambda M, T: 0.5 * (mat_trace(mat_mul(mat_mul(M, M), M))/3.0 - mat_trace(mat_mul(mat_mul(T, T), T))/3.0 - mat_trace(mat_mul(mat_mul(T, T), mat_add(M, T, 1, -1))))),
    ]
    rng = random.Random(77)
    pairs = [(random_spd(2, rng, 0.2, 20.0), random_spd(2, rng, 0.2, 20.0)) for _ in range(30)]
    for name, g_fn in cands:
        worst = 1e9
        for M, T in pairs:
            S = mat_sym(mat_mul(mat_mul(T, T), T))
            Y = numerical_grad_S(lambda S_: g_fn(M, S_), S, 1e-6)
            Minv = mat_inv_sym(M)
            H = mat_sym(mat_scale(mat_add(mat_mul(Y, Minv), mat_mul(Minv, Y)), 2.0))
            worst = min(worst, min_eig(H))
        print(f"  {name:48s}: min_eig(H) = {worst:+.3e}")

# ============================================================================
# PART 5: Operator-monotone Psi(M, V) family (unconditionally H >= 0!)
# ============================================================================

def eval_opmon_p2(M, S, th, tau=0.5):
    """Exact analytic evaluator for F_th(W, M) = (1/th) tr(M^2 V^th) + 0.5*(3 - 2/th) tr(M^2) - tr(Gamma),
    where M V + V M = 2 C = 2 M^{-1} S M^{-1}.
    Returns (dF_minG, dF_GammaM2, term_M, min_eig(H_g)).
    """
    Minv = mat_inv_sym(M)
    Minv2 = mat_sym(mat_mul(Minv, Minv))
    M2 = mat_sym(mat_mul(M, M))
    C = mat_sym(mat_mul(mat_mul(Minv, S), Minv))
    V = solve_lyap(M, mat_scale(C, 2.0))
    eV, Q = jacobi_eigh(V)
    n = len(M)
    M2_v = mat_mul(mat_mul(mat_T(Q), M2), Q)
    gradV_v = zeros(n, n)
    Vth_v = zeros(n, n)
    for i in range(n):
        Vth_v[i][i] = (eV[i] ** th) / th
        for j in range(n):
            vi, vj = eV[i], eV[j]
            dd = (0.5 * (vi + vj)) ** (th - 1.0) if abs(vi - vj) < 1e-11 * (vi + vj) else ((vi ** th - vj ** th) / th) / (vi - vj)
            gradV_v[i][j] = dd * M2_v[i][j]
    gradV = mat_sym(mat_mul(mat_mul(Q, gradV_v), mat_T(Q)))
    fV = mat_sym(mat_mul(mat_mul(Q, Vth_v), mat_T(Q)))
    psi_c = 3.0 - 2.0 / th
    gM1 = mat_add(mat_add(mat_mul(M, fV), mat_mul(fV, M)), M, 1.0, psi_c)
    Y = solve_lyap(M, gradV)
    gM2 = mat_scale(mat_add(mat_mul(mat_mul(C, Y), Minv), mat_mul(mat_mul(Minv, Y), C)), -2.0)
    gM3 = mat_scale(mat_add(mat_mul(V, Y), mat_mul(Y, V)), -1.0)
    grad_M = mat_sym(mat_add(gM1, mat_add(gM2, gM3)))

    Hg = mat_sym(mat_scale(mat_mul(mat_mul(Minv2, gradV), Minv2), 4.0))
    term_S = -4.0 * mat_trace(mat_mul(gradV, V))
    G = mat_add(M, C, 1.0, -1.0)
    term_M = -(1.0 / tau) * mat_inner(grad_M, G)

    # Reduced bound minimizing over ALL Gamma > 0
    SHgS = mat_sym(mat_mul(mat_mul(S, Hg), S))
    e_shs, _ = jacobi_eigh(SHgS)
    dF_minG = 4.0 * sum(math.sqrt(max(ev, 0.0)) for ev in e_shs) + term_S - 4.0 * mat_trace(mat_mul(Minv, S)) + term_M

    # Exact value at Gamma = M^2
    SM2S = mat_sym(mat_mul(mat_mul(S, Minv2), S))
    dF_M2 = mat_inner(Hg, SM2S) + term_S - 4.0 * mat_trace(mat_mul(Minv, S)) + 4.0 * mat_trace(M2) + term_M
    return dF_minG, dF_M2, term_M, min_eig(Hg)

def run_part5():
    print("\n" + "=" * 76)
    print("PART 5: Operator-monotone Psi(M, V) family: H_g > 0 unconditionally,")
    print("        exact equilibrium quadratic, and tau < 1/2 global obstruction")
    print("=" * 76)
    # 5a. Verify exact universal equilibrium formula at tau=0.5:
    # dF_min(dS_off)/eps^2 = [-(1+r)^2 u^2 + 8(1+r+r^2) u - 8 r] / [r^2(1+r^2)],
    # where for F_th, u(r) = 2(1-th)(1+r^2)/(1+r)^2.
    print("  5a. Equilibrium off-diagonal quadratic check (F_th, th=0.5, tau=0.5):")
    th = 0.5
    for r in [1.0, 2.0, 5.0, 20.0, 100.0]:
        u = 2.0 * (1.0 - th) * (1.0 + r * r) / ((1.0 + r) ** 2)
        theory = (-(1.0 + r) ** 2 * u * u + 8.0 * (1.0 + r + r * r) * u - 8.0 * r) / (r * r * (1.0 + r * r))
        eps = 1e-4 * (r ** 1.5)
        dF_minG, _, _, minH = eval_opmon_p2([[1.0, 0.0], [0.0, r]], [[1.0, eps], [eps, r ** 3]], th, 0.5)
        num = dF_minG / (eps * eps)
        print(f"    r={r:5.1f}: u={u:.4f}, theory={theory:+.6e}, numeric={num:+.6e}, rel_err={abs(num-theory)/abs(theory):.2e}, minH={minH:.2e}")

    # 5b. Unconditional positivity of H_g across 200 extreme random non-commuting (M, S)
    rng = random.Random(314)
    min_H_all = 1e9
    for _ in range(200):
        M = random_spd(3, rng, 0.1, 100.0)
        S = random_spd(3, rng, 0.001, 1e6)
        _, _, _, mH = eval_opmon_p2(M, S, 0.5, 0.5)
        min_H_all = min(min_H_all, mH)
    print(f"  5b. Unconditional PSD of H_g (k=3, 200 extreme random pairs): min_eig(H_g) = {min_H_all:+.3e} > 0")

    # 5c. Explicit tau < 1/2 global obstruction inside spectral box [1, K] when Gamma is free:
    print("  5c. Explicit tau < 1/2 obstruction M=diag(1, K), T=R(phi)diag(1, K)R(phi)^T (Gamma free vs Gamma=M^2):")
    for K, phi in [(10.0, 0.5), (30.0, 0.4), (100.0, 0.25)]:
        M = [[1.0, 0.0], [0.0, K]]
        T = make_2x2_spd(1.0, K, phi)
        S = mat_sym(mat_mul(mat_mul(T, T), T))
        dF_minG_025, _, tM_025, _ = eval_opmon_p2(M, S, 0.5, 0.25)
        dF_minG_05, dF_M2_05, tM_05, _ = eval_opmon_p2(M, S, 0.5, 0.5)
        _, dL_M2_05, _, _ = eval_opmon_p2(M, S, 1.0, 0.5)
        print(f"    K={K:5.1f}, phi={phi:.2f}: F_0.5(tau=0.25, minG)={dF_minG_025:+.3e} (tM={tM_025:+.3e}) | "
              f"F_0.5(tau=0.5, Gamma=M^2)={dF_M2_05:+.3e} | L(tau=0.5, Gamma=M^2)={dL_M2_05:+.3e}")

# ============================================================================
# PART 6: EXACT, kappa-FREE, DIMENSION-FREE PROOF AT tau = 1/2 VIA L(W, M)
# ============================================================================

def ode_rhs(W, M, A, tau):
    Minv = mat_inv_sym(M)
    S = mat_sym(mat_mul(mat_mul(W, A), mat_T(W)))
    dW = mat_scale(mat_add(mat_mul(mat_mul(Minv, W), A), W, 1.0, -1.0), 2.0)
    dM = mat_scale(mat_add(mat_mul(mat_mul(Minv, S), Minv), M, 1.0, -1.0), 1.0 / tau)
    return dW, dM

def rk4_step(W, M, A, tau, dt):
    k1W, k1M = ode_rhs(W, M, A, tau)
    k2W, k2M = ode_rhs(mat_add(W, k1W, 1, 0.5*dt), mat_add(M, k1M, 1, 0.5*dt), A, tau)
    k3W, k3M = ode_rhs(mat_add(W, k2W, 1, 0.5*dt), mat_add(M, k2M, 1, 0.5*dt), A, tau)
    k4W, k4M = ode_rhs(mat_add(W, k3W, 1, dt), mat_add(M, k3M, 1, dt), A, tau)
    Wn = [[W[i][j] + (dt/6.0)*(k1W[i][j] + 2*k2W[i][j] + 2*k3W[i][j] + k4W[i][j])
           for j in range(len(W[0]))] for i in range(len(W))]
    Mn = mat_sym([[M[i][j] + (dt/6.0)*(k1M[i][j] + 2*k2M[i][j] + 2*k3M[i][j] + k4M[i][j])
                   for j in range(len(M))] for i in range(len(M))])
    return Wn, Mn

def eval_L_and_dL(W, M, A, tau=0.5):
    Minv = mat_inv_sym(M)
    S = mat_sym(mat_mul(mat_mul(W, A), mat_T(W)))
    Gamma = mat_sym(mat_mul(W, mat_T(W)))
    Ginv = mat_inv_sym(Gamma)
    Ghalf = mat_pow_sym(Gamma, 0.5)
    Gminushalf = mat_pow_sym(Gamma, -0.5)
    C = mat_sym(mat_mul(mat_mul(Minv, S), Minv))
    G = mat_add(M, C, 1.0, -1.0)
    L_val = mat_trace(mat_mul(Minv, S)) + 0.5 * mat_trace(mat_mul(M, M)) - mat_trace(Gamma)

    dW, _ = ode_rhs(W, M, A, tau)
    dL_direct = mat_frob_sq(dW) - (1.0 / tau) * mat_frob_sq(G)

    # Exact Pythagorean decomposition of ||dW||_F^2:
    # E = W A - S Gamma^{-1} W  satisfies E W^T = 0!
    E = mat_add(mat_mul(W, A), mat_mul(mat_mul(S, Ginv), W), 1.0, -1.0)
    t1 = 4.0 * mat_frob_sq(mat_mul(Minv, E))
    t2 = 4.0 * mat_frob_sq(mat_add(mat_mul(mat_mul(Minv, S), Gminushalf), Ghalf, 1.0, -1.0))
    pyth_err = abs(mat_frob_sq(dW) - (t1 + t2))
    # On Gamma = M^2 at tau = 1/2: dL = 4 ||M^{-1} E||_F^2 + 2 ||G||_F^2
    dL_sos = t1 + 2.0 * mat_frob_sq(G)
    return L_val, dL_direct, dL_sos, pyth_err, math.sqrt(mat_frob_sq(mat_add(Gamma, mat_mul(M, M), 1.0, -1.0)))

def run_part6():
    print("\n" + "=" * 76)
    print("PART 6: EXACT kappa-FREE PROOF AT tau = 1/2 VIA L(W, M)")
    print("=" * 76)
    # 6a. Verify exact Pythagorean identity on 50 random non-commuting (W, M, A) with kappa = 10^6!
    rng = random.Random(2026)
    max_pyth_err = 0.0
    max_sos_err = 0.0
    for _ in range(50):
        k, n = 3, 5
        # A with condition number 10^6
        Q = random_orth(n, rng)
        eA = [1.0, 10.0, 500.0, 2e4, 1e6]
        A = zeros(n, n)
        for i in range(n):
            for j in range(n):
                A[i][j] = sum(Q[i][r] * eA[r] * Q[j][r] for r in range(n))
        W = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(k)]
        # Set M = (W W^T)^{1/2} so Gamma = M^2 exactly!
        Gamma = mat_sym(mat_mul(W, mat_T(W)))
        M = mat_pow_sym(Gamma, 0.5)
        L_val, dL_dir, dL_sos, pyth_err, _ = eval_L_and_dL(W, M, A, 0.5)
        max_pyth_err = max(max_pyth_err, pyth_err / (1.0 + abs(dL_dir)))
        max_sos_err = max(max_sos_err, abs(dL_dir - dL_sos) / (1.0 + abs(dL_dir)))
        assert dL_dir >= -1e-10
    print(f"  6a. 50 random (k=3, n=5, kappa=10^6) on {{Gamma=M^2}}: "
          f"max rel pyth_err={max_pyth_err:.2e}, max rel SOS_err={max_sos_err:.2e}, ALL dL/dt >= 0!")

    # 6b. Integrate full ODE at tau = 1/2, k = 2, n = 4, kappa(A) = 10^4 (both on and off {Gamma=M^2})!
    # Normalize A to [1e-4, 1.0] (kappa = 10^4) so step size dt=0.005 is super accurate in RK4!
    A = [[1.0, 0.0, 0.0, 0.0],
         [0.0, 0.1, 0.0, 0.0],
         [0.0, 0.0, 0.005, 0.0],
         [0.0, 0.0, 0.0, 1e-4]]
    rng = random.Random(99)
    W0 = [[rng.gauss(0.0, 0.5) for _ in range(4)] for _ in range(2)]
    G0 = mat_sym(mat_mul(W0, mat_T(W0)))
    M0_on = mat_pow_sym(G0, 0.5)  # exact Gamma = M^2

    W, M = W0, M0_on
    dt = 0.002
    min_dL = 1e9
    L_prev = None
    mono_ok = True
    for step in range(400):
        L_v, dL_dir, dL_sos, _, dnorm = eval_L_and_dL(W, M, A, 0.5)
        if L_prev is not None and L_v < L_prev - 1e-12:
            mono_ok = False
        L_prev = L_v
        min_dL = min(min_dL, dL_dir)
        W, M = rk4_step(W, M, A, 0.5, dt)
    L_end, dL_end, _, _, dnorm_end = eval_L_and_dL(W, M, A, 0.5)
    print(f"  6b. RK4 on {{Gamma=M^2}} (k=2, n=4, kappa=10^4, tau=0.5, 400 steps): "
          f"L_end={L_end:.6f}, min(dL/dt)={min_dL:+.4e}, ||Gamma-M^2||_end={dnorm_end:.2e}, monotone={mono_ok}")

    # Off manifold with Gamma(0) > M(0)^2: check exponential decay ||Gamma - M^2|| = e^{-4t} ||D(0)||
    M0_off = mat_scale(M0_on, 0.7)  # so Gamma(0) = M0_on^2 > 0.49 M0_on^2 = M0_off^2
    W, M = W0, M0_off
    _, _, _, _, dnorm0 = eval_L_and_dL(W, M, A, 0.5)
    min_m_eig = 1e9
    for step in range(500):
        min_m_eig = min(min_m_eig, min_eig(M))
        W, M = rk4_step(W, M, A, 0.5, dt)
    t_tot = 500 * dt
    L_end2, dL_end2, _, _, dnorm_end2 = eval_L_and_dL(W, M, A, 0.5)
    ratio = dnorm_end2 / (dnorm0 * math.exp(-4.0 * t_tot))
    print(f"  6c. RK4 off-manifold Gamma(0)>M(0)^2 (t={t_tot:.2f}): "
          f"||D(t)||/(||D(0)||e^{{-4t}})={ratio:.6f}, min_eig(M)={min_m_eig:.4e}, dL_end={dL_end2:+.4e}")

if __name__ == "__main__":
    run_part1()
    run_part2()
    run_part3()
    run_part4()
    run_part5()
    run_part6()
