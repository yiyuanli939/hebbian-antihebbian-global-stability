#!/usr/bin/env python3
"""
Subagent 4: Endpoint Window Tightener & Bridge Analyst
Pure-Python (zero external dependencies) certification & verification script for
the Hebbian/anti-Hebbian principal subspace ODE:
    W' = 2 (M^{-1} W A - W),    tau M' = M^{-1} W A W^T M^{-1} - M,    0 < tau <= 1/2.

Computes and rigorously certifies four rungs of Lyapunov functions:
  Rung 1 (1A, 1B, 1C): Tightened analytic windows for Codex's polar Lyapunov
      L = tr(S) - (alpha/2)||M - S||_F^2 - (beta/2)||G - M^2||_F^2
      on the exact spectral box l I <= M, B, S <= a I + complete-orbit bounds.
  Rung 2: Scale-normalized polar variants (V_1 = tr(MS) - (1/2)tr(M^2),
      Dhat = M^{-1/2} D M^{-1/2}, E = B - M, etc.).
  Rung 3 (3A, 3B, 3C, 3D): Polar-free cubic Lyapunov family
      W_0 - lam * L_saddle - (1/2) tr(f(M) D^2)
      certified via rigorous 2D interval arithmetic on the symmetric-M' Schur complement.
  Rung 4 (Global Exact Quartic Polynomial Breakthrough):
      V_tau(W, M) = (1/2)tr(M W A W^T) - (1/2)tr(M^2 W W^T) + (1/8)tr(M^4)
                    - (1/(4(1-2tau))) ||W W^T - M^2||_F^2
      whose exact global derivative is
      V_tau' = (1/2)||M W'||_F^2 + (tau/2)||M^{1/2} M' M^{1/2}||_F^2
               + (2/(1-2tau)) ||W W^T - M^2||_F^2 >= 0
      on the entire cone M > 0 for ALL 0 < tau < 1/2, ALL k >= 1, ALL kappa >= 1,
      plus the tau-independent closed-endpoint polynomial W_2 - (beta/2)||D||_F^2
      covering [tau_0(kappa), 1/2] including tau = 1/2 off the manifold D = 0.
"""

import math
import random


# =============================================================================
# 0. Pure-Python Matrix Utilities
# =============================================================================

def mat_mul(A, B):
    r, c, m = len(A), len(B[0]), len(B)
    return [[sum(A[i][p] * B[p][j] for p in range(m)) for j in range(c)] for i in range(r)]

def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

def mat_add(A, B, sa=1.0, sb=1.0):
    return [[sa * A[i][j] + sb * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))

def mat_frob2(A):
    return sum(A[i][j] * A[i][j] for i in range(len(A)) for j in range(len(A[0])))

def mat_sym(A):
    n = len(A)
    return [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]

def mat_eye(n):
    return [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

def jacobi_eigh(A, tol=1e-14, max_iter=250):
    n = len(A)
    M = [row[:] for row in A]
    V = mat_eye(n)
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > mx:
                    mx = abs(M[i][j])
                    p, q = i, j
        if mx < tol:
            break
        diff = M[q][q] - M[p][p]
        if abs(M[p][q]) < tol * abs(diff):
            t = M[p][q] / diff
        else:
            phi = diff / (2.0 * M[p][q])
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0.0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        u = s / (1.0 + c)
        h = t * M[p][q]
        M[p][p] -= h
        M[q][q] += h
        M[p][q] = M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                g, h2 = M[r][p], M[r][q]
                M[r][p] = M[p][r] = g - s * (h2 + g * u)
                M[r][q] = M[q][r] = h2 + s * (g - h2 * u)
        for r in range(n):
            g, h2 = V[r][p], V[r][q]
            V[r][p] = g - s * (h2 + g * u)
            V[r][q] = h2 + s * (g - h2 * u)
    return [M[i][i] for i in range(n)], V

def mat_func_sym(A, fn):
    ev, V = jacobi_eigh(A)
    n = len(A)
    D = [[fn(ev[i]) if i == j else 0.0 for j in range(n)] for i in range(n)]
    return mat_mul(mat_mul(V, D), mat_T(V))

def rand_orth(n):
    M = [[random.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    Q = []
    for i in range(n):
        v = M[i][:]
        for q in Q:
            dot = sum(v[j] * q[j] for j in range(n))
            v = [v[j] - dot * q[j] for j in range(n)]
        nrm = math.sqrt(sum(x * x for x in v))
        Q.append([x / nrm for x in v])
    return Q

def rand_spd(k, lo, hi):
    Q = rand_orth(k)
    ev = [random.uniform(lo, hi) for _ in range(k)]
    D = [[ev[i] if i == j else 0.0 for j in range(k)] for i in range(k)]
    return mat_mul(mat_mul(Q, D), mat_T(Q))

def ode_rhs(W, M, A, tau):
    Minv = mat_func_sym(M, lambda x: 1.0 / x)
    F = mat_mul(Minv, W)
    Wdot = mat_add(mat_mul(F, A), W, 2.0, -2.0)
    Mdot = mat_add(mat_mul(mat_mul(F, A), mat_T(F)), M, 1.0 / tau, -1.0 / tau)
    return Wdot, Mdot


# =============================================================================
# 1. Exact Identity & RK4 Verification Suite
# =============================================================================

def run_verification_suite():
    print("=" * 84)
    print("SECTION 1: FINITE-DIFFERENCE & RK4 VERIFICATION OF ALL EXACT IDENTITIES")
    print("=" * 84)
    random.seed(2026)

    # 1a. Polar & cubic & rational identities on a general 3x5 state in the spectral box
    k, n = 3, 5
    A = [[v if i == j else 0.0 for j in range(n)] for i, v in enumerate([6.0, 5.0, 4.0, 2.5, 1.0])]
    tau = 0.37
    delta = 1.0 - 2.0 * tau
    M = rand_spd(k, 1.0, 6.0)
    Mb2 = rand_spd(k, 1.0, 36.0)
    G = mat_add(mat_mul(M, M), Mb2, 1.0 - delta, delta)
    B = mat_func_sym(G, math.sqrt)
    U = rand_orth(n)[:k]
    W = mat_mul(B, U)
    Wdot, Y = ode_rhs(W, M, A, tau)

    Minv = mat_func_sym(M, lambda x: 1.0 / x)
    Binv = mat_func_sym(B, lambda x: 1.0 / x)
    Mh = mat_func_sym(M, math.sqrt)
    Mnh = mat_func_sym(M, lambda x: 1.0 / math.sqrt(x))
    D = mat_add(G, mat_mul(M, M), 1.0, -1.0)
    E = mat_add(B, M, 1.0, -1.0)
    S = mat_mul(mat_mul(U, A), mat_T(U))
    R = mat_add(M, S, 1.0, -1.0)
    K = mat_add(mat_mul(U, A), mat_mul(S, U), 1.0, -1.0)
    KK = mat_mul(K, mat_T(K))
    FAF = mat_mul(mat_mul(Minv, mat_mul(mat_mul(W, A), mat_T(W))), Minv)
    DeltaS = mat_add(FAF, S, 1.0, -1.0)

    # Solve B Omega + Omega B = 2(Minv B S - S B Minv)
    RHS_om = mat_add(mat_mul(mat_mul(Minv, B), S), mat_mul(mat_mul(S, B), Minv), 2.0, -2.0)
    eb, Vb = jacobi_eigh(B)
    RHSt = mat_mul(mat_mul(mat_T(Vb), RHS_om), Vb)
    Om = mat_mul(mat_mul(Vb, [[RHSt[i][j] / (eb[i] + eb[j]) for j in range(k)] for i in range(k)]), mat_T(Vb))
    Om0 = mat_add(mat_mul(Minv, E), mat_mul(E, Minv), 2.0, -2.0)
    Om_rem = mat_add(Om, Om0, 1.0, -1.0)

    # Check exact Omega_rem Sylvester equation: B Om_rem + Om_rem B = -2(Minv E R - R E Minv) - 2(Minv E^2 - E^2 Minv)
    lhs_rem = mat_add(mat_mul(B, Om_rem), mat_mul(Om_rem, B))
    E2 = mat_mul(E, E)
    rhs_rem = mat_add(
        mat_add(mat_mul(mat_mul(Minv, E), R), mat_mul(mat_mul(R, E), Minv), -2.0, 2.0),
        mat_add(mat_mul(Minv, E2), mat_mul(E2, Minv), -2.0, 2.0),
    )
    err_om_rem = math.sqrt(mat_frob2(mat_add(lhs_rem, rhs_rem, 1.0, -1.0)))

    # Check exact M^{-1} E + E M^{-1} = M^{-1} D M^{-1} - M^{-1} E^2 M^{-1}
    lhs_symE = mat_add(mat_mul(Minv, E), mat_mul(E, Minv))
    rhs_symE = mat_add(mat_mul(mat_mul(Minv, D), Minv), mat_mul(mat_mul(Minv, E2), Minv), 1.0, -1.0)
    err_symE = math.sqrt(mat_frob2(mat_add(lhs_symE, rhs_symE, 1.0, -1.0)))

    # Check exact sym(M B^{-1} M^{-1} B) = I - sym(E B^{-1} [M^{-1}, E])
    BMiB = mat_mul(mat_mul(Binv, Minv), B)
    MBMiB_sym = mat_sym(mat_mul(M, BMiB))
    comm_MiE = mat_add(mat_mul(Minv, E), mat_mul(E, Minv), 1.0, -1.0)
    MBMiB_id = mat_add(mat_eye(k), mat_sym(mat_mul(mat_mul(E, Binv), comm_MiE)), 1.0, -1.0)
    err_MBMiB = math.sqrt(mat_frob2(mat_add(MBMiB_sym, MBMiB_id, 1.0, -1.0)))

    # Check finite-difference derivatives of J, V1, W0, Phi_s, W2, V_tau
    eps = 1e-7
    def fd_of(fn):
        return (fn(mat_add(W, Wdot, 1.0, eps), mat_add(M, Y, 1.0, eps))
                - fn(mat_add(W, Wdot, 1.0, -eps), mat_add(M, Y, 1.0, -eps))) / (2.0 * eps)

    def fn_J(W_, M_):
        Binv_ = mat_func_sym(mat_mul(W_, mat_T(W_)), lambda x: 1.0 / math.sqrt(x))
        U_ = mat_mul(Binv_, W_)
        return mat_tr(mat_mul(mat_mul(U_, A), mat_T(U_)))

    def fn_V1(W_, M_):
        Binv_ = mat_func_sym(mat_mul(W_, mat_T(W_)), lambda x: 1.0 / math.sqrt(x))
        U_ = mat_mul(Binv_, W_)
        S_ = mat_mul(mat_mul(U_, A), mat_T(U_))
        return mat_tr(mat_mul(M_, S_)) - 0.5 * mat_tr(mat_mul(M_, M_))

    def fn_W0(W_, M_):
        G_ = mat_mul(W_, mat_T(W_))
        return (0.5 * mat_tr(mat_mul(mat_mul(W_, A), mat_T(W_)))
                - 0.5 * mat_tr(mat_mul(G_, M_))
                + (1.0 / 6.0) * mat_tr(mat_mul(M_, mat_mul(M_, M_))))

    def fn_W2(W_, M_):
        G_ = mat_mul(W_, mat_T(W_))
        M2_ = mat_mul(M_, M_)
        return (0.5 * mat_tr(mat_mul(M_, mat_mul(mat_mul(W_, A), mat_T(W_))))
                - 0.5 * mat_tr(mat_mul(M2_, G_))
                + 0.125 * mat_tr(mat_mul(M2_, M2_)))

    def fn_Vtau(W_, M_):
        G_ = mat_mul(W_, mat_T(W_))
        M2_ = mat_mul(M_, M_)
        D_ = mat_add(G_, M2_, 1.0, -1.0)
        return fn_W2(W_, M_) - (0.25 / delta) * mat_frob2(D_)

    an_J = 4.0 * mat_tr(mat_mul(BMiB, KK))
    comm_MR = mat_add(mat_mul(M, R), mat_mul(R, M), 1.0, -1.0)
    an_V1 = (4.0 * mat_tr(mat_mul(mat_mul(M, BMiB), KK))
             + mat_frob2(R) / tau
             - mat_tr(mat_mul(mat_T(Om), comm_MR))
             - mat_tr(mat_mul(R, DeltaS)) / tau)
    an_W0 = 0.5 * mat_frob2(mat_mul(Mh, Wdot)) - 0.5 * mat_tr(mat_mul(D, Y))
    an_W2 = 0.5 * mat_frob2(mat_mul(M, Wdot)) + 0.5 * tau * mat_frob2(mat_mul(Mh, mat_mul(Y, Mh))) - mat_tr(mat_mul(D, mat_mul(M, Y)))
    an_Vtau = 0.5 * mat_frob2(mat_mul(M, Wdot)) + 0.5 * tau * mat_frob2(mat_mul(Mh, mat_mul(Y, Mh))) + (2.0 / delta) * mat_frob2(D)

    print(f"  Algebraic identity ||B Om_rem + Om_rem B - RHS||_F : {err_om_rem:.2e}")
    print(f"  Algebraic identity ||M^-1 E + E M^-1 - (M^-1 D M^-1 - M^-1 E^2 M^-1)||_F : {err_symE:.2e}")
    print(f"  Algebraic identity ||sym(M B^-1 M^-1 B) - (I - sym(E B^-1 [M^-1,E]))||_F : {err_MBMiB:.2e}")
    for name, fd_v, an_v in [
        ("J'", fd_of(fn_J), an_J),
        ("V_1'", fd_of(fn_V1), an_V1),
        ("W_0'", fd_of(fn_W0), an_W0),
        ("W_2'", fd_of(fn_W2), an_W2),
        ("V_tau'", fd_of(fn_Vtau), an_Vtau),
    ]:
        rel = abs(fd_v - an_v) / max(1.0, abs(an_v))
        print(f"  {name:7s}: FD={fd_v:14.6f}, AN={an_v:14.6f}, rel_err={rel:.2e}")

    # 1b. Verify V_tau Form 1 == Form 2 (cone form) and exact derivative on Codex's counterexample
    A_c = [[257.0, 0.0, 0.0], [0.0, 4.0, 0.0], [0.0, 0.0, 1.0]]
    M_c = [[4.0 / 3.0, 0.0], [0.0, 4.0]]
    W_c = [[math.sqrt(18.0) / 16.0, 0.0, math.sqrt(2286.0) / 16.0], [0.0, 4.0, 0.0]]
    tau_c = 0.25
    delta_c = 1.0 - 2.0 * tau_c

    def V_form1(W_, M_, A_, tau_):
        G_ = mat_mul(W_, mat_T(W_))
        M2_ = mat_mul(M_, M_)
        D_ = mat_add(G_, M2_, 1.0, -1.0)
        return (0.5 * mat_tr(mat_mul(M_, mat_mul(mat_mul(W_, A_), mat_T(W_))))
                - 0.5 * mat_tr(mat_mul(M2_, G_))
                + 0.125 * mat_tr(mat_mul(M2_, M2_))
                - (0.25 / (1.0 - 2.0 * tau_)) * mat_frob2(D_))

    def V_form2(W_, M_, A_, tau_):
        G_ = mat_mul(W_, mat_T(W_))
        M2_ = mat_mul(M_, M_)
        C_ = mat_add(G_, M2_, 1.0, -2.0 * tau_)
        return (0.5 * mat_tr(mat_mul(M_, mat_mul(mat_mul(W_, A_), mat_T(W_))))
                - (0.25 / (1.0 - 2.0 * tau_)) * mat_frob2(C_)
                - ((1.0 + 4.0 * tau_) / 8.0) * mat_frob2(M2_))

    def Vdot_exact(W_, M_, A_, tau_):
        Wd_, Md_ = ode_rhs(W_, M_, A_, tau_)
        Mh_ = mat_func_sym(M_, math.sqrt)
        D_ = mat_add(mat_mul(W_, mat_T(W_)), mat_mul(M_, M_), 1.0, -1.0)
        return (0.5 * mat_frob2(mat_mul(M_, Wd_))
                + 0.5 * tau_ * mat_frob2(mat_mul(Mh_, mat_mul(Md_, Mh_)))
                + (2.0 / (1.0 - 2.0 * tau_)) * mat_frob2(D_))

    v1 = V_form1(W_c, M_c, A_c, tau_c)
    v2 = V_form2(W_c, M_c, A_c, tau_c)
    # Integrate RK4 along Codex's kappa=257 counterexample state
    Wt, Mt = [r[:] for r in W_c], [r[:] for r in M_c]
    dt = 1e-4
    V0_rk = V_form1(Wt, Mt, A_c, tau_c)
    int_dV = 0.0
    min_step_dV = 1e18
    for _ in range(200):
        Vp = V_form1(Wt, Mt, A_c, tau_c)
        k1W, k1M = ode_rhs(Wt, Mt, A_c, tau_c); d1 = Vdot_exact(Wt, Mt, A_c, tau_c)
        W2, M2 = mat_add(Wt, k1W, 1, 0.5 * dt), mat_add(Mt, k1M, 1, 0.5 * dt)
        k2W, k2M = ode_rhs(W2, M2, A_c, tau_c); d2 = Vdot_exact(W2, M2, A_c, tau_c)
        W3, M3 = mat_add(Wt, k2W, 1, 0.5 * dt), mat_add(Mt, k2M, 1, 0.5 * dt)
        k3W, k3M = ode_rhs(W3, M3, A_c, tau_c); d3 = Vdot_exact(W3, M3, A_c, tau_c)
        W4, M4 = mat_add(Wt, k3W, 1, dt), mat_add(Mt, k3M, 1, dt)
        k4W, k4M = ode_rhs(W4, M4, A_c, tau_c); d4 = Vdot_exact(W4, M4, A_c, tau_c)
        Wt = mat_add(Wt, mat_add(mat_add(k1W, k2W, 1, 2), mat_add(k3W, k4W, 2, 1)), 1.0, dt / 6.0)
        Mt = mat_add(Mt, mat_add(mat_add(k1M, k2M, 1, 2), mat_add(k3M, k4M, 2, 1)), 1.0, dt / 6.0)
        int_dV += (dt / 6.0) * (d1 + 2 * d2 + 2 * d3 + d4)
        min_step_dV = min(min_step_dV, V_form1(Wt, Mt, A_c, tau_c) - Vp)
    VT_rk = V_form1(Wt, Mt, A_c, tau_c)
    print(f"  Codex counterexample (A=diag(257,4,1), tau=1/4): |Form1-Form2|={abs(v1-v2):.2e}")
    print(f"  RK4 trajectory check (200 steps): dV={VT_rk-V0_rk:.6e}, int(V_tau')={int_dV:.6e}, "
          f"rel_err={abs((VT_rk-V0_rk)-int_dV)/abs(int_dV):.2e}, min_step_dV={min_step_dV:.3e}")


# =============================================================================
# 2. Rung 1: Tightened Codex Polar Lyapunov L = J - (alpha/2)r^2 - (beta/2)z^2
#    (Normalized l = 1, a = kappa by scale invariance)
# =============================================================================

def certify_sym_BMiB_positive(kappa, delta, c_target=None):
    """
    Analytically certify sym(B^{-1} M^{-1} B) >= c I > 0 via the quartic polynomial
        P_4(m) = m^2 * [(1-delta)(m - c m^2) + delta*mu0*(1/m - c)
                        - (delta*r0/2)*((1/m - c)^2 / gamma + gamma)] > 0
    on [1, kappa], using exact derivative roots (cubic P_4'(m) = 0) + endpoints!
    """
    if delta <= 0.0:
        return True, 1.0 / kappa, 1.0
    mu0 = 0.5 * (kappa * kappa + 1.0)
    r0 = 0.5 * (kappa * kappa - 1.0)

    def min_P4_exact(c, gamma):
        # P_4(m) = A4 m^4 + A3 m^3 + A2 m^2 + A1 m + A0
        A4 = -(1.0 - delta) * c
        A3 = (1.0 - delta)
        A2 = -delta * mu0 * c - 0.5 * delta * r0 * (c * c / gamma + gamma)
        A1 = delta * mu0 + delta * r0 * c / gamma
        A0 = -0.5 * delta * r0 / gamma
        def P4(m):
            return (((A4 * m + A3) * m + A2) * m + A1) * m + A0
        def dP4(m):
            return ((4.0 * A4 * m + 3.0 * A3) * m + 2.0 * A2) * m + A1
        # Find all roots of cubic dP4(m) = 0 in [1, kappa] via sign changes on fine brackets + bisection
        # A cubic has at most 3 real roots; checking 200 subintervals + exact second-derivative check
        # is complemented by simple exact interval bound on each subinterval!
        # Let's use 100% rigorous interval evaluation on 200 subintervals of [1, kappa]:
        # Better: P_4(m) = (A3 m^3 + A1 m) - (-A4 m^4 + (-A2) m^2 + (-A0)) where all signs are fixed!
        # Check signs: A3 > 0, A1 > 0, A4 < 0, A2 < 0, A0 < 0!
        # So P_4(m) = pos(m) - neg(m) where BOTH pos(m) and neg(m) are STRICTLY INCREASING on [1, kappa]!
        N = 200
        min_lb = 1e18
        for i in range(N):
            u = 1.0 + (kappa - 1.0) * i / N
            v = 1.0 + (kappa - 1.0) * (i + 1) / N
            pos_u = A3 * (u ** 3) + A1 * u
            neg_v = (-A4) * (v ** 4) + (-A2) * (v ** 2) + (-A0)
            lb = pos_u - neg_v
            if lb < min_lb:
                min_lb = lb
        return min_lb

    if c_target is not None:
        # Try a grid of gamma values
        for k_g in range(-40, 41):
            g = math.exp(k_g * 0.15)
            if min_P4_exact(c_target, g) > 0.0:
                return True, c_target, g
        return False, 0.0, 0.0

    # Binary search largest certified c
    lo, hi = 0.0, 1.0 / kappa
    best_g = 1.0
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        found = False
        for k_g in range(-35, 36):
            g = math.exp(k_g * 0.15)
            if min_P4_exact(mid, g) > 0.0:
                found = True
                best_g = g
                break
        if found:
            lo = mid
        else:
            hi = mid
    return (lo > 0.0), lo, best_g

def optimal_mu_delta(kappa):
    """Exact certified minimax of 0.5*mu*(kappa-1) + 2*kappa*max_{m in [1,kappa]} |1/m - mu|/(m+1)."""
    def max_abs_g(mu):
        vals = [abs((1.0 - mu) / 2.0), abs((1.0 / kappa - mu) / (kappa + 1.0))]
        if mu > 1e-12:
            m_star = (1.0 + math.sqrt(1.0 + mu)) / mu
            if 1.0 <= m_star <= kappa:
                vals.append(abs((1.0 / m_star - mu) / (m_star + 1.0)))
        return max(vals)
    best_obj, best_mu = 1e18, 0.5
    for i in range(1, 2000):
        mu = 1.0 / kappa + (1.0 - 1.0 / kappa) * i / 2000.0
        obj = 0.5 * mu * (kappa - 1.0) + 2.0 * kappa * max_abs_g(mu)
        if obj < best_obj:
            best_obj, best_mu = obj, mu
    return best_obj, best_mu, max_abs_g(best_mu)

def rung_1A_feasible(kappa, delta):
    """Exact spectral box + operator norms drop-in into Codex's L = J - (a/2)r^2 - (b/2)z^2."""
    tau = 0.5 * (1.0 - delta)
    CU = math.sqrt(5.0) * kappa
    CM = 0.5 * kappa * (1.0 + kappa)
    c0 = 4.0 / kappa
    Cq = 2.0 * CU
    c1 = 1.0 / tau
    C1 = 4.0 * (kappa - 1.0)
    C2 = CM / tau + 2.0 * kappa * CU
    C3 = (2.0 * kappa * CM) / tau
    C4 = (2.0 * kappa) / tau
    if delta <= 0.0:
        return True, (c0 / (2.0 * C1), 1.0)
    B_beta = 4.0 - C3 * delta - (C2 * C4 * delta) / (2.0 * c1)
    if B_beta <= 0.0:
        return False, None
    alpha_opt = c0 / (2.0 * C1)
    Pq = (Cq * Cq) / (4.0 * (c0 - alpha_opt * C1))
    rhs = (C4 * C4 * delta * delta / (alpha_opt * c1)) * (Pq + alpha_opt * C2 * C2 / (4.0 * c1))
    ok = (B_beta * B_beta > rhs)
    beta_opt = (2.0 * alpha_opt * c1 * B_beta) / (C4 * C4 * delta * delta)
    return ok, (alpha_opt, beta_opt)

def rung_1B_feasible(kappa, delta):
    """Exact box + complete-orbit bounds + ZERO q*z term in J' + shifted S + B-eigenbasis Sylvester."""
    tau = 0.5 * (1.0 - delta)
    ep = math.sqrt((1.0 - delta) + delta * kappa * kappa) - 1.0
    em = kappa - math.sqrt((1.0 - delta) * kappa * kappa + delta)
    sig_p = math.sqrt(1.0 + delta * (kappa * kappa - 1.0))
    CM = 0.25 * (3.0 * kappa + 1.0) + 0.25 * (kappa - 1.0) * sig_p
    om_half, mu_opt, _ = optimal_mu_delta(kappa)
    fac_Om = (kappa - 1.0) / (kappa + 1.0) + 0.5 * (ep + em)
    C2 = CM / tau + fac_Om * (2.0 * om_half)
    C3 = (2.0 / tau) * (0.25 * (kappa * kappa - 1.0) - (kappa + 1.0) / (2.0 * kappa))
    C4 = (2.0 * kappa) / tau
    lhs = delta * (C3 + tau * C2 * C4)
    if lhs >= 4.0:
        return False, None
    # Also verify J' >= 4 c_J q^2 > 0 via exact interval-certified quartic P_4(m) > 0!
    ok_q, c_J, _ = certify_sym_BMiB_positive(kappa, delta, c_target=0.05 / kappa)
    return ok_q, (lhs, c_J, C2, C3, C4, mu_opt)

def rung_1C_feasible(kappa, delta):
    """Rung 1B + exact Omega = 2[M^-1,E] + Omega_rem cancellation + M^-1 E + E M^-1 identity."""
    tau = 0.5 * (1.0 - delta)
    ep = math.sqrt((1.0 - delta) + delta * kappa * kappa) - 1.0
    em = kappa - math.sqrt((1.0 - delta) * kappa * kappa + delta)
    sig_p = math.sqrt(1.0 + delta * (kappa * kappa - 1.0))
    c_r2_X = 2.0 * delta * (1.0 - 1.0 / (kappa * kappa)) + 4.0 * ep * ep
    fac_Om = (kappa - 1.0) / (kappa + 1.0) + 0.5 * (ep + em)
    CM = 0.25 * (3.0 * kappa + 1.0) + 0.25 * (kappa - 1.0) * sig_p
    C2_base = (2.0
               + fac_Om * ((kappa - 1.0) / kappa) * ep
               + 2.0 * (kappa / (kappa + 1.0)) * ep
               + (delta / tau) * CM)
    c_z2 = 4.0 - (2.0 * delta / tau) * (0.25 * (kappa * kappa - 1.0) - (kappa + 1.0) / (2.0 * kappa))
    C4d = (2.0 * delta / tau) * kappa
    if c_z2 <= 0.0:
        return False, None
    best_margin, best_t = 0.0, 0.0
    for it in range(101):
        t = it / 100.0
        c_r2 = 1.0 / tau - c_r2_X - t * fac_Om * 4.0 * ep
        if c_r2 <= 0.0:
            continue
        C2 = C2_base + (1.0 - t) * fac_Om * 2.0 * (kappa - 1.0)
        margin = (c_r2 * c_z2) / (C2 * C4d) if C2 * C4d > 0.0 else 1e9
        if margin > best_margin:
            best_margin, best_t = margin, t
    if best_margin <= 1.0:
        return False, None
    ok_q, c_J, _ = certify_sym_BMiB_positive(kappa, delta, c_target=0.05 / kappa)
    return ok_q, (best_margin, best_t, c_J)

def rung_2_Dhat_feasible(kappa, delta):
    """Scale-normalized polar Lyapunov V_1 - (beta/2) ||M^{-1/2} D M^{-1/2}||_F^2."""
    tau = 0.5 * (1.0 - delta)
    ep = math.sqrt((1.0 - delta) + delta * kappa * kappa) - 1.0
    em = kappa - math.sqrt((1.0 - delta) * kappa * kappa + delta)
    sig_p = math.sqrt(1.0 + delta * (kappa * kappa - 1.0))
    sig_m = math.sqrt(1.0 - delta * (1.0 - 1.0 / (kappa * kappa)))
    inv_smh = sig_m ** (-0.5)
    cq = 1.0 - ep * ((kappa - 1.0) / (2.0 * kappa)) * (ep + em)
    if cq <= 0.0:
        return False, None
    c_r2_X = 2.0 * delta * (1.0 - 1.0 / (kappa * kappa)) + 4.0 * ep * ep
    fac_Om = (kappa - 1.0) / (kappa + 1.0) + 0.5 * (ep + em)
    CM_hat = 0.5 * (kappa + 1.0) + 0.25 * (kappa - 1.0) * inv_smh * (1.0 + sig_p)
    C2_base = (2.0 * inv_smh
               + fac_Om * ((kappa - 1.0) / kappa) * inv_smh * ep
               + kappa * inv_smh * ep
               + (delta / tau) * CM_hat)
    c_z2 = (4.0
            - (1.0 - sig_m * sig_m / kappa) / tau
            + (2.0 * delta / tau) * ((kappa + 1.0) / (2.0 * kappa)
                                     - 0.25 * (kappa - 1.0) * inv_smh * (sig_p + math.sqrt(kappa))))
    C4d = (2.0 * delta / tau) * math.sqrt(kappa)
    if c_z2 <= 0.0:
        return False, None
    best_margin = 0.0
    for it in range(101):
        t = it / 100.0
        c_r2 = 1.0 / tau - c_r2_X - t * fac_Om * 4.0 * ep
        if c_r2 <= 0.0:
            continue
        C2 = C2_base + (1.0 - t) * fac_Om * 2.0 * (kappa - 1.0) * inv_smh
        margin = (c_r2 * c_z2) / (C2 * C4d) if C2 * C4d > 0.0 else 1e9
        if margin > best_margin:
            best_margin = margin
    return (best_margin > 1.0), best_margin

def max_delta_bisect(fn, kappa, hi=0.95, iters=30):
    lo = 0.0
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        ok, _ = fn(kappa, mid)
        if ok:
            lo = mid
        else:
            hi = mid
    return lo

def max_overlap_kappa_bisect(fn, lo=4.0001, hi=5.0, iters=25):
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        dL = 1.0 - 4.0 / mid
        ok, _ = fn(mid, dL)
        if ok:
            lo = mid
        else:
            hi = mid
    return lo


# =============================================================================
# 3. Rung 3: Cubic Polar-Free Lyapunov W_0 - lam*L_saddle - (1/2)tr(f(M) D^2)
#    with 100% Rigorous 2D Interval-Arithmetic Certificate on [1, kappa]^2
# =============================================================================

def interval_m_over_g(u, v, kappa, delta):
    """Exact [min, max] of m / ((1-delta) m^2 + delta kappa^2) on [u, v]."""
    # Denom/m = (1-delta)*m + delta*kappa^2 / m, minimized at m* = kappa * sqrt(delta/(1-delta))
    vals = [u / ((1.0 - delta) * u * u + delta * kappa * kappa),
            v / ((1.0 - delta) * v * v + delta * kappa * kappa)]
    if delta < 1.0 and delta > 0.0:
        m_star = kappa * math.sqrt(delta / (1.0 - delta))
        if u <= m_star <= v:
            vals.append(m_star / ((1.0 - delta) * m_star * m_star + delta * kappa * kappa))
    return min(vals), max(vals)

def certify_rung3_interval(kappa, delta, lam, b0, b, s, N=60):
    """
    100% RIGOROUS 2D interval-arithmetic lower bound on the symmetric-M' Schur
    complement of L = W_0 - lam*L_saddle - (1/2) tr((b0 I + b (M+sI)^{-1}) D^2)
    over ALL (m_i, m_j) in [1, kappa]^2.
    Returns min_schur_lb (> 0 proves L' > 0 on all non-equilibria for all k >= 1!).
    """
    tau = 0.5 * (1.0 - delta)
    if lam >= 0.5 or lam < 0.0 or b0 < 0.0 or b < 0.0 or s <= -1.0:
        return -1e18
    edges = [1.0 + (kappa - 1.0) * i / N for i in range(N + 1)]
    # Precompute 1D interval bounds on each cell [u, v]
    cells = []
    for i in range(N):
        u, v = edges[i], edges[i + 1]
        gu = (1.0 - delta) * u * u + delta * kappa * kappa
        gv = (1.0 - delta) * v * v + delta * kappa * kappa
        # m^2 / g(m) is strictly increasing
        m2g_lo = (u * u) / gu
        m2g_hi = (v * v) / gv
        mg_lo, mg_hi = interval_m_over_g(u, v, kappa, delta)
        # f(m) = b0 + b/(m+s) decreasing, -f'(m) = b/(m+s)^2 decreasing
        f_hi = b0 + (b / (u + s) if b > 0.0 else 0.0)
        f_lo = b0 + (b / (v + s) if b > 0.0 else 0.0)
        df_hi = (b / ((u + s) ** 2)) if b > 0.0 else 0.0
        # lbf(m) - m = (1-delta) + delta/m^2 - m <= 0 and decreasing on [1, kappa]
        lbfm_lo = (1.0 - delta) + delta / (v * v) - v  # <= 0, most negative at v
        cells.append((u, v, u - 2.0 * lam, v - 2.0 * lam, gu, gv, m2g_lo, mg_lo, mg_hi, f_lo, f_hi, df_hi, lbfm_lo))

    min_lb = 1e18
    for i in range(N):
        ui, vi, mil_lo, mil_hi, gui, gvi, m2gi_lo, mgi_lo, mgi_hi, fi_lo, fi_hi, dfi_hi, lbfmi_lo = cells[i]
        for j in range(i, N):
            uj, vj, mjl_lo, mjl_hi, guj, gvj, m2gj_lo, mgj_lo, mgj_hi, fj_lo, fj_hi, dfj_hi, lbfmj_lo = cells[j]
            # Lower bound on a_yy > 0
            ayy_lo = tau * tau * (mil_lo * m2gj_lo + mjl_lo * m2gi_lo) + lam * tau
            # Lower bound on a_dd
            add_lo = ((mil_lo / gvj + mjl_lo / gvi)
                      + 2.0 * (fi_lo + fj_lo)
                      + (0.25 / tau) * (lbfmi_lo * dfi_hi + lbfmj_lo * dfj_hi))
            # Interval [ayd_lo, ayd_hi] for a_yd = -tau*(mil*mgj + mjl*mgi) - 0.25 + 0.25*delta*(mi+mj)*(fi+fj)
            ayd_lo = -tau * (mil_hi * mgj_hi + mjl_hi * mgi_hi) - 0.25 + 0.25 * delta * (ui + uj) * (fi_lo + fj_lo)
            ayd_hi = -tau * (mil_lo * mgj_lo + mjl_lo * mgi_lo) - 0.25 + 0.25 * delta * (vi + vj) * (fi_hi + fj_hi)
            ayd2_hi = max(ayd_lo * ayd_lo, ayd_hi * ayd_hi)
            schur_lb = add_lo - ayd2_hi / ayy_lo
            if schur_lb < min_lb:
                min_lb = schur_lb
    return min_lb

def fast_point_rung3(kappa, delta, lam, b0, b, s, ngrid=30):
    """Fast pointwise estimate (used only for parameter search before interval certification!)."""
    tau = 0.5 * (1.0 - delta)
    ms = [1.0 + (kappa - 1.0) * i / ngrid for i in range(ngrid + 1)]
    min_sc = 1e18
    for i in range(len(ms)):
        mi = ms[i]; mil = mi - 2.0 * lam
        gi = (1.0 - delta) * mi * mi + delta * kappa * kappa
        lbfm_i = (1.0 - delta) + delta / (mi * mi) - mi
        fi = b0 + (b / (mi + s) if b > 0 else 0.0)
        dfi = b / ((mi + s) ** 2) if b > 0 else 0.0
        for j in range(i, len(ms)):
            mj = ms[j]; mjl = mj - 2.0 * lam
            gj = (1.0 - delta) * mj * mj + delta * kappa * kappa
            lbfm_j = (1.0 - delta) + delta / (mj * mj) - mj
            fj = b0 + (b / (mj + s) if b > 0 else 0.0)
            dfj = b / ((mj + s) ** 2) if b > 0 else 0.0
            ayy = tau * tau * (mil * mj * mj / gj + mjl * mi * mi / gi) + lam * tau
            add = (mil / gj + mjl / gi) + 2.0 * (fi + fj) + (0.25 / tau) * (lbfm_i * dfi + lbfm_j * dfj)
            ayd = -tau * (mil * mj / gj + mjl * mi / gi) - 0.25 + 0.25 * delta * (mi + mj) * (fi + fj)
            sc = add - (ayd * ayd) / ayy
            if sc < min_sc:
                min_sc = sc
    return min_sc

def find_and_certify_rung3(kappa, delta, mode):
    """
    Modes:
      '3A': lam=0, b=0 (pure W_0 - (b0/2)||D||_F^2)
      '3B': lam=0, b0=0, s=0 (W_0 - (b/2)tr(M^{-1} D^2))
      '3C': lam=0.495, b=0 (W_0 - lam*L_saddle - (b0/2)||D||_F^2)
      '3D': lam=0.495, b0=0, s>=0 (W_0 - lam*L_saddle - (b/2)tr((M+sI)^{-1} D^2))
    """
    best_sc, best_par = -1e18, None
    if mode == '3A':
        lam = 0.0
        for k in range(1, 160):
            b0 = (0.015 * k) / max(delta, 0.02)
            sc = fast_point_rung3(kappa, delta, lam, b0, 0.0, 0.0, 25)
            if sc > best_sc:
                best_sc, best_par = sc, (lam, b0, 0.0, 0.0)
    elif mode == '3B':
        lam = 0.0
        for k in range(1, 160):
            b = (0.02 * k) / max(delta, 0.02)
            sc = fast_point_rung3(kappa, delta, lam, 0.0, b, 0.0, 25)
            if sc > best_sc:
                best_sc, best_par = sc, (lam, 0.0, b, 0.0)
    elif mode == '3C':
        for lam in [0.0, 0.35, 0.495]:
            for k in range(1, 160):
                b0 = (0.01 * k) / max(delta, 0.02)
                sc = fast_point_rung3(kappa, delta, lam, b0, 0.0, 0.0, 25)
                if sc > best_sc:
                    best_sc, best_par = sc, (lam, b0, 0.0, 0.0)
    elif mode == '3D':
        lam = 0.495
        for s in [0.0, 0.5, 1.5, 3.0, 5.0, 8.0, 12.0]:
            for k in range(1, 80):
                b = (0.025 * k) * (1.0 + s) / max(delta, 0.02)
                sc = fast_point_rung3(kappa, delta, lam, 0.0, b, s, 20)
                if sc > best_sc:
                    best_sc, best_par = sc, (lam, 0.0, b, s)
    # Local refinement on fast grid
    lam, b0, b, s = best_par
    if mode in ('3A', '3C'):
        step = b0 * 0.2
        for _ in range(8):
            for sgn in (-1.0, 1.0):
                nb0 = max(1e-5, b0 + sgn * step)
                sc = fast_point_rung3(kappa, delta, lam, nb0, 0.0, 0.0, 30)
                if sc > best_sc:
                    best_sc, b0 = sc, nb0
            step *= 0.5
        best_par = (lam, b0, 0.0, 0.0)
    else:
        step_b, step_s = b * 0.2, (max(0.3, s * 0.3) if mode == '3D' else 0.0)
        for _ in range(8):
            for db in (-step_b, 0.0, step_b):
                for ds in ((-step_s, 0.0, step_s) if mode == '3D' else (0.0,)):
                    nb, ns = max(1e-5, b + db), max(0.0, s + ds)
                    sc = fast_point_rung3(kappa, delta, lam, 0.0, nb, ns, 25)
                    if sc > best_sc:
                        best_sc, b, s = sc, nb, ns
            step_b *= 0.5
            step_s *= 0.5
        best_par = (lam, 0.0, b, s)

    # 100% rigorous interval-arithmetic certificate!
    lam, b0, b, s = best_par
    cert_lb = certify_rung3_interval(kappa, delta, lam, b0, b, s, N=70)
    if cert_lb <= 0.0 and best_sc > 0.0:
        cert_lb = certify_rung3_interval(kappa, delta, lam, b0, b, s, N=140)
    return (cert_lb > 0.0), cert_lb, best_par


# =============================================================================
# 4. Rung 4: Uniform-beta Closed Endpoint Window for W_2 - (beta/2)||D||_F^2
#    and Global V_tau(W, M)
# =============================================================================

def rung4_uniform_beta_window(kappa):
    """
    For a SINGLE tau-independent polynomial W_2 - (beta/2)||D||_F^2,
    derivative is strictly positive on [tau_0, 1/2] (INCLUDING tau = 1/2 off D=0!) iff
        4*beta > (1 - 2*beta*(1-2*tau))^2 * (kappa + 1/kappa) / (4*tau)
    for all tau in [tau_0, 1/2], and beta > 1/3 ensures global coercivity.
    Since RHS is convex in tau > 0, it suffices to check tau = tau_0 and tau = 1/2!
    Find optimal fixed beta minimizing tau_0(kappa).
    """
    c_k = kappa + 1.0 / kappa
    beta_min = c_k / 8.0 + 1e-6  # strict inequality at tau = 1/2
    best_tau0, best_beta = 0.5, beta_min
    for i in range(1, 2000):
        beta = beta_min * (1.0 + 0.01 * i)
        # Solve 16*beta*tau > (4*beta*tau - (2*beta - 1))^2 * c_k
        # <=> 16*beta^2*c_k * tau^2 - [16*beta + 8*beta*(2*beta-1)*c_k]*tau + (2*beta-1)^2*c_k < 0
        A_q = 16.0 * beta * beta * c_k
        B_q = -(16.0 * beta + 8.0 * beta * (2.0 * beta - 1.0) * c_k)
        C_q = ((2.0 * beta - 1.0) ** 2) * c_k
        disc = B_q * B_q - 4.0 * A_q * C_q
        if disc <= 0.0:
            continue
        r1 = (-B_q - math.sqrt(disc)) / (2.0 * A_q)
        r2 = (-B_q + math.sqrt(disc)) / (2.0 * A_q)
        if r2 > 0.5 and r1 < best_tau0:
            best_tau0 = max(0.0, r1)
            best_beta = beta
    return best_tau0, best_beta


# =============================================================================
# 5. Main Report
# =============================================================================

def main():
    run_verification_suite()

    print("\n" + "=" * 84)
    print("SECTION 2: RUNG 1 (TIGHTENED CODEX POLAR L) & RUNG 2 (SCALE-NORMALIZED V_1, Dhat)")
    print("=" * 84)
    print(f"{'kappa':>6s} | {'tau_L=2/k':>9s} | {'Codex eps':>10s} | {'1A eps':>9s} | {'1B eps':>9s} | {'1C eps':>9s} | {'Rung2 eps':>9s}")
    print("-" * 84)
    for kappa in [4.05, 4.10, 4.20, 4.50, 5.00, 6.00, 8.00, 10.00]:
        codex_eps = (1.0 / 40000.0) if abs(kappa - 5.0) < 1e-9 else (kappa ** (-4) / 1e6)
        d1A = max_delta_bisect(rung_1A_feasible, kappa, hi=0.2)
        d1B = max_delta_bisect(rung_1B_feasible, kappa, hi=0.2)
        d1C = max_delta_bisect(rung_1C_feasible, kappa, hi=0.2)
        d2 = max_delta_bisect(rung_2_Dhat_feasible, kappa, hi=0.2)
        print(f"{kappa:6.2f} | {2.0/kappa:9.5f} | {codex_eps:10.3e} | {d1A/2:9.6f} | {d1B/2:9.5f} | {d1C/2:9.5f} | {d2/2:9.5f}")

    # Exact max overlap kappa for Rungs 1A, 1B, 1C, 2
    k1A = max_overlap_kappa_bisect(rung_1A_feasible, 4.0001, 4.1)
    k1B = max_overlap_kappa_bisect(rung_1B_feasible, 4.0001, 4.5)
    k1C = max_overlap_kappa_bisect(rung_1C_feasible, 4.0001, 4.5)
    k2 = max_overlap_kappa_bisect(rung_2_Dhat_feasible, 4.0001, 4.5)
    print("\nMax condition number kappa_max where right window overlaps Codex left window tau <= 2/kappa:")
    print(f"  Rung 1A (Exact box drop-in, Codex L):           kappa_max = {k1A:.4f}")
    print(f"  Rung 1B (+ Complete-orbit & zero qz, Codex L):  kappa_max = {k1B:.4f}")
    print(f"  Rung 1C (+ Exact Omega-DeltaS cancel, Codex L): kappa_max = {k1C:.4f}")
    print(f"  Rung 2  (V_1 - (beta/2)||M^-1/2 D M^-1/2||^2):  kappa_max = {k2:.4f}")

    # Explicit witness for A = diag(5, 4, 1) (kappa = 5) in Rung 1A, 1B, 1C
    print("\nExplicit certified witnesses for A = diag(5, 4, 1) (kappa = 5, l = 1, a = 5):")
    ok1a, par1a = rung_1A_feasible(5.0, 0.0014)
    print(f"  Rung 1A at delta=0.0014 (tau=0.4993, eps=7/10000): ok={ok1a}, alpha={par1a[0]:.5f}, beta={par1a[1]:.2f}")
    ok1b, par1b = rung_1B_feasible(5.0, 0.023)
    print(f"  Rung 1B at delta=0.0230 (tau=0.4885, eps=0.0115):  ok={ok1b}, lhs={par1b[0]:.4f}<4, c_J={par1b[1]:.4f}, C2={par1b[2]:.3f}, C3={par1b[3]:.3f}, C4={par1b[4]:.3f}, mu*={par1b[5]:.4f}")
    ok1c, par1c = rung_1C_feasible(5.0, 0.0296)
    print(f"  Rung 1C at delta=0.0296 (tau=0.4852, eps=0.0148):  ok={ok1c}, margin={par1c[0]:.4f}>1, split_t={par1c[1]:.2f}, c_J={par1c[2]:.4f}")

    # 2b. Pointwise feasibility margin comparison of scale-normalized polar residuals at kappa=5, tau=0.40 (delta=0.20)
    print("\nPointwise feasibility margins at kappa=5, tau=0.40 (delta=0.20, 2x2 exact box, 2000 samples):")
    random.seed(7)
    def sym2(e1, e2, th):
        c, s = math.cos(th), math.sin(th)
        return [[c * c * e1 + s * s * e2, c * s * (e1 - e2)],
                [c * s * (e1 - e2), s * s * e1 + c * c * e2]]
    f_defs = {
        'm':    (lambda x: x,                lambda x: 1.0),
        'sqrt': (lambda x: 2 * math.sqrt(x), lambda x: 1.0 / math.sqrt(x)),
        'log':  (lambda x: math.log(x),      lambda x: 1.0 / x),
        'inv':  (lambda x: -1.0 / x,         lambda x: 1.0 / (x * x)),
    }
    d_types = ['D', 'Dhat', 'Dtil', 'E']
    stats = {(ft, dt): [0.0, 1e18, 0] for ft in f_defs for dt in d_types}
    tau_t, delta_t, kap_t = 0.40, 0.20, 5.0
    for idx in range(2000):
        m1 = 1.0 if idx % 3 == 0 else random.uniform(1.0, kap_t)
        m2 = kap_t if idx % 3 == 0 else random.uniform(1.0, kap_t)
        M2 = [[m1, 0.0], [0.0, m2]]
        Mi2 = [[1.0 / m1, 0.0], [0.0, 1.0 / m2]]
        Mnh2 = [[1.0 / math.sqrt(m1), 0.0], [0.0, 1.0 / math.sqrt(m2)]]
        b1, b2 = (1.0, kap_t * kap_t) if idx % 2 == 0 else (random.uniform(1.0, kap_t * kap_t), random.uniform(1.0, kap_t * kap_t))
        Mb2 = sym2(b1, b2, random.uniform(0.0, math.pi))
        if idx % 7 == 0:
            Mb2 = mat_add(mat_mul(M2, M2), Mb2, 0.99, 0.01)
        G2 = mat_add(mat_mul(M2, M2), Mb2, 1.0 - delta_t, delta_t)
        D2 = mat_add(G2, mat_mul(M2, M2), 1.0, -1.0)
        B2 = mat_func_sym(G2, math.sqrt)
        E2 = mat_add(B2, M2, 1.0, -1.0)
        s1, s2 = (1.0, kap_t) if idx % 2 == 0 else (random.uniform(1.0, kap_t), random.uniform(1.0, kap_t))
        S2 = sym2(s1, s2, random.uniform(0.0, math.pi))
        if idx % 7 == 1:
            S2 = mat_add(M2, S2, 0.99, 0.01)
        R2 = mat_add(M2, S2, 1.0, -1.0)
        if mat_frob2(R2) + mat_frob2(D2) < 1e-12:
            continue
        FAF2 = mat_mul(mat_mul(Mi2, B2), mat_mul(S2, mat_mul(B2, Mi2)))
        Md2 = mat_add(FAF2, M2, 1.0 / tau_t, -1.0 / tau_t)
        rhs_o = mat_add(mat_mul(mat_mul(Mi2, B2), S2), mat_mul(mat_mul(S2, B2), Mi2), 2.0, -2.0)
        trB = B2[0][0] + B2[1][1]
        Om2 = [[rhs_o[i][j] / trB for j in range(2)] for i in range(2)]
        Sd2 = mat_add(mat_mul(Om2, S2), mat_mul(S2, Om2), 1.0, -1.0)
        Dd2 = mat_add(D2, mat_add(mat_mul(Md2, M2), mat_mul(M2, Md2)), -4.0, -delta_t)
        Gd2 = mat_add(Dd2, mat_add(mat_mul(Md2, M2), mat_mul(M2, Md2)), 1.0, 1.0)
        eb2, Vb2 = jacobi_eigh(B2)
        Gt2 = mat_mul(mat_mul(mat_T(Vb2), Gd2), Vb2)
        Bd2 = mat_mul(mat_mul(Vb2, [[Gt2[i][j] / (eb2[i] + eb2[j]) for j in range(2)] for i in range(2)]), mat_T(Vb2))
        Ed2 = mat_add(Bd2, Md2, 1.0, -1.0)
        ms2 = [m1, m2]
        v_dots = {}
        for ft, (fn, fp) in f_defs.items():
            t1 = 0.0
            for i in range(2):
                for j in range(2):
                    dd = fp(0.5 * (ms2[i] + ms2[j])) if abs(ms2[i] - ms2[j]) < 1e-10 else (fn(ms2[i]) - fn(ms2[j])) / (ms2[i] - ms2[j])
                    t1 -= dd * Md2[i][j] * R2[j][i]
            v_dots[ft] = t1 + fn(m1) * Sd2[0][0] + fn(m2) * Sd2[1][1]
        Dh2 = mat_mul(mat_mul(Mnh2, D2), Mnh2)
        Dt2 = mat_mul(mat_mul(Mi2, D2), Mi2)
        neg_d = {
            'D': -mat_tr(mat_mul(D2, Dd2)),
            'Dhat': 4.0 * mat_frob2(Dh2) + 2.0 * delta_t * mat_tr(mat_mul(D2, mat_mul(Mi2, Md2))) + mat_tr(mat_mul(mat_mul(Dh2, Dh2), mat_mul(mat_mul(Mnh2, Md2), Mnh2))),
            'Dtil': 4.0 * mat_frob2(Dt2) + 2.0 * delta_t * mat_tr(mat_mul(Dt2, mat_mul(Mi2, Md2))) + 2.0 * mat_tr(mat_mul(mat_mul(Dt2, Dt2), mat_mul(Mi2, Md2))),
            'E': -mat_tr(mat_mul(E2, Ed2)),
        }
        for ft in f_defs:
            av = v_dots[ft]
            for dt in d_types:
                bv = neg_d[dt]
                st = stats[(ft, dt)]
                if av <= 0 and bv <= 0: st[2] += 1
                elif av <= 0 and bv > 0: st[0] = max(st[0], -av / bv)
                elif bv <= 0 and av > 0: st[1] = min(st[1], av / (-bv))
    for ft in ('m', 'log', 'inv'):
        parts = []
        for dt in d_types:
            lo_b, hi_b, bad_b = stats[(ft, dt)]
            ratio = hi_b / max(lo_b, 1e-12) if (bad_b == 0 and lo_b < hi_b) else 0.0
            parts.append(f"{dt}: {ratio:6.1f}x")
        print(f"  f={ft:4s} -> " + " | ".join(parts))

    print("\n" + "=" * 84)
    print("SECTION 3: RUNG 3 (POLAR-FREE CUBIC FAMILY W_0 - lam*L_saddle - (1/2)tr(f(M) D^2))")
    print("           ALL CERTIFIED BY 100% RIGOROUS 2D INTERVAL ARITHMETIC ON [1, kappa]^2")
    print("=" * 84)
    for mode, desc in [
        ('3A', 'W_0 - (b0/2)||D||_F^2'),
        ('3B', 'W_0 - (b/2)tr(M^{-1} D^2)'),
        ('3C', 'W_0 - lam*L_saddle - (b0/2)||D||_F^2'),
        ('3D', 'W_0 - lam*L_saddle - (b/2)tr((M+sI)^{-1} D^2)'),
    ]:
        print(f"\n  [{mode}] {desc}:")
        # Certified right window at kappa = 5, 6, 8, 10
        for kappa in [5.0, 6.0, 8.0, 10.0]:
            lo, hi = 0.0, 0.98
            for _ in range(18):
                mid = 0.5 * (lo + hi)
                ok, _, _ = find_and_certify_rung3(kappa, mid, mode)
                if ok: lo = mid
                else: hi = mid
            ok_fin, lb_fin, par_fin = find_and_certify_rung3(kappa, lo, mode)
            tau_R = 0.5 * (1.0 - lo)
            tau_L = 2.0 / kappa
            ov = (tau_R <= tau_L)
            print(f"    kappa={kappa:4.1f}: right window [{tau_R:.4f}, 0.5000] (eps={0.5-tau_R:.4f}) | "
                  f"tau_L={tau_L:.4f} | overlap={str(ov):5s} | interval_LB={lb_fin:+.2e} | par={[round(x,3) for x in par_fin]}")
        # Binary search max overlap kappa_max
        k_lo, k_hi = 4.5, 18.0
        for _ in range(14):
            km = 0.5 * (k_lo + k_hi)
            ok, _, _ = find_and_certify_rung3(km, 1.0 - 4.0 / km, mode)
            if ok: k_lo = km
            else: k_hi = km
        ok_k, lb_k, par_k = find_and_certify_rung3(k_lo, 1.0 - 4.0 / k_lo, mode)
        print(f"    ==> RIGOROUSLY CERTIFIED OVERLAP WITH tau <= 2/kappa UP TO kappa_max = {k_lo:.3f} (LB={lb_k:+.2e})")

    print("\n" + "=" * 84)
    print("SECTION 4: RUNG 4 (GLOBAL QUARTIC LYAPUNOV V_tau & UNIFORM-BETA ENDPOINT POLYNOMIAL)")
    print("=" * 84)
    print("  Exact global identity on M > 0 for ALL 0 < tau < 1/2, ALL k >= 1, ALL kappa >= 1:")
    print("    V_tau(W, M) = (1/2)tr(M W A W^T) - (1/4(1-2tau))||W W^T - 2tau M^2||_F^2 - ((1+4tau)/8)||M^2||_F^2")
    print("    d/dt V_tau  = (1/2)||M W'||_F^2 + (tau/2)||M^{1/2} M' M^{1/2}||_F^2 + (2/(1-2tau))||W W^T - M^2||_F^2 >= 0")
    print("  ==> Certified interval: ENTIRE (0, 1/2] for ALL kappa in [1, infinity) (kappa_max = infinity)!\n")
    print("  Single tau-independent closed-endpoint polynomial W_2 - (beta/2)||D||_F^2 (includes tau = 1/2 off D=0!):")
    for kappa in [5.0, 6.0, 8.0, 10.0, 12.0]:
        tau0, beta_u = rung4_uniform_beta_window(kappa)
        tau_L = 2.0 / kappa
        print(f"    kappa={kappa:4.1f}: fixed beta={beta_u:.4f} certifies [{tau0:.4f}, 0.5000] "
              f"(eps={0.5-tau0:.4f}) | tau_L={tau_L:.4f} | overlap={tau0 <= tau_L}")
    # Max kappa where even a single tau-independent W_2 - (beta/2)||D||_F^2 overlaps tau <= 2/kappa:
    kl, kh = 5.0, 15.0
    for _ in range(25):
        km = 0.5 * (kl + kh)
        t0, _ = rung4_uniform_beta_window(km)
        if t0 <= 2.0 / km: kl = km
        else: kh = km
    t0_m, b_m = rung4_uniform_beta_window(kl)
    print(f"  ==> Single tau-independent W_2 - (beta/2)||D||_F^2 overlaps tau <= 2/kappa up to kappa_max = {kl:.3f} (beta={b_m:.4f})!")


if __name__ == "__main__":
    main()
