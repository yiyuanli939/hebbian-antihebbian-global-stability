#!/usr/bin/env python3
"""
Pure-Python exploration of the Hebbian/anti-Hebbian PCA ODE:
  (1/2) dW/dt = M^{-1} W A - W
  tau   dM/dt = M^{-1} W A W^T M^{-1} - M

1. Verifies exact algebraic identities (including the new O(k)-invariant (Y, Z) system
   and the exact global Lyapunov function E(W, M) for degenerate top-k spectrum Lambda_1 = lam I_k).
2. Runs the n=3, k=2 eigengap (lambda_2 - lambda_3) convergence-time experiment across tau in (0, 0.5].
3. Tests Lyapunov / contraction candidates in (Y, Z) and (W, M) coordinates for k=2, n=2, 0 < tau < 0.5.
"""

import math
import random

# ---- Small matrix utilities (pure Python, zero dependencies) ----

def mat_mul(A, B):
    m, p, n = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(n)] for i in range(m)]

def mat_T(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]

def mat_add(A, B, a=1.0, b=1.0):
    return [[a * A[i][j] + b * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))

def mat_frob_sq(A):
    return sum(x * x for row in A for x in row)

def inv2(M):
    a, b = M[0][0], M[0][1]
    c, d = M[1][0], M[1][1]
    det = a * d - b * c
    if det <= 1e-15:
        raise ValueError(f"Singular/non-SPD 2x2 matrix det={det}")
    return [[d / det, -b / det], [-c / det, a / det]]

def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]

def eigvals_sym2(M):
    tr = M[0][0] + M[1][1]
    det = det2(M)
    disc = max(0.0, tr * tr - 4.0 * det)
    s = math.sqrt(disc)
    return 0.5 * (tr - s), 0.5 * (tr + s)

def diag_mat(vals):
    n = len(vals)
    return [[vals[i] if i == j else 0.0 for j in range(n)] for i in range(n)]

def rhs_WM(W, M, A, tau):
    Minv = inv2(M)
    MinvW = mat_mul(Minv, W)
    MinvWA = mat_mul(MinvW, A)
    dW = mat_add(MinvWA, W, 2.0, -2.0)
    FAF = mat_mul(MinvWA, mat_T(MinvW))
    dM = mat_add(FAF, M, 1.0 / tau, -1.0 / tau)
    return dW, dM

def rk4_step(W, M, A, tau, dt):
    k1W, k1M = rhs_WM(W, M, A, tau)
    k2W, k2M = rhs_WM(mat_add(W, k1W, 1.0, 0.5 * dt), mat_add(M, k1M, 1.0, 0.5 * dt), A, tau)
    k3W, k3M = rhs_WM(mat_add(W, k2W, 1.0, 0.5 * dt), mat_add(M, k2M, 1.0, 0.5 * dt), A, tau)
    k4W, k4M = rhs_WM(mat_add(W, k3W, 1.0, dt), mat_add(M, k3M, 1.0, dt), A, tau)
    Wn = [[W[i][j] + (dt / 6.0) * (k1W[i][j] + 2*k2W[i][j] + 2*k3W[i][j] + k4W[i][j])
           for j in range(len(W[0]))] for i in range(len(W))]
    Mn = [[M[i][j] + (dt / 6.0) * (k1M[i][j] + 2*k2M[i][j] + 2*k3M[i][j] + k4M[i][j])
           for j in range(len(M[0]))] for i in range(len(M))]
    # Symmetrize M to suppress floating-point drift
    s = 0.5 * (Mn[0][1] + Mn[1][0])
    Mn[0][1] = Mn[1][0] = s
    return Wn, Mn

def random_spd2(rng, min_ev=0.2, max_ev=5.0):
    theta = rng.uniform(0, math.pi)
    c, s = math.cos(theta), math.sin(theta)
    l1 = math.exp(rng.uniform(math.log(min_ev), math.log(max_ev)))
    l2 = math.exp(rng.uniform(math.log(min_ev), math.log(max_ev)))
    return [[l1*c*c + l2*s*s, (l1 - l2)*c*s], [(l1 - l2)*c*s, l1*s*s + l2*c*c]]

# ---- Test 1: Verify exact algebraic identities ----
def verify_identities():
    print("=== Test 1: Verify exact algebraic identities ===")
    rng = random.Random(42)
    max_err_Z = 0.0
    max_err_E_deg = 0.0
    for _ in range(50):
        tau = rng.uniform(0.05, 0.8)
        # General n=3, k=2 for dZ/dt identity
        A = diag_mat([rng.uniform(0.5, 5.0) for _ in range(3)])
        W = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(2)]
        M = random_spd2(rng)
        dW, dM = rhs_WM(W, M, A, tau)
        Minv = inv2(M)
        F = mat_mul(Minv, W)
        Y = mat_mul(mat_T(F), F)
        Z = mat_mul(mat_T(W), F)
        # Direct dZ/dt = dW^T M^-1 W + W^T M^-1 dW - W^T M^-1 dM M^-1 W
        dZ_direct = mat_add(
            mat_add(mat_mul(mat_T(dW), F), mat_mul(mat_T(F), dW)),
            mat_mul(mat_mul(mat_T(F), dM), F),
            1.0, -1.0
        )
        # Formula: 2(AY + YA) - (1/tau) Y A Y + (1/tau - 4) Z
        AY = mat_mul(A, Y)
        YA = mat_mul(Y, A)
        YAY = mat_mul(Y, AY)
        dZ_formula = mat_add(
            mat_add(mat_add(AY, YA, 2.0, 2.0), YAY, 1.0, -1.0 / tau),
            Z, 1.0, 1.0 / tau - 4.0
        )
        err = math.sqrt(mat_frob_sq(mat_add(dZ_direct, dZ_formula, 1.0, -1.0)))
        max_err_Z = max(max_err_Z, err)

        # Degenerate top-2 spectrum Lambda_1 = I_2, Lambda_2 = [lam3 < 1]
        lam3 = rng.uniform(0.05, 0.95)
        Adeg = diag_mat([1.0, 1.0, lam3])
        W1 = [[W[0][0], W[0][1]], [W[1][0], W[1][1]]]
        if abs(det2(W1)) < 0.05:
            continue
        dW, dM = rhs_WM(W, M, Adeg, tau)
        # Numerical derivative of E(W, M)
        eps = 1e-7
        def E_deg(Wm, Mm):
            W1m = [[Wm[0][0], Wm[0][1]], [Wm[1][0], Wm[1][1]]]
            M2 = mat_mul(Mm, Mm)
            M3 = mat_mul(M2, Mm)
            return (mat_tr(mat_mul(mat_mul(Wm, Adeg), mat_T(Wm)))
                    - math.log(det2(W1m) ** 2)
                    + 4.0 * tau * (mat_tr(M3) / 3.0 - mat_tr(M2) / 2.0 + 2.0 / 6.0))
        dE_num = (E_deg(mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps))
                  - E_deg(mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps))) / (2 * eps)
        # Analytic formula: 4 tr(M^-1 W_2 (lam3^2 - lam3) W_2^T) - 4 tr(M^3 - M^2 + M^-1 - I)
        w3 = [[W[0][2]], [W[1][2]]]
        term_w2 = 4.0 * (lam3 * lam3 - lam3) * mat_tr(mat_mul(mat_mul(Minv, w3), mat_T(w3)))
        m1, m2 = eigvals_sym2(M)
        term_m = -4.0 * ((m1**3 - m1**2 + 1.0/m1 - 1.0) + (m2**3 - m2**2 + 1.0/m2 - 1.0))
        dE_formula = term_w2 + term_m
        max_err_E_deg = max(max_err_E_deg, abs(dE_num - dE_formula))
        assert dE_formula <= 1e-12, f"dE_formula positive: {dE_formula}"
    print(f"  max |dZ_direct - dZ_formula|       = {max_err_Z:.3e}")
    print(f"  max |dE_deg_num - dE_deg_formula|  = {max_err_E_deg:.3e} (all <= 0 verified)")

# ---- Test 2: n=3, k=2 eigengap convergence-time experiment ----
def test_eigengap_n3_k2():
    print("\n=== Test 2: n=3, k=2 convergence time vs eigengap (lambda_2 - lambda_3) ===")
    W0 = [[0.7, 0.4, 0.8], [-0.3, 0.6, 0.7]]
    M0 = [[1.5, 0.3], [0.3, 0.8]]
    print(f"  {'tau':>6} {'gap':>8} {'T_conv':>10} {'final_W3_norm':>14} {'final_|FF^T-I|':>15}")
    for tau in [0.1, 0.25, 0.45, 0.5]:
        for gap in [0.5, 0.2, 0.1, 0.05]:
            A = diag_mat([2.0, 1.0, 1.0 - gap])
            W = [row[:] for row in W0]
            M = [row[:] for row in M0]
            dt = min(0.01, 0.15 * tau)
            t = 0.0
            t_conv = None
            max_t = min(200.0, 12.0 / gap)
            while t < max_t:
                W, M = rk4_step(W, M, A, tau, dt)
                t += dt
                w3_norm = math.hypot(W[0][2], W[1][2])
                if t_conv is None and w3_norm < 1e-3:
                    t_conv = t
            Minv = inv2(M)
            F = mat_mul(Minv, W)
            FFT = mat_mul(F, mat_T(F))
            err_ortho = math.sqrt(mat_frob_sq(mat_add(FFT, diag_mat([1.0, 1.0]), 1.0, -1.0)))
            w3_final = math.hypot(W[0][2], W[1][2])
            tc_str = f"{t_conv:.2f}" if t_conv is not None else f">{max_t:.0f}"
            print(f"  {tau:6.2f} {gap:8.3f} {tc_str:>10} {w3_final:14.3e} {err_ortho:15.3e}")

# ---- Test 3: Probe candidate Lyapunov functionals on k=2, n=2 ----
def test_lyapunov_k2_n2():
    print("\n=== Test 3: Testing new Lyapunov candidates on k=2, n=2 (0 < tau < 0.5) ===")
    # Candidate family motivated by (Y, Z) and generalized E(W, M):
    # At equilibrium in k=n=2: Y = I, Z = A, W A^-1 W^T = M, M = F A F^T.
    # Let's check exact signs of several clean scale-invariant / Bregman functionals
    # on BOTH random states and absorbing-set states (W W^T >= 2 tau M^2)!
    rng = random.Random(123)
    candidates = {}

    def eval_candidates(W, M, A, tau):
        Minv = inv2(M)
        F = mat_mul(Minv, W)
        Y = mat_mul(mat_T(F), F)   # F^T F -> I
        Z = mat_mul(mat_T(W), F)   # F^T M F -> A
        Ainv = inv2(A)
        Yinv = inv2(Y)
        Zinv = inv2(Z)
        # 1. Log-det Bregman distance of Y from I: tr(Y) - log det(Y) - 2
        c1 = mat_tr(Y) - math.log(det2(Y)) - 2.0
        # 2. Log-det Bregman distance of Z from A: tr(A^-1 Z) - log det(A^-1 Z) - 2
        AZ = mat_mul(Ainv, Z)
        c2 = mat_tr(AZ) - math.log(det2(AZ)) - 2.0
        # 3. Log-det Bregman distance of A from Z: tr(Z^-1 A) - log det(Z^-1 A) - 2
        ZA = mat_mul(Zinv, A)
        c3 = mat_tr(ZA) - math.log(det2(ZA)) - 2.0
        # 4. Generalized E-type: tr(W A^-1 W^T) - 2*tau*tr(M) ... no, check exact equilibrium-zero combos:
        # At eq: W W^T = M^2, W A^-1 W^T = M, W A W^T = M^3, F A F^T = M, F F^T = I
        # Try Bregman on M vs W A^-1 W^T, or tr(A^-1 Z) - tr(Y) ...
        # 5. Relative entropy of Y wrt I weighted by A: tr(A Y) - tr(A) - log det(Y) ... not eq-min
        # 6. Symmetrized Stein/Jeffreys on Y: tr(Y + Y^-1 - 2I)
        c4 = mat_tr(Y) + mat_tr(Yinv) - 4.0
        # 7. Symmetrized Jeffreys on A^-1 Z: tr(A^-1 Z + Z^-1 A - 2I)
        c5 = mat_tr(AZ) + mat_tr(ZA) - 4.0
        # 8. Generalized degenerate-E with A^-1 scaling:
        # Wait: tr(W A^-1 W^T) = tr(M F A^-1 F^T) -> tr(M)? No, W A^-1 W^T = M F A^-1 F^T M = M at eq!
        # Let's test H_log = tr(Y A) - tr(Z) ... Wait: at eq tr(Y A) = tr(A) = tr(Z).
        # Let's test the matrix Bregman between Y and I in the A-metric:
        # K1 = tr(A (Y - I)^2) ... Wait: check tr(Y A Y) - 2 tr(Y A) + tr(A) = tr((Y-I) A (Y-I))
        YmI = mat_add(Y, diag_mat([1.0, 1.0]), 1.0, -1.0)
        c6 = mat_tr(mat_mul(mat_mul(YmI, A), YmI))
        # 9. tr((Z - A) A^-1 (Z - A))
        ZmA = mat_add(Z, A, 1.0, -1.0)
        c7 = mat_tr(mat_mul(mat_mul(ZmA, Ainv), ZmA))
        # 10. Combine c2 + alpha * c1, or c3 + alpha * c1, or c6 + alpha * c7
        # 11. Matrix cube/square analogue of E_deg using A^-1:
        # At eq: M = F A F^T, so tr(M^2) = tr(A^2), tr(M) = tr(A), tr(W W^T) = tr(A^2)
        # Wait: what is d/dt[ tr(W A^-1 W^T) + 2*tau*tr(M) ]? No, let's check:
        # d/dt tr(W A^-1 W^T) = 4 tr(M^-1 W W^T) - 4 tr(W A^-1 W^T)
        # d/dt (4*tau * tr(M)) = 4 tr(M^-2 W A W^T) - 4 tr(M)
        # What about V_A = tr(A^-1 W^T W) - log det(W^T W) + ... = tr(W A^-1 W^T) - log det(W^T W) + log det(A^2)?
        # At eq: W A^-1 W^T = M (tr = tr(A)), det(W^T W) = det(A)^2. Not min at M=A unless + tr(...)
        # Wait: in (Y, Z) variables, check:
        # E_A(W, M) = tr(W A^-1 W^T) - log det(W A^-2 W^T) - 2  (NO: at eq W A^-1 W^T = M, tr = tr(A), not 2!)
        # Scale-free version: tr(A^-1 W^T M^-1 W) = tr(A^-1 Z)! That's c2!
        # Wait: what about tr(M^-1 W W^T M^-1) = tr(Y) and tr(M^-1 W A W^T M^-1) = tr(F A F^T) = tr(Y A)?
        # Let's check: E_new = tr(Y A) - tr(Z) ... can be negative.
        # What about: P(Y, Z) = tr(Z^-1 Y A Y) + tr(Z A^-1) - 2 tr(Y)?
        # At eq (Y=I, Z=A): tr(A^-1 A) + tr(I) - 2 tr(I) = 2 + 2 - 4 = 0!
        # Check positivity: for any SPD Z, A, Y: tr(Z^-1 Y A Y) + tr(Z A^-1) >= 2 tr((Y A Y A^-1)^(1/2))?
        # Even simpler: tr((Z^-1/2 Y A^1/2 - Z^1/2 A^-1/2)^T (...)) = tr(Z^-1 Y A Y) + tr(Z A^-1) - 2 tr(Y) >= 0 ALWAYS!!
        c8 = mat_tr(mat_mul(mat_mul(Zinv, Y), mat_mul(A, Y))) + mat_tr(AZ) - 2.0 * mat_tr(Y)
        return {
            "Breg(Y||I)": c1,
            "Breg(Z||A)": c2,
            "Breg(A||Z)": c3,
            "Jeff(Y,I)": c4,
            "Jeff(Z,A)": c5,
            "Quad_A(Y-I)": c6,
            "Quad_Ainv(Z-A)": c7,
            "Frob(Z^-1/2 Y A^1/2 - Z^1/2 A^-1/2)^2": c8,
        }

    for name in ["Breg(Y||I)", "Breg(Z||A)", "Breg(A||Z)", "Jeff(Y,I)", "Jeff(Z,A)",
                 "Quad_A(Y-I)", "Quad_Ainv(Z-A)", "Frob(Z^-1/2 Y A^1/2 - Z^1/2 A^-1/2)^2"]:
        candidates[name] = [0, 0, -1e9]  # n_pos_all, n_pos_abs, max_dV_abs

    A = diag_mat([10.0, 1.0])
    tau = 0.25
    eps = 1e-7
    n_samples = 400
    n_abs = 0
    for _ in range(n_samples):
        W = [[rng.gauss(0, 2) for _ in range(2)] for _ in range(2)]
        if abs(det2(W)) < 0.1:
            continue
        M = random_spd2(rng, 0.3, 12.0)
        # Check if on absorbing set W W^T >= 2 tau M^2
        WWT = mat_mul(W, mat_T(W))
        M2 = mat_mul(M, M)
        diff = mat_add(WWT, M2, 1.0, -2.0 * tau)
        ev_min, _ = eigvals_sym2(diff)
        in_abs = (ev_min >= 0.0)
        if in_abs:
            n_abs += 1
        dW, dM = rhs_WM(W, M, A, tau)
        v_p = eval_candidates(mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps), A, tau)
        v_m = eval_candidates(mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps), A, tau)
        for name in candidates:
            dv = (v_p[name] - v_m[name]) / (2 * eps)
            if dv > 1e-9:
                candidates[name][0] += 1
                if in_abs:
                    candidates[name][1] += 1
            if in_abs:
                candidates[name][2] = max(candidates[name][2], dv)

    print(f"  Samples: {n_samples}, in absorbing set W W^T >= 2*tau*M^2: {n_abs}")
    print(f"  {'Functional':40s} {'pos(all)':>10} {'pos(abs)':>10} {'max_dV(abs)':>14}")
    for name, (pa, pabs, mdv) in candidates.items():
        print(f"  {name:40s} {pa:10d} {pabs:10d} {mdv:14.4e}")

if __name__ == "__main__":
    verify_identities()
    test_eigengap_n3_k2()
    test_lyapunov_k2_n2()
