#!/usr/bin/env python3
"""
Adversarial stress-test of Breg(P||I), Jeff(P,I), Frob, and parametric families
on the absorbing set W W^T >= 2*tau*M^2 (i.e. P = F F^T >= 2*tau*I) for k=2, n=2 and k=2, n=3.
Also checks our exact analytic identity:
  d/dt (tr(P) - log det(P)) = -4 tr(P^-1 (P - I)^2) - 2 tr(M^-1 dM/dt (P - (1+2*tau)I + 2*tau P^-1))
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM, random_spd2
)

def make_absorbing_state(rng, n, tau, extreme=False):
    # Generate M SPD, then F such that P = F F^T >= 2*tau*I
    # Specifically construct P with eigenvalues >= 2*tau (possibly in (2*tau, 1)!)
    if extreme:
        m1 = math.exp(rng.uniform(math.log(1e-3), math.log(1e3)))
        m2 = math.exp(rng.uniform(math.log(1e-3), math.log(1e3)))
        thM = rng.uniform(0, math.pi)
        c, s = math.cos(thM), math.sin(thM)
        M = [[m1*c*c + m2*s*s, (m1-m2)*c*s], [(m1-m2)*c*s, m1*s*s + m2*c*c]]
        # Choose singular values of F: sigma_i^2 >= 2*tau
        # Mix cases: both in (2*tau, 1), one in (2*tau, 1) one > 1, both > 1
        mode = rng.randint(0, 2)
        if mode == 0:
            p1 = rng.uniform(2*tau, 1.0)
            p2 = rng.uniform(2*tau, 1.0)
        elif mode == 1:
            p1 = rng.uniform(2*tau, 1.0)
            p2 = rng.uniform(1.0, 20.0)
        else:
            p1 = rng.uniform(2*tau, 50.0)
            p2 = rng.uniform(2*tau, 50.0)
        s1, s2 = math.sqrt(p1), math.sqrt(p2)
        thU = rng.uniform(0, math.pi)
        cu, su = math.cos(thU), math.sin(thU)
        U = [[cu, -su], [su, cu]]
        # Random 2 x n row-orthonormal V
        if n == 2:
            thV = rng.uniform(0, math.pi)
            cv, sv = math.cos(thV), math.sin(thV)
            V = [[cv, -sv], [sv, cv]]
        else:
            # Gram-Schmidt on 2 random vectors in R^n
            v1 = [rng.gauss(0, 1) for _ in range(n)]
            n1 = math.sqrt(sum(x*x for x in v1))
            v1 = [x/n1 for x in v1]
            v2 = [rng.gauss(0, 1) for _ in range(n)]
            dot = sum(a*b for a, b in zip(v1, v2))
            v2 = [b - dot*a for a, b in zip(v1, v2)]
            n2 = math.sqrt(sum(x*x for x in v2))
            v2 = [x/n2 for x in v2]
            V = [v1, v2]
        SV = [[s1 * V[0][j] for j in range(n)], [s2 * V[1][j] for j in range(n)]]
        F = mat_mul(U, SV)
        W = mat_mul(M, F)
        return W, M
    else:
        M = random_spd2(rng, 0.2, 10.0)
        W = [[rng.gauss(0, 3) for _ in range(n)] for _ in range(2)]
        return W, M

def verify_breg_P_identity():
    print("=== Verify exact d/dt (tr(P) - log det(P)) identity ===")
    rng = random.Random(7)
    max_err = 0.0
    for _ in range(50):
        tau = rng.uniform(0.05, 0.49)
        A = diag_mat([rng.uniform(0.2, 10.0) for _ in range(3)])
        W, M = make_absorbing_state(rng, 3, tau, extreme=True)
        dW, dM = rhs_WM(W, M, A, tau)
        Minv = inv2(M)
        F = mat_mul(Minv, W)
        P = mat_mul(F, mat_T(F))
        Pinv = inv2(P)
        I2 = diag_mat([1.0, 1.0])
        PmI = mat_add(P, I2, 1.0, -1.0)
        # analytic
        t1 = -4.0 * mat_tr(mat_mul(Pinv, mat_mul(PmI, PmI)))
        Bmat = mat_add(mat_add(P, I2, 1.0, -(1.0 + 2*tau)), Pinv, 1.0, 2*tau)
        t2 = -2.0 * mat_tr(mat_mul(mat_mul(Minv, dM), Bmat))
        dPhi_exact = t1 + t2
        # numeric
        eps = 1e-7
        def phi(Wm, Mm):
            Fm = mat_mul(inv2(Mm), Wm)
            Pm = mat_mul(Fm, mat_T(Fm))
            return mat_tr(Pm) - math.log(det2(Pm)) - 2.0
        dPhi_num = (phi(mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps))
                    - phi(mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps))) / (2*eps)
        err = abs(dPhi_num - dPhi_exact) / max(1.0, abs(dPhi_exact))
        max_err = max(max_err, err)
    print(f"  max rel err = {max_err:.3e}")

def stress_test_absorbing():
    print("\n=== Adversarial stress test on absorbing set P >= 2*tau*I (5000 states) ===")
    rng = random.Random(99)
    A = diag_mat([100.0, 1.0])
    tau = 0.25
    I2 = diag_mat([1.0, 1.0])
    Ainv = inv2(A)

    names = ["Breg(P||I)", "Jeff(P,I)", "Frob_YZ", "tr(P - 2*tau*log(P))", "tr(P^2/2 - P)"]
    stats = {k: [0, -1e99] for k in names}
    eps = 1e-7

    for _ in range(5000):
        W, M = make_absorbing_state(rng, 2, tau, extreme=True)
        dW, dM = rhs_WM(W, M, A, tau)
        def eval_all(Wm, Mm):
            Minv = inv2(Mm)
            Fm = mat_mul(Minv, Wm)
            Pm = mat_mul(Fm, mat_T(Fm))
            Pinv = inv2(Pm)
            Ym = mat_mul(mat_T(Fm), Fm)
            Zm = mat_mul(mat_T(Wm), Fm)
            Zinv = inv2(Zm)
            P2 = mat_mul(Pm, Pm)
            return {
                "Breg(P||I)": mat_tr(Pm) - math.log(det2(Pm)) - 2.0,
                "Jeff(P,I)": mat_tr(Pm) + mat_tr(Pinv) - 4.0,
                "Frob_YZ": mat_tr(mat_mul(mat_mul(Zinv, Ym), mat_mul(A, Ym))) + mat_tr(mat_mul(Ainv, Zm)) - 2.0 * mat_tr(Ym),
                "tr(P - 2*tau*log(P))": mat_tr(Pm) - 2*tau*math.log(det2(Pm)),
                "tr(P^2/2 - P)": 0.5*mat_tr(P2) - mat_tr(Pm),
            }
        # Only evaluate when step stays SPD
        try:
            vp = eval_all(mat_add(W, dW, 1.0, eps), mat_add(M, dM, 1.0, eps))
            vm = eval_all(mat_add(W, dW, 1.0, -eps), mat_add(M, dM, 1.0, -eps))
        except ValueError:
            continue
        for k in names:
            dv = (vp[k] - vm[k]) / (2*eps)
            if dv > 1e-7:
                stats[k][0] += 1
            if dv > stats[k][1]:
                stats[k][1] = dv

    print(f"  {'Functional':25s} {'violations':>12} {'max dV/dt':>16}")
    for k, (v, mx) in stats.items():
        print(f"  {k:25s} {v:12d} {mx:16.4e}")

    # Now check specifically on the FULL absorbing set:
    # W W^T >= 2*tau*M^2 AND M >= 2*tau*lam_min*I AND M <= lam_max*I? (wait: check actual upper bound on M!)
    print("\n=== Checking along ACTUAL trajectories (k=2, n=2, cond(A)=1000, tau=0.05..0.49) ===")
    for tau_t in [0.05, 0.25, 0.45]:
        At = diag_mat([1000.0, 1.0])
        breg_inc = 0
        max_breg_d = -1e9
        for trial in range(10):
            W, M = make_absorbing_state(rng, 2, tau_t, extreme=False)
            dt = min(0.002, 0.05 * tau_t)
            for step in range(400):
                dW, dM = rhs_WM(W, M, At, tau_t)
                Minv = inv2(M)
                F = mat_mul(Minv, W)
                P = mat_mul(F, mat_T(F))
                evP_min, _ = eigvals_sym2(P)
                if step > 50 and evP_min >= 2*tau_t:
                    Pinv = inv2(P)
                    PmI = mat_add(P, I2, 1.0, -1.0)
                    Bmat = mat_add(mat_add(P, I2, 1.0, -(1.0 + 2*tau_t)), Pinv, 1.0, 2*tau_t)
                    dPhi = -4.0 * mat_tr(mat_mul(Pinv, mat_mul(PmI, PmI))) - 2.0 * mat_tr(mat_mul(mat_mul(Minv, dM), Bmat))
                    if dPhi > 1e-9:
                        breg_inc += 1
                        max_breg_d = max(max_breg_d, dPhi)
                # simple RK2
                Wh = mat_add(W, dW, 1.0, 0.5*dt)
                Mh = mat_add(M, dM, 1.0, 0.5*dt)
                try:
                    dW2, dM2 = rhs_WM(Wh, Mh, At, tau_t)
                except ValueError:
                    break
                W = mat_add(W, dW2, 1.0, dt)
                M = mat_add(M, dM2, 1.0, dt)
                s = 0.5*(M[0][1]+M[1][0]); M[0][1]=M[1][0]=s
        print(f"  tau={tau_t:4.2f}: Breg(P||I) increasing steps after burn-in = {breg_inc}, max dPhi = {max_breg_d:.3e}")

if __name__ == "__main__":
    verify_breg_P_identity()
    stress_test_absorbing()
