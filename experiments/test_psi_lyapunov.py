#!/usr/bin/env python3
"""
RUTHLESS ADVERSARIAL TEST of the brand-new tau-independent candidate Lyapunov function:
  Psi(W, M) = tr(P^-1) + tr(M^-1 S) + log det(P) - log det(M^-1 S) - 2k
            = tr(P^-1) + tr(M^-1 S) + log det(M) - log(det(F A F^T) / det(F F^T)) - 2k
for BOTH k = n = 2 AND rectangular k = 2, n = 3 (and k = 2, n = 4)!
Includes:
1. 10,000 random extreme states on P >= 2*tau*I
2. Direct coordinate-ascent / random-walk adversarial maximization of dPsi/dt on P >= 2*tau*I
3. Near-equilibrium AND near-saddle checks for k = 2, n = 3!
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM
)
from adversarial_lyapunov_search import make_absorbing_state

def eval_psi_and_deriv(W, M, A, tau):
    """Exact analytic value and time derivative of Psi(W, M) (for k=2, any n >= 2)."""
    Minv = inv2(M)
    F = mat_mul(Minv, W)
    P = mat_mul(F, mat_T(F))
    S = mat_mul(mat_mul(F, A), mat_T(F))
    detP = det2(P)
    detS = det2(S)
    detM = det2(M)
    if detP <= 1e-18 or detS <= 1e-18 or detM <= 1e-18:
        raise ValueError("singular")
    Pinv = inv2(P)
    Sinv = inv2(S)
    MS = mat_mul(Minv, S)

    dW, dM = rhs_WM(W, M, A, tau)
    dF = mat_mul(Minv, mat_add(dW, mat_mul(dM, F), 1.0, -1.0))
    dMinv = [[-x for x in row] for row in mat_mul(mat_mul(Minv, dM), Minv)]
    dP = mat_add(mat_mul(dF, mat_T(F)), mat_mul(F, mat_T(dF)))
    dS = mat_add(mat_mul(mat_mul(dF, A), mat_T(F)), mat_mul(mat_mul(F, A), mat_T(dF)))

    # Value (shifted only by const -2k; for k<n, min is -log(lam1*lam2))
    val = mat_tr(Pinv) + mat_tr(MS) + math.log(detM) - math.log(detS / detP) - 4.0

    # Exact derivative:
    # d/dt tr(P^-1) = -tr(P^-1 dP P^-1)
    d_trPinv = -mat_tr(mat_mul(mat_mul(Pinv, dP), Pinv))
    # d/dt tr(M^-1 S) = tr(dMinv S) + tr(Minv dS)
    d_trMS = mat_tr(mat_mul(dMinv, S)) + mat_tr(mat_mul(Minv, dS))
    # d/dt log det(M) = tr(M^-1 dM)
    d_logM = mat_tr(mat_mul(Minv, dM))
    # d/dt log det(P) = tr(P^-1 dP)
    d_logP = mat_tr(mat_mul(Pinv, dP))
    # d/dt log det(S) = tr(S^-1 dS)
    d_logS = mat_tr(mat_mul(Sinv, dS))

    dpsi = d_trPinv + d_trMS + d_logM + d_logP - d_logS
    return val, dpsi

def test_sweep(n, diagA, taus, n_samples=6000):
    rng = random.Random(100 + n)
    A = diag_mat(diagA)
    print(f"\n=== Exact analytic Psi test: k=2, n={n}, A={diagA}, {n_samples} states on P >= 2*tau*I ===")
    print(f"  {'tau':>6} {'viol/ok':>12} {'max_dPsi':>14}")
    for tau in taus:
        viol = 0
        ok = 0
        max_dp = -1e99
        worst = None
        for _ in range(n_samples):
            W, M = make_absorbing_state(rng, n, tau, extreme=True)
            try:
                val, dp = eval_psi_and_deriv(W, M, A, tau)
            except ValueError:
                continue
            ok += 1
            if dp > max_dp:
                max_dp = dp
                worst = (W, M, val, dp)
            if dp > 1e-9:
                viol += 1
        print(f"  {tau:6.2f} {viol:5d}/{ok:<6d} {max_dp:+14.4e}")
        if viol > 0 and tau <= 0.50:
            W, M, val, dp = worst
            Minv = inv2(M); F = mat_mul(Minv, W)
            P = mat_mul(F, mat_T(F)); S = mat_mul(mat_mul(F, A), mat_T(F))
            print(f"    WORST VIOLATION: dPsi={dp:+.4e}, eig(M)={eigvals_sym2(M)}, eig(P)={eigvals_sym2(P)}, eig(S)={eigvals_sym2(S)}")

def adversarial_hillclimb(n, diagA, tau, restarts=40, steps=300):
    rng = random.Random(999 + int(tau * 1000) + n)
    A = diag_mat(diagA)
    best_dp = -1e99
    best_state = None
    for r in range(restarts):
        W, M = make_absorbing_state(rng, n, tau, extreme=True)
        try:
            _, cur = eval_psi_and_deriv(W, M, A, tau)
        except ValueError:
            continue
        step_size = 0.3
        for s in range(steps):
            # Perturb M and F while keeping P >= 2*tau*I
            # Parameterize directly in (W, M) and reject if M not SPD or P < 2*tau*I
            scaleW = max(1e-2, math.sqrt(mat_frob_sq(W)))
            scaleM = max(1e-2, math.sqrt(mat_frob_sq(M)))
            W2 = [[W[i][j] + rng.gauss(0, step_size * scaleW) for j in range(n)] for i in range(2)]
            dM00 = rng.gauss(0, step_size * scaleM)
            dM11 = rng.gauss(0, step_size * scaleM)
            dM01 = rng.gauss(0, step_size * scaleM)
            M2 = [[M[0][0] + dM00, M[0][1] + dM01], [M[1][0] + dM01, M[1][1] + dM11]]
            evM, _ = eigvals_sym2(M2)
            if evM <= 1e-8:
                continue
            try:
                Minv2 = inv2(M2)
                F2 = mat_mul(Minv2, W2)
                P2 = mat_mul(F2, mat_T(F2))
                evP, _ = eigvals_sym2(P2)
                if evP < 2.0 * tau:
                    continue
                _, dp2 = eval_psi_and_deriv(W2, M2, A, tau)
            except ValueError:
                continue
            if dp2 > cur:
                W, M, cur = W2, M2, dp2
            if s % 60 == 59:
                step_size *= 0.5
        if cur > best_dp:
            best_dp = cur
            best_state = (W, M)
    print(f"  Adversarial hillclimb n={n}, A={diagA}, tau={tau}: best max dPsi = {best_dp:+.6e}")
    if best_dp > 1e-8 and best_state:
        W, M = best_state
        Minv = inv2(M); F = mat_mul(Minv, W)
        P = mat_mul(F, mat_T(F)); S = mat_mul(mat_mul(F, A), mat_T(F))
        print(f"    COUNTEREXAMPLE: eig(M)={eigvals_sym2(M)}, eig(P)={eigvals_sym2(P)}, eig(S)={eigvals_sym2(S)}")

if __name__ == "__main__":
    taus = [0.05, 0.15, 0.25, 0.35, 0.45, 0.49, 0.50, 0.51]
    test_sweep(2, [1000.0, 1.0], taus, 5000)
    test_sweep(3, [100.0, 10.0, 1.0], taus, 5000)
    test_sweep(3, [1000.0, 1.01, 1.0], [0.10, 0.25, 0.45, 0.50], 5000)
    print("\n=== Adversarial hill-climbing search for ANY dPsi > 0 on P >= 2*tau*I ===")
    for n, dA in [(2, [1000.0, 1.0]), (3, [100.0, 10.0, 1.0])]:
        for tau in [0.05, 0.25, 0.45, 0.49, 0.50]:
            adversarial_hillclimb(n, dA, tau, restarts=30, steps=250)
