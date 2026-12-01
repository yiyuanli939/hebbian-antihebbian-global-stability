#!/usr/bin/env python3
"""
Inspect Frob_YZ = tr(M^-1 S P) + tr(M F A^-1 F^T) - 2 tr(P)
and nearby scale-invariant functionals across tau in (0, 0.7] on P >= 2*tau*I.
"""

import math
import random
from hebbian_k2_explore import (
    mat_mul, mat_T, mat_add, mat_tr, mat_frob_sq,
    inv2, det2, eigvals_sym2, diag_mat, rhs_WM
)
from adversarial_lyapunov_search import make_absorbing_state

def exact_d_terms(W, M, A, tau):
    """Compute exact analytic values and time derivatives of key trace terms (works for any n >= 2, k = 2)."""
    Minv = inv2(M)
    F = mat_mul(Minv, W)
    P = mat_mul(F, mat_T(F))
    S = mat_mul(mat_mul(F, A), mat_T(F))
    n = len(A)
    Ainv = diag_mat([1.0 / A[i][i] for i in range(n)])
    dW, dM = rhs_WM(W, M, A, tau)
    # dF = M^-1 (dW - dM F)
    dF = mat_mul(Minv, mat_add(dW, mat_mul(dM, F), 1.0, -1.0))
    # d(Minv) = -Minv dM Minv
    dMinv = mat_mul(mat_mul(Minv, dM), Minv)
    dMinv = [[-x for x in row] for row in dMinv]
    # dP = dF F^T + F dF^T
    dP = mat_add(mat_mul(dF, mat_T(F)), mat_mul(F, mat_T(dF)))
    # dS = dF A F^T + F A dF^T
    dS = mat_add(mat_mul(mat_mul(dF, A), mat_T(F)), mat_mul(mat_mul(F, A), mat_T(dF)))
    # R = F A^-1 F^T
    R = mat_mul(mat_mul(F, Ainv), mat_T(F))
    dR = mat_add(mat_mul(mat_mul(dF, Ainv), mat_T(F)), mat_mul(mat_mul(F, Ainv), mat_T(dF)))

    # Term 1: T1 = tr(M^-1 S P)
    T1 = mat_tr(mat_mul(mat_mul(Minv, S), P))
    dT1 = (mat_tr(mat_mul(mat_mul(dMinv, S), P))
           + mat_tr(mat_mul(mat_mul(Minv, dS), P))
           + mat_tr(mat_mul(mat_mul(Minv, S), dP)))

    # Term 2: T2 = tr(M F A^-1 F^T) = tr(M R)
    T2 = mat_tr(mat_mul(M, R))
    dT2 = mat_tr(mat_mul(dM, R)) + mat_tr(mat_mul(M, dR))

    # Term 3: T3 = tr(P)
    T3 = mat_tr(P)
    dT3 = mat_tr(dP)

    # Term 4: T4 = tr(M^-1 S)
    T4 = mat_tr(mat_mul(Minv, S))
    dT4 = mat_tr(mat_mul(dMinv, S)) + mat_tr(mat_mul(Minv, dS))

    # Term 5: T5 = tr(M^-1 S M^-1 S) - ... no, check tr((M^-1 S - I)^2)
    MSmI = mat_add(mat_mul(Minv, S), diag_mat([1.0, 1.0]), 1.0, -1.0)
    dMS = mat_add(mat_mul(dMinv, S), mat_mul(Minv, dS))
    T5 = mat_tr(mat_mul(MSmI, MSmI))
    dT5 = 2.0 * mat_tr(mat_mul(MSmI, dMS))

    # Term 6: T6 = tr((P - I)^2)
    PmI = mat_add(P, diag_mat([1.0, 1.0]), 1.0, -1.0)
    T6 = mat_tr(mat_mul(PmI, PmI))
    dT6 = 2.0 * mat_tr(mat_mul(PmI, dP))

    return {
        "Frob_YZ": (T1 + T2 - 2*T3, dT1 + dT2 - 2*dT3),
        "G1_dWnorm": (T4 + T2 - 2*T3, dT4 + dT2 - 2*dT3),
        "T1+T2-2T3+0.5*T6": (T1 + T2 - 2*T3 + 0.5*T6, dT1 + dT2 - 2*dT3 + 0.5*dT6),
        "Frob_YZ_scaled": (T1 + T2 - 2*T3, (dT1 + dT2 - 2*dT3) / max(1e-12, T1 + T2 - 2*T3)),
    }

def main():
    rng = random.Random(2026)
    for n, diagA in [(2, [100.0, 1.0]), (3, [100.0, 10.0, 1.0])]:
        A = diag_mat(diagA)
        print(f"\n=== Exact analytic derivative test: k=2, n={n}, A={diagA} (5000 states on P >= 2*tau*I) ===")
        for tau in [0.05, 0.25, 0.45, 0.50, 0.60]:
            v_frob = 0
            max_frob = -1e99
            min_frob_val = 1e99
            v_g1 = 0
            max_g1 = -1e99
            worst_state = None
            for _ in range(5000):
                W, M = make_absorbing_state(rng, n, tau, extreme=True)
                res = exact_d_terms(W, M, A, tau)
                val, dv = res["Frob_YZ"]
                min_frob_val = min(min_frob_val, val)
                if dv > 1e-9:
                    v_frob += 1
                    if dv > max_frob:
                        max_frob = dv
                        worst_state = (W, M, val, dv)
                else:
                    max_frob = max(max_frob, dv)
                _, dv1 = res["G1_dWnorm"]
                if dv1 > 1e-9:
                    v_g1 += 1
                max_g1 = max(max_g1, dv1)
            print(f"  tau={tau:4.2f}: Frob_YZ min_val={min_frob_val:+.2e} viol={v_frob:4d}/5000 max_dV={max_frob:+.3e} | G1 viol={v_g1:4d}/5000 max_dV={max_g1:+.3e}")
            if worst_state and tau == 0.25 and n == 2:
                W, M, val, dv = worst_state
                Minv = inv2(M)
                F = mat_mul(Minv, W)
                P = mat_mul(F, mat_T(F))
                S = mat_mul(mat_mul(F, A), mat_T(F))
                print(f"    worst Frob_YZ violation at tau=0.25: val={val:.3e}, dV={dv:.3e}")
                print(f"    eig(M)={eigvals_sym2(M)}, eig(P)={eigvals_sym2(P)}, eig(S)={eigvals_sym2(S)}")

if __name__ == "__main__":
    main()
