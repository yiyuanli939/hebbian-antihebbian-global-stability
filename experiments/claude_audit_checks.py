#!/usr/bin/env python3
"""
Independent numerical audit of experiments/HebbianGlobalStability.md (Claude, 2026-12-01).

Run with an interpreter that has numpy and scipy, e.g.
    /usr/bin/python3 experiments/claude_audit_checks.py

Each check recomputes one displayed formula of the manuscript from the original ODE
    dW/dt = 2 (M^-1 W A - W),      tau dM/dt = M^-1 W A W^T M^-1 - M
and compares it with what the manuscript states.  Nothing here is a proof; a PASS only
says the formula survived randomized testing at the stated tolerance.

  C1  Part I      defect identity and the response equation for the lowest eigenspace
  C2  Part II.2   parallel-frame equations and the Sylvester series for U
  C3  Part II.5   fast-time extension: agreement with the flow for d > 0, and the
                  spectrum of the linearization at a boundary point d = 0, f = 0
  C4  Part II.6   endpoint fiber: conservation of C and the divergence formula
  C5  Part III    Jacobian spectrum at equilibria of every family (normal hyperbolicity,
                  centre dimension, unstable count), including repeated eigenvalues
  C6  Theorem     random initial data converge to a principal equilibrium
  C7  Part II     trajectories started next to the collapse manifold escape it
  C8  Point limit the two facts behind experiments/ClaudePointConvergence.md: near every
                  equilibrium family the centre component of the velocity is quadratically
                  small, and orbits approaching a saddle family have exponentially decaying
                  speed and a single limit
  C9  Lyapunov    the quartic energy V_tau of agent.md (Gemini) and the family H_a of
                  HebbianInteriorFiniteLength.md (Codex): derivative identities along the
                  field, including badly conditioned M, and vanishing gradient at equilibria
  C10 Gradient    experiments/ClaudeGradientStructure.md: grad V_tau = G(z) f(z) with G(z)
                  symmetric positive definite, so the flow is a gradient flow of V_tau; at
                  equilibria G J = Hess V_tau is symmetric and J has a real eigenbasis
  C11 Endpoint    HebbianEndpointJointVolume.md (tau = 1/2): weighted divergence H (tr A - tr Q)
                  for the density det N, the two square identities, the lower bound
                  d H + a H H', and the two-point secant identity
  C12 Persistence HebbianConditionalProofCN.md (the proof in the accepted file): the signed
                  two-solution balance, its infinitesimal form, tr(B*B) = rank(Pi) tr(M^-1),
                  and along real trajectories (log det G)' + 4kn >= 4 l (n-k) tr(M^-1) with
                  the resulting lower bound on |det X(t)|
"""
import itertools
import sys
import warnings

import numpy as np
from numpy.linalg import eigh, eigvals, inv, norm, svd
from scipy.integrate import solve_ivp
from scipy.linalg import expm, solve_sylvester, sqrtm

warnings.filterwarnings('ignore', message='.*encountered in matmul')
rng = np.random.default_rng(20261201)
RESULTS = []


def report(name, ok, detail):
    RESULTS.append((name, ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")


# ----------------------------------------------------------------------------- basics
def rhs(W, M, A, tau):
    F = inv(M) @ W
    return 2 * (F @ A - W), (F @ A @ F.T - M) / tau


def rand_orth(m):
    q, r = np.linalg.qr(rng.standard_normal((m, m)))
    return q * np.sign(np.diag(r))


def rand_spd(m, lo=0.5, hi=2.0):
    q = rand_orth(m)
    return q @ np.diag(rng.uniform(lo, hi, m)) @ q.T


def sym_coords(k):
    return [(i, j) for i in range(k) for j in range(i, k)]


def pack(W, M):
    k = M.shape[0]
    return np.concatenate([W.ravel(), np.array([M[i, j] for i, j in sym_coords(k)])])


def unpack(x, k, n):
    W = x[: k * n].reshape(k, n)
    M = np.zeros((k, k), dtype=x.dtype)
    for idx, (i, j) in enumerate(sym_coords(k)):
        M[i, j] = x[k * n + idx]
        M[j, i] = x[k * n + idx]
    return W, M


def field_vec(x, k, n, A, tau):
    W, M = unpack(x, k, n)
    dW, dM = rhs(W, M, A, tau)
    return pack(dW, dM)


def jacobian_complex_step(x, k, n, A, tau, h=1e-30):
    d = x.size
    J = np.zeros((d, d))
    for a in range(d):
        xc = x.astype(complex)
        xc[a] += 1j * h
        J[:, a] = field_vec(xc, k, n, A, tau).imag / h
    return J


# ----------------------------------------------------------------------------- C1
def check_part1():
    worst = 0.0
    for _ in range(200):
        k = int(rng.integers(1, 5))
        n = k + int(rng.integers(1, 4))
        tau = rng.uniform(0.02, 0.5)
        lam = np.sort(rng.uniform(0.3, 3.0, n))
        mult = int(rng.integers(1, n))          # multiplicity of the smallest eigenvalue
        lam[:mult] = lam[0]
        O = rand_orth(n)
        A = O @ np.diag(lam) @ O.T
        Pi = O[:, :mult] @ O[:, :mult].T
        W = rng.standard_normal((k, n))
        M = rand_spd(k)
        dW, dM = rhs(W, M, A, tau)
        # C' + 4 C = 4 (1 - 2 tau) M^2   with C = W W^T - 2 tau M^2
        C = W @ W.T - 2 * tau * M @ M
        dC = dW @ W.T + W @ dW.T - 2 * tau * (dM @ M + M @ dM)
        e1 = norm(dC + 4 * C - 4 * (1 - 2 * tau) * M @ M)
        # dB/dt = 2 (ell M^-1 - I) B   with B = W Pi
        B = W @ Pi
        e2 = norm(dW @ Pi - 2 * (lam[0] * inv(M) - np.eye(k)) @ B)
        # barrier pieces of II.1
        e3 = abs(np.trace(dC) - (-4 * np.trace(W @ W.T) + 4 * np.trace(M @ M)))
        e4 = abs(tau * np.trace(M @ M @ dM) - (np.trace(W @ A @ W.T) - np.trace(M @ M @ M)))
        worst = max(worst, e1, e2, e3, e4)
    report("C1 Part I / II.1 exact identities", worst < 1e-9, f"max residual {worst:.2e} over 200 states")


# ----------------------------------------------------------------------------- C2
def frame_state(r, q, n, dscale=1.0):
    k = r + q
    Q = rand_orth(k)
    X = rng.standard_normal((r, n))
    Y = rng.standard_normal((q, n))
    B = rand_spd(r, 1.0, 2.0)
    D = dscale * rand_spd(q, 0.05, 0.3)
    return Q, X, Y, B, D


def frame_rhs(X, Y, B, D, A, tau):
    """Right-hand sides claimed in II.2, with U from the Sylvester equation."""
    f = inv(D) @ Y
    # B U - U D = B^-1 X A f^T / tau
    U = solve_sylvester(B, -D, inv(B) @ X @ A @ f.T / tau)
    dX = 2 * inv(B) @ X @ A - 2 * X + U @ Y
    dY = 2 * f @ A - 2 * Y - U.T @ X
    dB = (inv(B) @ X @ A @ X.T @ inv(B) - B) / tau
    dD = (f @ A @ f.T - D) / tau
    return U, dX, dY, dB, dD


def check_frames():
    worst = 0.0
    worst_series = 0.0
    for _ in range(100):
        r = int(rng.integers(1, 4)); q = int(rng.integers(1, 4)); k = r + q
        n = k + int(rng.integers(1, 4))
        tau = rng.uniform(0.05, 0.49)
        A = rand_spd(n, 0.3, 3.0)
        Q, X, Y, B, D = frame_state(r, q, n)
        U, dX, dY, dB, dD = frame_rhs(X, Y, B, D, A, tau)
        Om = np.block([[np.zeros((r, r)), -U], [U.T, np.zeros((q, q))]])
        dQ = Q @ Om
        W = Q @ np.vstack([X, Y])
        blk = np.block([[B, np.zeros((r, q))], [np.zeros((q, r)), D]])
        M = Q @ blk @ Q.T
        dW, dM = rhs(W, M, A, tau)
        dW_frame = dQ @ np.vstack([X, Y]) + Q @ np.vstack([dX, dY])
        dblk = np.block([[dB, np.zeros((r, q))], [np.zeros((q, r)), dD]])
        dM_frame = dQ @ blk @ Q.T + Q @ dblk @ Q.T + Q @ blk @ dQ.T
        worst = max(worst, norm(dW - dW_frame), norm(dM - dM_frame))
        # series  U^T = (1/tau) sum_j D^j f A X^T B^{-j-2}  when ||D|| ||B^-1|| < 1
        f = inv(D) @ Y
        Ut = sum(np.linalg.matrix_power(D, j) @ f @ A @ X.T @ np.linalg.matrix_power(inv(B), j + 2)
                 for j in range(80)) / tau
        worst_series = max(worst_series, norm(Ut - U.T))
    report("C2 II.2 parallel-frame equations", worst < 1e-8, f"max residual {worst:.2e} over 100 states")
    report("C2 II.2 Sylvester series", worst_series < 1e-8, f"max residual {worst_series:.2e}")


# ----------------------------------------------------------------------------- C3
def fast_field(X, B, P, d, f, A, tau):
    """Fast-time vector field of II.5 in the variables (X, B, P, d, f); Q decouples."""
    q = P.shape[0]
    U = solve_sylvester(B, -d * P, inv(B) @ X @ A @ f.T / tau)
    Xs = d * (2 * inv(B) @ X @ A - 2 * X + U @ (d * P @ f))
    Bs = d * (inv(B) @ X @ A @ X.T @ inv(B) - B) / tau
    g = f @ A @ f.T
    ds = d * (np.trace(g) - d) / tau
    Ps = (g - P * np.trace(g)) / tau
    fs = inv(P) @ (2 * f @ A - U.T @ X - g @ f / tau) + (1 / tau - 2) * d * f
    return Xs, Bs, Ps, ds, fs, U


def check_fast_time():
    worst = 0.0
    for _ in range(100):
        r = int(rng.integers(1, 4)); q = int(rng.integers(1, 4)); k = r + q
        n = k + int(rng.integers(1, 4))
        tau = rng.uniform(0.05, 0.49)
        A = rand_spd(n, 0.3, 3.0)
        _, X, Y, B, D = frame_state(r, q, n, dscale=0.1)
        U, dX, dY, dB, dD = frame_rhs(X, Y, B, D, A, tau)
        d = np.trace(D); P = D / d; f = inv(D) @ Y
        # physical-time derivatives of the lifted variables
        df = inv(D) @ dY - inv(D) @ dD @ f
        dd = np.trace(dD)
        dP = dD / d - D * dd / d**2
        Xs, Bs, Ps, ds, fs, U2 = fast_field(X, B, P, d, f, A, tau)
        rel = lambda a, b: norm(a - b) / (1 + norm(a) + norm(b))
        worst = max(worst, rel(Xs, d * dX), rel(Bs, d * dB), rel(Ps, d * dP),
                    rel(np.array([ds]), np.array([d * dd])), rel(fs, d * df), rel(U, U2))
    report("C3 II.5 fast-time field equals d times the flow (d > 0)", worst < 1e-9,
           f"max relative residual {worst:.2e} over 100 states")

    # linearization at a boundary point: active block at an equilibrium, d = 0, f = 0
    bad = 0
    total = 0
    worst_spec = 0.0
    for _ in range(40):
        r = int(rng.integers(1, 3)); q = int(rng.integers(1, 3)); k = r + q
        n = k + int(rng.integers(1, 3))
        tau = rng.uniform(0.1, 0.45)
        lam = np.sort(rng.uniform(0.5, 3.0, n))[::-1]
        while np.min(np.abs(np.diff(lam))) < 0.05:
            lam = np.sort(rng.uniform(0.5, 3.0, n))[::-1]
        A = np.diag(lam)
        sel = np.sort(rng.choice(n, size=r, replace=False))       # any r eigen-directions
        O = rand_orth(r)
        F0 = np.zeros((r, n)); F0[np.arange(r), sel] = 1.0
        Fst = O @ F0
        Bst = Fst @ A @ Fst.T
        Xst = Bst @ Fst
        Pst = rand_spd(q, 0.5, 2.0); Pst /= np.trace(Pst)
        sc = sym_coords(r); sq = sym_coords(q)

        def pk(X, B, P, d, f):
            return np.concatenate([X.ravel(), [B[i, j] for i, j in sc], [P[i, j] for i, j in sq],
                                   [d], f.ravel()])

        def upk(x):
            p = 0
            X = x[p:p + r * n].reshape(r, n); p += r * n
            B = np.zeros((r, r))
            for i, j in sc:
                B[i, j] = B[j, i] = x[p]; p += 1
            P = np.zeros((q, q))
            for i, j in sq:
                P[i, j] = P[j, i] = x[p]; p += 1
            d = x[p]; p += 1
            f = x[p:].reshape(q, n)
            return X, B, P, d, f

        x0 = pk(Xst, Bst, Pst, 0.0, np.zeros((q, n)))

        def vf(x):
            X, B, P, d, f = upk(x)
            Xs, Bs, Ps, ds, fs, _ = fast_field(X, B, P, d, f, A, tau)
            return pk(Xs, Bs, Ps, ds, fs)

        assert norm(vf(x0)) < 1e-10
        h = 1e-6
        J = np.zeros((x0.size, x0.size))
        for a in range(x0.size):
            e = np.zeros(x0.size); e[a] = h
            J[:, a] = (vf(x0 + e) - vf(x0 - e)) / (2 * h)
        ev = eigvals(J)
        pvals = eigh(Pst)[0]
        unsel = np.setdiff1d(np.arange(n), sel)
        pred = [2 * lam[j] / p for j in unsel for p in pvals] + \
               [lam[j] * (2 - 1 / tau) / p for j in sel for p in pvals]
        pred = np.array(pred)
        npos = int(np.sum(ev.real > 1e-4)); nneg = int(np.sum(ev.real < -1e-4))
        total += 1
        if npos != q * (n - r) or nneg != q * r:
            bad += 1
        got = np.sort(ev.real[np.abs(ev.real) > 1e-4])
        if got.size == pred.size:
            worst_spec = max(worst_spec, np.max(np.abs(got - np.sort(pred)) / (1 + np.abs(np.sort(pred)))))
        else:
            bad += 1
        worst_spec = max(worst_spec, np.max(np.abs(ev.imag)))
    report("C3 II.5 boundary linearization: q(n-r) unstable, qr stable, rest zero",
           bad == 0 and worst_spec < 1e-4,
           f"{total - bad}/{total} points with the predicted inertia; spectrum mismatch {worst_spec:.1e}")


# ----------------------------------------------------------------------------- C4
def check_endpoint():
    # conservation of C = e^{4t} (W W^T - M^2) at tau = 1/2
    k, n = 2, 4
    A = rand_spd(n, 0.5, 3.0)
    W0 = rng.standard_normal((k, n)); M0 = rand_spd(k)
    sol = solve_ivp(lambda t, x: field_vec(x, k, n, A, 0.5), (0, 3.0), pack(W0, M0),
                    rtol=1e-11, atol=1e-13, dense_output=True)
    C0 = W0 @ W0.T - M0 @ M0
    drift = 0.0
    for t in np.linspace(0, 3.0, 13):
        W, M = unpack(sol.sol(t), k, n)
        drift = max(drift, norm((W @ W.T - M @ M) - np.exp(-4 * t) * C0))
    report("C4 II.6 defect law W W^T - M^2 = exp(-4t) C at tau=1/2", drift < 1e-9,
           f"max deviation {drift:.2e} on [0,3]")

    # divergence of V_C(R) = N^-1 R A on a fixed-C fiber
    worst = 0.0
    for _ in range(60):
        k = int(rng.integers(1, 4)); n = k + int(rng.integers(1, 4))
        A = rand_spd(n, 0.3, 3.0)
        R = rng.standard_normal((k, n))
        N0 = rand_spd(k, 0.4, 2.0)
        C = R @ R.T - N0 @ N0

        def V(Rm):
            N = np.real(sqrtm(Rm @ Rm.T - C))
            return inv(N) @ Rm @ A

        h = 1e-5
        div = 0.0
        for i in range(k):
            for a in range(n):
                E = np.zeros((k, n)); E[i, a] = h
                div += (V(R + E)[i, a] - V(R - E)[i, a]) / (2 * h)
        nu, O = eigh(N0)
        F = inv(N0) @ R
        Qm = O.T @ F @ A @ F.T @ O
        qd = np.diag(Qm)
        formula = np.sum(1 / nu) * (np.trace(A) - np.trace(Qm)) + \
            sum((qd[i] + qd[j]) / (nu[i] + nu[j]) for i in range(k) for j in range(i + 1, k))
        worst = max(worst, abs(div - formula) / (1 + abs(formula)))
    report("C4 II.6 fiber divergence formula", worst < 1e-6, f"max relative error {worst:.2e} over 60 states")


# ----------------------------------------------------------------------------- C5
def check_equilibria():
    cases = 0
    bad = []
    worst_spec = 0.0
    spectra = [
        ([3.0, 2.0, 1.0], 2), ([3.0, 2.0, 1.0], 1), ([4.0, 3.0, 2.0, 1.0], 2),
        ([3.0, 3.0, 1.0], 2), ([3.0, 2.0, 2.0, 1.0], 2), ([3.0, 3.0, 2.0, 2.0, 1.0], 3),
        ([5.0, 4.0, 4.0, 4.0, 1.0], 2), ([2.0, 2.0, 2.0, 1.0, 1.0], 3),
    ]
    for lam, k in spectra:
        lam = np.array(lam); n = lam.size
        A = np.diag(lam)
        for tau in (0.1, 0.3, 0.5):
            for sel in itertools.combinations(range(n), k):
                sel = np.array(sel)
                # generic point of the family: rotate inside eigenspaces, then rotate outputs
                Rin = np.eye(n)
                for val in np.unique(lam):
                    idx = np.where(lam == val)[0]
                    Rin[np.ix_(idx, idx)] = rand_orth(idx.size)
                F0 = np.zeros((k, n)); F0[np.arange(k), sel] = 1.0
                F = rand_orth(k) @ F0 @ Rin.T
                M = F @ A @ F.T
                W = M @ F
                dW, dM = rhs(W, M, A, tau)
                assert norm(dW) + norm(dM) < 1e-10
                J = jacobian_complex_step(pack(W, M), k, n, A, tau)
                ev = eigvals(J)
                unsel = np.setdiff1d(np.arange(n), sel)
                # prediction
                h = 1 / tau - 2
                pred = []
                for a in range(k):
                    for b in range(a, k):
                        la, lb = lam[sel[a]], lam[sel[b]]
                        rr = la / lb + lb / la
                        tr = -4 - 1 / tau - h * rr
                        det = 4 / tau + 2 * h * (rr - 2)
                        pred += list(np.roots([1, -tr, det]))
                zeros_pred = k * (k - 1) // 2
                for i in sel:
                    for j in unsel:
                        val = 2 * (lam[j] / lam[i] - 1)
                        if abs(val) < 1e-12:
                            zeros_pred += 1
                        else:
                            pred.append(val)
                pred = np.array(pred, dtype=complex)
                centre_family = k * (k - 1) // 2 + sum(
                    int(np.sum(lam[sel] == val)) * (int(np.sum(lam == val)) - int(np.sum(lam[sel] == val)))
                    for val in np.unique(lam))
                tol = 1e-6
                nz = ev[np.abs(ev) > tol]
                nzero = ev.size - nz.size
                sv = svd(J, compute_uv=False)
                kernel = int(np.sum(sv < 1e-8))
                unstable = int(np.sum(nz.real > tol))
                unstable_pred = int(np.sum(pred.real > tol))
                # match multisets
                key = lambda z: (round(z.real, 6), round(abs(z.imag), 6))
                g = np.array(sorted(nz, key=key)); p = np.array(sorted(pred, key=key))
                mism = np.max(np.abs(g - p)) if g.size == p.size and g.size else (0.0 if g.size == p.size else np.inf)
                # compare up to conjugation ordering
                if np.isfinite(mism) and mism > 1e-5:
                    mism = max(np.min(np.abs(z - p)) for z in g)
                worst_spec = max(worst_spec, mism)
                ok = (nzero == zeros_pred == centre_family == kernel and unstable == unstable_pred
                      and mism < 1e-5 and np.all(np.abs(nz.real) > 1e-3))
                # unstable directions exist exactly when an unselected eigenvalue exceeds a
                # selected one; with an outer gap at k this singles out the top-k family
                dominated = bool(lam[sel].min() < lam[unsel].max())
                if dominated != (unstable > 0):
                    ok = False
                has_gap = np.sort(lam)[::-1][k - 1] > np.sort(lam)[::-1][k]
                if has_gap:
                    top = bool(lam[sel].min() > lam[unsel].max())
                    if top != (unstable == 0):
                        ok = False
                cases += 1
                if not ok:
                    bad.append((lam.tolist(), k, tau, sel.tolist(), nzero, zeros_pred, centre_family,
                                kernel, unstable, unstable_pred, mism))
    report("C5 Part III normal hyperbolicity of every equilibrium family", not bad,
           f"{cases - len(bad)}/{cases} equilibria: centre dim = family dim = kernel dim, "
           f"non-principal <=> unstable, spectrum mismatch {worst_spec:.1e}")
    for b in bad[:5]:
        print("     counterexample:", b)


# ----------------------------------------------------------------------------- C6
def principal_report(W, M, A, k):
    lam, V = eigh(A)
    top = V[:, -k:]
    F = inv(M) @ W
    orth = norm(F @ F.T - np.eye(k))
    leak = norm(F - F @ top @ top.T)
    c = 0.5 * (lam[-k] + lam[-k - 1])
    gap_ok = eigh(M)[0].min() > c
    return orth, leak, gap_ok


def check_global():
    configs = [(1, 3), (2, 3), (2, 5), (3, 6)]
    taus = [0.03, 0.2, 0.35, 0.5]
    fails = []
    runs = 0
    worst = 0.0
    for (k, n) in configs:
        for tau in taus:
            for trial in range(12):
                lam = np.sort(rng.uniform(0.4, 3.0, n))
                if trial % 3 == 1 and k >= 2:
                    lam[-1] = lam[-2]                       # repeated top eigenvalue
                if trial % 3 == 2 and n - k >= 2:
                    lam[0] = lam[1]                         # repeated bottom eigenvalue
                gap = lam[-k] - lam[-k - 1]
                if gap < 0.15:
                    lam[-k:] += 0.15
                    gap = lam[-k] - lam[-k - 1]
                O = rand_orth(n)
                A = O @ np.diag(lam) @ O.T
                W0 = rng.standard_normal((k, n)) * rng.uniform(0.2, 3.0)
                M0 = rand_spd(k, 0.1, 4.0)
                T = 60.0 / gap + 40.0
                sol = solve_ivp(lambda t, x: field_vec(x, k, n, A, tau), (0, T), pack(W0, M0),
                                method="LSODA", rtol=1e-9, atol=1e-11)
                runs += 1
                if not sol.success:
                    fails.append((k, n, tau, trial, "integrator")); continue
                W, M = unpack(sol.y[:, -1], k, n)
                dW, dM = rhs(W, M, A, tau)
                orth, leak, gap_ok = principal_report(W, M, A, k)
                res = max(norm(dW), norm(dM), orth, leak)
                worst = max(worst, res)
                if res > 1e-5 or not gap_ok:
                    fails.append((k, n, tau, trial, res, gap_ok))
    report("C6 random initial data reach a principal equilibrium", not fails,
           f"{runs - len(fails)}/{runs} runs; worst final residual {worst:.1e}")
    for f in fails[:5]:
        print("     failure:", f)


# ----------------------------------------------------------------------------- C7
def check_collapse_escape():
    k, n, r = 3, 5, 2
    q = k - r
    lam = np.array([3.0, 2.2, 1.5, 1.0, 0.6])
    A = np.diag(lam)
    ok_all = True
    lines = []
    for tau in (0.1, 0.3, 0.45):
        Q = rand_orth(k)
        X = rng.standard_normal((r, n)); B = rand_spd(r, 0.8, 1.5); D = rand_spd(q, 0.3, 0.6)
        Y0 = rng.standard_normal((q, n))
        for eps in (0.0, 1e-8):
            Qe = np.eye(k) if eps == 0.0 else Q      # exact zeros survive only in the block frame
            W0 = Qe @ np.vstack([X, eps * Y0])
            M0 = Qe @ np.block([[B, np.zeros((r, q))], [np.zeros((q, r)), D]]) @ Qe.T
            T = 12.0 if eps == 0.0 else 400.0
            sol = solve_ivp(lambda t, x: field_vec(x, k, n, A, tau), (0, T), pack(W0, M0),
                            method="DOP853" if eps == 0.0 else "LSODA", rtol=1e-10, atol=1e-300)
            W, M = unpack(sol.y[:, -1], k, n)
            mmin = eigh(M)[0].min()
            mins = [eigh(unpack(sol.y[:, i], k, n)[1])[0].min() for i in range(sol.y.shape[1])]
            if eps == 0.0:
                # exact invariant manifold: the q small eigenvalues decay like exp(-t/tau)
                pred = eigh(D)[0].min() * np.exp(-T / tau)
                good = abs(np.log(mmin / pred)) < 1e-3 and norm(W[r:, :]) == 0.0
                lines.append(f"tau={tau}: on the manifold lambda_min(M)(T={T:g}) = {mmin:.3e} "
                             f"(exp(-T/tau) law predicts {pred:.3e})")
            else:
                orth, leak, gap_ok = principal_report(W, M, A, k)
                good = mmin >= 2 * tau * lam.min() * 0.999 and gap_ok and leak < 1e-5
                lines.append(f"tau={tau}: eps=1e-8 off the manifold: dips to {min(mins):.2e}, "
                             f"returns to lambda_min(M) = {mmin:.4f} >= 2 tau l = {2 * tau * lam.min():.4f}, "
                             f"principal limit: {gap_ok and leak < 1e-5}")
            ok_all = ok_all and good
    report("C7 collapse manifold is invariant and repelling in the Y directions", ok_all, "")
    for ln in lines:
        print("     " + ln)


# ----------------------------------------------------------------------------- C8
def family_point(lam, k, sel):
    n = lam.size
    A = np.diag(lam)
    Rin = np.eye(n)
    for val in np.unique(lam):
        idx = np.where(lam == val)[0]
        Rin[np.ix_(idx, idx)] = rand_orth(idx.size)
    F0 = np.zeros((k, n)); F0[np.arange(k), np.array(sel)] = 1.0
    F = rand_orth(k) @ F0 @ Rin.T
    M = F @ A @ F.T
    return A, M @ F, M


def centre_projector(J, dim_c):
    """Spectral projector of J onto the dim_c eigenvalues closest to zero."""
    w, V = np.linalg.eig(J)
    order = np.argsort(np.abs(w))
    Vinv = inv(V)
    idx = order[:dim_c]
    return (V[:, idx] @ Vinv[idx, :]).real, np.abs(w[order[dim_c - 1]]) if dim_c else 0.0, \
        np.abs(w[order[dim_c]])


def check_point_limit():
    # (a) |Pi_c(z) f(z)| <= C |f(z)|^2 near every family
    worst_ratio = 0.0
    trend_ok = True
    cases = [([3.0, 2.0, 1.0], 2, (0, 1)), ([3.0, 2.0, 1.0], 2, (0, 2)), ([3.0, 2.0, 1.0], 2, (1, 2)),
             ([3.0, 3.0, 1.0], 1, (0,)), ([3.0, 3.0, 2.0, 2.0, 1.0], 3, (0, 2, 4)),
             ([4.0, 3.0, 2.0, 1.0], 2, (1, 3)), ([2.0, 2.0, 2.0, 1.0, 1.0], 3, (0, 1, 3))]
    for lam, k, sel in cases:
        lam = np.array(lam); n = lam.size
        for tau in (0.15, 0.5):
            A, W, M = family_point(lam, k, sel)
            x0 = pack(W, M)
            dim_c = k * (k - 1) // 2 + sum(
                int(np.sum(lam[list(sel)] == v)) * (int(np.sum(lam == v)) - int(np.sum(lam[list(sel)] == v)))
                for v in np.unique(lam))
            xi = rng.standard_normal(x0.size); xi /= norm(xi)
            ratios = []
            for delta in (1e-2, 1e-3, 1e-4):
                x = x0 + delta * xi
                v = field_vec(x, k, n, A, tau)
                J = jacobian_complex_step(x, k, n, A, tau)
                Pc, small, big = centre_projector(J, dim_c)
                assert small < 0.2 * big, "centre cluster not separated"
                ratios.append(norm(Pc @ v) / norm(v) ** 2 if dim_c else 0.0)
            worst_ratio = max(worst_ratio, max(ratios))
            # bounded ratio: must not blow up as delta -> 0
            if ratios[2] > 5 * ratios[0] + 1e-6:
                trend_ok = False
    report("C8 centre part of the velocity is O(|velocity|^2) near every family",
           trend_ok and worst_ratio < 1e3, f"max |Pi_c f|/|f|^2 = {worst_ratio:.2f}, stable as dist -> 0")

    # (b) orbits approaching saddle families: exponential speed decay and a single limit
    lines = []
    ok_all = True
    setups = [("k=2,n=4, top input column switched off", np.array([4.0, 3.0, 2.0, 1.0]), 2, [0]),
              ("k=1,n=3 repeated second eigenvalue, top off", np.array([3.0, 2.0, 2.0]), 1, [0]),
              ("k=2,n=5 repeated eigenvalues, two top columns off", np.array([5.0, 4.0, 3.0, 3.0, 1.0]), 2, [0, 1])]
    for name, lam, k, off in setups:
        n = lam.size
        A = np.diag(lam)
        for tau in (0.2, 0.5):
            W0 = rng.standard_normal((k, n)); W0[:, off] = 0.0
            M0 = rand_spd(k, 0.5, 2.0)
            T = 60.0
            sol = solve_ivp(lambda t, x: field_vec(x, k, n, A, tau), (0, T), pack(W0, M0),
                            method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
            ts = np.linspace(0, T, 2401)
            speed = np.array([norm(field_vec(sol.sol(t), k, n, A, tau)) for t in ts])
            W, M = unpack(sol.sol(T), k, n)
            exact_zero = norm(W[:, off]) == 0.0
            # saddle check: the limit has an unstable direction in the full system
            J = jacobian_complex_step(sol.sol(T), k, n, A, tau)
            unstable = int(np.sum(eigvals(J).real > 1e-6))
            ev = eigvals(J)
            rate_pred = np.max(ev.real[ev.real < -1e-6])          # slowest contracting rate
            # fit well above the ~1e-10 noise floor of the dense output
            win = (speed < 1e-3) & (speed > 1e-6)
            slope = np.polyfit(ts[win], np.log(speed[win]), 1)[0] if win.sum() > 5 else np.nan
            length_tail = getattr(np, "trapezoid", getattr(np, "trapz", None))(speed[ts >= T / 2], ts[ts >= T / 2])
            move = norm(sol.sol(T) - sol.sol(T / 2))
            good = (exact_zero and unstable > 0 and abs(slope - rate_pred) < 0.08 * abs(rate_pred)
                    and move < 1e-6 and speed[-1] < 1e-8)
            ok_all = ok_all and good
            lines.append(f"{name}, tau={tau}: saddle limit ({unstable} unstable directions), "
                         f"speed decays like exp({slope:.3f} t), linearization predicts {rate_pred:.3f}; "
                         f"|z(T)-z(T/2)| = {move:.1e}")
    report("C8 orbits approaching saddle families converge to one point at exponential speed", ok_all, "")
    for ln in lines:
        print("     " + ln)


# ----------------------------------------------------------------------------- C9
def H_energy(W, M, A, a):
    D = W @ W.T - M @ M
    return (0.5 * np.trace(M @ W @ A @ W.T) - 0.5 * np.trace(M @ M @ W @ W.T)
            + np.trace(M @ M @ M @ M) / 8 - a * np.sum(D * D))


def check_quartic_energy():
    worst_v = 0.0
    worst_h = 0.0
    neg = 0
    for trial in range(400):
        k = int(rng.integers(1, 5)); n = k + int(rng.integers(1, 4))
        tau = rng.uniform(0.02, 0.49)
        A = rand_spd(n, 0.2, 5.0)
        W = rng.standard_normal((k, n)) * rng.uniform(0.2, 3.0)
        if trial % 4 == 0:                      # badly conditioned feedback
            q = rand_orth(k)
            M = q @ np.diag(10.0 ** rng.uniform(-3, 1, k)) @ q.T
        else:
            M = rand_spd(k, 0.2, 3.0)
        P, Q = rhs(W, M, A, tau)                # dW/dt, dM/dt
        D = W @ W.T - M @ M
        Z = Q @ M + M @ Q
        for a in (1 / (4 * (1 - 2 * tau)), 0.0, 0.7):
            # directional derivative of the polynomial H_a along the field, by central differences
            scale = 1.0 / (1.0 + norm(P) + norm(Q))
            h = 1e-5 * scale
            num = (H_energy(W + h * P, M + h * Q, A, a) - H_energy(W - h * P, M - h * Q, A, a)) / (2 * h)
            formula = (0.5 * np.sum((M @ P) ** 2) + 0.5 * tau * np.trace(Q @ M @ Q @ M)
                       + 8 * a * np.sum(D * D) + (2 * a * (1 - 2 * tau) - 0.5) * np.trace(Z @ D))
            err = abs(num - formula) / (1 + abs(formula))
            if a == 1 / (4 * (1 - 2 * tau)):
                closed = (0.5 * np.sum((M @ P) ** 2) + 0.5 * tau * np.trace(Q @ M @ Q @ M)
                          + 2 / (1 - 2 * tau) * np.sum(D * D))
                err = max(err, abs(formula - closed) / (1 + abs(closed)))
                worst_v = max(worst_v, err)
                if closed < 0:
                    neg += 1
            else:
                worst_h = max(worst_h, err)
    report("C9 dV_tau/dt = |M dW|^2/2 + tau tr(dM M dM M)/2 + 2|D|^2/(1-2 tau)",
           worst_v < 1e-6 and neg == 0, f"max relative error {worst_v:.1e} over 400 states, no negative value")
    report("C9 derivative formula of H_a for general a", worst_h < 1e-6, f"max relative error {worst_h:.1e}")

    # gradient of V_tau vanishes at every equilibrium
    worst_g = 0.0
    for lam, k, sel in [([3.0, 2.0, 1.0], 2, (0, 1)), ([3.0, 2.0, 1.0], 2, (1, 2)),
                        ([3.0, 3.0, 2.0, 2.0, 1.0], 3, (0, 2, 4)), ([4.0, 3.0, 2.0, 1.0], 2, (1, 3))]:
        lam = np.array(lam); n = lam.size
        for tau in (0.1, 0.4):
            A, W, M = family_point(lam, k, sel)
            a = 1 / (4 * (1 - 2 * tau))
            x0 = pack(W, M)
            g = np.zeros(x0.size)
            h = 1e-6
            for i in range(x0.size):
                e = np.zeros(x0.size); e[i] = h
                Wp, Mp = unpack(x0 + e, k, n); Wm, Mm = unpack(x0 - e, k, n)
                g[i] = (H_energy(Wp, Mp, A, a) - H_energy(Wm, Mm, A, a)) / (2 * h)
            worst_g = max(worst_g, norm(g))
            val = H_energy(W, M, A, a)
            assert abs(val - np.sum(lam[list(sel)] ** 4) / 8) < 1e-9
    report("C9 grad V_tau = 0 and V_tau = sum(lambda^4)/8 at equilibria", worst_g < 1e-6,
           f"max gradient norm {worst_g:.1e}")


# ----------------------------------------------------------------------------- C10
def metric_form(W, M, tau, h1, h2):
    """B_z(h1, h2) for tangent vectors h = (P, Q), Q symmetric."""
    def defect(P, Q):
        return (2 * tau * (Q @ M + M @ Q) - (P @ W.T + W @ P.T)) / 4
    P1, Q1 = h1; P2, Q2 = h2
    return (0.5 * np.trace(M @ M @ P1 @ P2.T) + 0.5 * tau * np.trace(M @ Q1 @ M @ Q2)
            + 2 / (1 - 2 * tau) * np.trace(defect(P1, Q1) @ defect(P2, Q2)))


def metric_matrix(W, M, tau):
    k, n = W.shape
    d = k * n + k * (k + 1) // 2
    basis = []
    for i in range(d):
        e = np.zeros(d); e[i] = 1.0
        basis.append(unpack(e, k, n))
    G = np.zeros((d, d))
    for i in range(d):
        for j in range(d):
            G[i, j] = metric_form(W, M, tau, basis[i], basis[j])
    return G


def check_gradient_structure():
    worst_grad = 0.0
    worst_sym = 0.0
    min_eig = np.inf
    for _ in range(60):
        k = int(rng.integers(1, 4)); n = k + int(rng.integers(1, 3))
        tau = rng.uniform(0.03, 0.47)
        A = rand_spd(n, 0.3, 4.0)
        W = rng.standard_normal((k, n)) * rng.uniform(0.3, 2.0)
        M = rand_spd(k, 0.2, 3.0)
        a = 1 / (4 * (1 - 2 * tau))
        x0 = pack(W, M)
        G = metric_matrix(W, M, tau)
        worst_sym = max(worst_sym, norm(G - G.T) / norm(G))
        min_eig = min(min_eig, eigh((G + G.T) / 2)[0].min())
        f = field_vec(x0, k, n, A, tau)
        grad = np.zeros(x0.size)
        h = 1e-6
        for i in range(x0.size):
            e = np.zeros(x0.size); e[i] = h
            Wp, Mp = unpack(x0 + e, k, n); Wm, Mm = unpack(x0 - e, k, n)
            grad[i] = (H_energy(Wp, Mp, A, a) - H_energy(Wm, Mm, A, a)) / (2 * h)
        worst_grad = max(worst_grad, norm(grad - G @ f) / (1 + norm(grad)))
    report("C10 dV_tau(z)[h] = B_z(f(z), h) with B_z symmetric positive definite",
           worst_grad < 1e-6 and worst_sym < 1e-12 and min_eig > 0,
           f"max relative error {worst_grad:.1e}; smallest eigenvalue of the metric {min_eig:.2e}")

    worst_self = 0.0
    worst_imag = 0.0
    index_ok = True
    cases = 0
    for lam, k in [([3.0, 2.0, 1.0], 2), ([4.0, 3.0, 2.0, 1.0], 2), ([3.0, 3.0, 2.0, 2.0, 1.0], 3),
                   ([5.0, 4.0, 4.0, 4.0, 1.0], 2)]:
        lam = np.array(lam); n = lam.size
        for tau in (0.08, 0.25, 0.45):
            for sel in itertools.combinations(range(n), k):
                A, W, M = family_point(lam, k, sel)
                x0 = pack(W, M)
                J = jacobian_complex_step(x0, k, n, A, tau)
                G = metric_matrix(W, M, tau)
                GJ = G @ J
                worst_self = max(worst_self, norm(GJ - GJ.T) / (1 + norm(GJ)))
                ev = eigvals(J)
                worst_imag = max(worst_imag, np.max(np.abs(ev.imag)))
                hess_pos = int(np.sum(eigh((GJ + GJ.T) / 2)[0] > 1e-7))
                if hess_pos != int(np.sum(ev.real > 1e-7)):
                    index_ok = False
                cases += 1
    report("C10 at equilibria G J is symmetric (J self-adjoint for B_p), spectrum real",
           worst_self < 1e-9 and worst_imag < 1e-7 and index_ok,
           f"{cases} equilibria; asymmetry {worst_self:.1e}; max |Im| {worst_imag:.1e}; "
           f"unstable count = number of positive directions of the Hessian of V_tau")


# ----------------------------------------------------------------------------- C11
def check_endpoint_joint_volume():
    worst_div = 0.0
    worst_sq = 0.0
    worst_sec = 0.0
    min_margin = np.inf
    for _ in range(80):
        k = int(rng.integers(1, 4)); n = k + int(rng.integers(1, 4))
        A = rand_spd(n, 0.3, 4.0)
        ell = eigh(A)[0].min()
        R = rng.standard_normal((k, n)) * rng.uniform(0.3, 2.0)
        N = rand_spd(k, 0.2, 2.5)
        x0 = pack(R, N)

        def joint(x):
            Rm, Nm = unpack(x, k, n)
            Fm = inv(Nm) @ Rm
            return pack(Fm @ A, Fm @ A @ Fm.T)

        # divergence in the independent coordinates, plus the drift of log det N
        h = 1e-6
        div = 0.0
        for i in range(x0.size):
            e = np.zeros(x0.size); e[i] = h
            div += (joint(x0 + e)[i] - joint(x0 - e)[i]) / (2 * h)
        F = inv(N) @ R
        Q = F @ A @ F.T
        H = np.trace(inv(N))
        div_rho = div + np.trace(inv(N) @ Q)
        worst_div = max(worst_div, abs(div_rho - H * (np.trace(A) - np.trace(Q))) / (1 + abs(div_rho)))
        # two square identities and the lower bound
        C = R @ R.T - N @ N
        a = np.linalg.norm(C, 2) * rng.uniform(1.0, 2.0)
        B = a * inv(N) @ inv(N)
        G = F @ F.T
        S = np.eye(k) + B - G
        T = F.T @ (np.eye(k) - B) @ F
        e1 = norm(np.eye(n) - T - ((np.eye(n) - F.T @ F) @ (np.eye(n) - F.T @ F) + F.T @ S @ F))
        e2 = abs(k - np.trace(T) - (np.trace((np.eye(k) - G) @ (np.eye(k) - G)) + np.trace(G @ S)))
        worst_sq = max(worst_sq, e1, e2)
        Hprime = -np.trace(inv(N) @ inv(N) @ Q)
        margin = H * (np.trace(A) - np.trace(Q)) - (ell * (n - k) * H + a * H * Hprime)
        min_margin = min(min_margin, margin)
        # secant identity V(z2) - V(z1) = B(z1, z2)(z2 - z1)
        R2 = R + rng.standard_normal((k, n)); N2 = rand_spd(k, 0.2, 2.5)
        F2 = inv(N2) @ R2
        U = inv(N2) @ ((R2 - R) - (N2 - N) @ F)
        Gm = (F + F2) / 2
        e3 = norm(F2 @ A - F @ A - U @ A) + norm(F2 @ A @ F2.T - Q - (U @ A @ Gm.T + Gm @ A @ U.T))
        worst_sec = max(worst_sec, e3)
    report("C11 endpoint: div_rho = H (tr A - tr Q) for the density det N", worst_div < 1e-6,
           f"max relative error {worst_div:.1e} over 80 states")
    report("C11 endpoint: square identities, bound div_rho >= d H + a H H', secant identity",
           worst_sq < 1e-9 and min_margin > -1e-9 and worst_sec < 1e-9,
           f"identity residual {worst_sq:.1e}; smallest margin of the bound {min_margin:.2e}; secant residual {worst_sec:.1e}")


# ----------------------------------------------------------------------------- C12
def check_conditional_volume():
    # (a) two-solution balance  E' + 4E = 4 tr(Mbar D A D^T) + 2 (1 - 2 tau) |Y|^2
    worst_two = 0.0
    worst_inf = 0.0
    worst_tr = 0.0
    for _ in range(200):
        k = int(rng.integers(1, 4)); n = k + int(rng.integers(1, 4))
        tau = rng.uniform(0.02, 0.5)
        A = rand_spd(n, 0.3, 4.0)
        W1 = rng.standard_normal((k, n)); M1 = rand_spd(k, 0.2, 3.0)
        W2 = rng.standard_normal((k, n)); M2 = rand_spd(k, 0.2, 3.0)
        dW1, dM1 = rhs(W1, M1, A, tau); dW2, dM2 = rhs(W2, M2, A, tau)
        X = W2 - W1; Y = M2 - M1
        F1 = inv(M1) @ W1; F2 = inv(M2) @ W2
        D = F2 - F1; Mbar = (M1 + M2) / 2
        E = np.sum(X * X) - tau * np.sum(Y * Y)
        Edot = 2 * np.sum(X * (dW2 - dW1)) - 2 * tau * np.sum(Y * (dM2 - dM1))
        rhs_val = 4 * np.trace(Mbar @ D @ A @ D.T) + 2 * (1 - 2 * tau) * np.sum(Y * Y)
        worst_two = max(worst_two, abs(Edot + 4 * E - rhs_val) / (1 + abs(rhs_val)))
        # (b) infinitesimal form at (W1, M1) for a tangent vector (x, y)
        x = rng.standard_normal((k, n)); y = rng.standard_normal((k, k)); y = (y + y.T) / 2
        J = jacobian_complex_step(pack(W1, M1), k, n, A, tau)
        xd, yd = unpack(J @ pack(x, y), k, n)
        Dv = inv(M1) @ (x - y @ F1)
        lhs = 2 * np.sum(x * xd) - 2 * tau * np.sum(y * yd) + 4 * (np.sum(x * x) - tau * np.sum(y * y))
        rhs_inf = 4 * np.trace(M1 @ Dv @ A @ Dv.T) + 2 * (1 - 2 * tau) * np.sum(y * y)
        worst_inf = max(worst_inf, abs(lhs - rhs_inf) / (1 + abs(rhs_inf)))
        # (c) tr(B* B) = rank(Pi) tr(M^-1) for B(H) = M^{-1/2} H Pi, Pi = projector onto ker F
        _, sv, Vt = svd(F1)
        Pi = np.eye(n) - Vt[:k].T @ Vt[:k]
        Mih = np.real(sqrtm(inv(M1)))
        trBB = 0.0
        for i in range(k):
            for j in range(n):
                Hm = np.zeros((k, n)); Hm[i, j] = 1.0
                trBB += np.sum((Mih @ Hm @ Pi) ** 2)
        worst_tr = max(worst_tr, abs(trBB - (n - k) * np.trace(inv(M1))) / (1 + trBB))
    report("C12 two-solution balance E' + 4E = 4 tr(Mbar D A D^T) + 2(1-2 tau)|Y|^2", worst_two < 1e-9,
           f"max relative error {worst_two:.1e} over 200 pairs of states")
    report("C12 infinitesimal balance and tr(B*B) = (n-k) tr(M^-1)", worst_inf < 1e-9 and worst_tr < 1e-9,
           f"max relative errors {worst_inf:.1e} and {worst_tr:.1e}")

    # (d) along real trajectories, with the variational equation for a change of W_0 only
    lines = []
    ok_all = True
    for (k, n, tau, near_collapse) in [(2, 3, 0.5, False), (2, 3, 0.2, False), (2, 4, 0.35, False), (2, 3, 0.3, True)]:
        d = k * n
        ns = d + k * (k + 1) // 2
        lam = np.sort(rng.uniform(0.5, 3.0, n))
        A = np.diag(lam)
        ell = lam.min()
        W0 = rng.standard_normal((k, n)); M0 = rand_spd(k, 0.4, 2.0)
        if near_collapse:                               # second row of W almost zero in the frame of M
            M0 = np.diag([1.2, 0.5]); W0[1, :] *= 1e-3
        omega = np.array([1.0] * d + [1.0 if i == j else 2.0 for i, j in sym_coords(k)])

        def aug(t, v):
            z = v[:ns]; Phi = v[ns:ns + ns * d].reshape(ns, d)
            Jm = jacobian_complex_step(z, k, n, A, tau)
            return np.concatenate([field_vec(z, k, n, A, tau), (Jm @ Phi).ravel(), [np.trace(inv(unpack(z, k, n)[1]))]])

        Phi0 = np.zeros((ns, d)); Phi0[:d, :d] = np.eye(d)
        T = 6.0
        sol = solve_ivp(aug, (0, T), np.concatenate([pack(W0, M0), Phi0.ravel(), [0.0]]),
                        method="DOP853", rtol=1e-10, atol=1e-12, dense_output=True)
        worst_margin = np.inf
        worst_det = np.inf
        min_floor = np.inf
        for t in np.linspace(0.0, T, 61):
            v = sol.sol(t)
            z = v[:ns]; Phi = v[ns:ns + ns * d].reshape(ns, d); integral = v[-1]
            Wt, Mt = unpack(z, k, n)
            Xm = Phi[:d]; Ym = Phi[d:]
            wy = omega[d:]
            G = Xm.T @ Xm - tau * Ym.T @ (wy[:, None] * Ym)
            Jm = jacobian_complex_step(z, k, n, A, tau)
            dPhi = Jm @ Phi
            dG = Xm.T @ dPhi[:d] + dPhi[:d].T @ Xm - tau * (Ym.T @ (wy[:, None] * dPhi[d:]) + dPhi[d:].T @ (wy[:, None] * Ym))
            margin = np.trace(inv(G) @ dG) + 4 * d - 4 * ell * (n - k) * np.trace(inv(Mt))
            worst_margin = min(worst_margin, margin)
            min_floor = min(min_floor, eigh(G)[0].min() * np.exp(4 * t))
            logdet = np.log(abs(np.linalg.det(Xm)))
            worst_det = min(worst_det, logdet - (-2 * d * t + 2 * ell * (n - k) * integral))
        good = worst_margin > -1e-6 and worst_det > -1e-6 and min_floor > 1 - 1e-6
        ok_all = ok_all and good
        lines.append(f"k={k}, n={n}, tau={tau}{', near collapse' if near_collapse else ''}: "
                     f"min of (log det G)' + 4kn - 4 l (n-k) tr M^-1 = {worst_margin:.3f}; "
                     f"min of log|det X| minus its lower bound = {worst_det:.3f}; min eig of e^(4t) G = {min_floor:.3f}")
    report("C12 along trajectories: G >= e^(-4t) I, the log-det inequality and the bound on |det X|", ok_all, "")
    for ln in lines:
        print("     " + ln)


if __name__ == "__main__":
    np.set_printoptions(precision=4, suppress=True)
    check_part1()
    check_frames()
    check_fast_time()
    check_endpoint()
    check_equilibria()
    check_global()
    check_collapse_escape()
    check_point_limit()
    check_quartic_energy()
    check_gradient_structure()
    check_endpoint_joint_volume()
    check_conditional_volume()
    nfail = sum(1 for _, ok in RESULTS if not ok)
    print(f"\n{len(RESULTS) - nfail}/{len(RESULTS)} checks passed.")
    sys.exit(1 if nfail else 0)
