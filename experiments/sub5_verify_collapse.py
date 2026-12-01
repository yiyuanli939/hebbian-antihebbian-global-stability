"""Pure-Python (zero external dependencies) numerical verification of all identities,
ODEs, Jacobians, spectra, and collapsing trajectories for HebbianCollapseGeneralK.md.

Tests:
1. Global quartic Lyapunov function V_tau (Form 1 vs Form 2, exact dV_tau/dt,
   explicit global coercivity upper bound, and exact block dissipation identity
   D_k(W, M) = D_r(X, B) + D_q(Y, D) + cross terms >= D_r(X, B)).
2. Genuine nontrivial collapsing trajectories with Y(t) != 0 and rotating frame Q(t):
   - k=3, r=1, q=2, n=5 (repeated eigenvalues of A=[5,5,3,2,1], ill-conditioned 2x2 D)
   - k=4, r=2, q=2, n=6 (repeated eigenvalues of A=[6,4,4,2,2,1], 2x2 B and 2x2 D)
   Verifying: exact match of lifted parallel-frame ODE to physical (W, M) ODE,
   exact fast-time f_s equation, D_r(X, B) <= D_k(W, M) -> 0, active equilibrium
   convergence, constant-projector signed energies V_{1/2} <= 0, superexponential
   decay of Y and f, and convergence e^{t/tau} D(t) -> D_inf > 0.
3. Full central-difference numerical Jacobian of the extended fast-time vector field
   at boundary equilibria p_* = (Q_*, X_*, B_*, P_*, 0, 0), verifying all non-(f,f)
   blocks vanish, J_ff matches H -> P_*^{-1} H (2A - A Pi_*/tau), and exact unstable
   eigenvalue count q(n-r) (including repeated eigenvalues of A, B_*, and P_*).
4. Full central-difference numerical Jacobian of the physical ODE at interior
   equilibrium manifolds with repeated eigenvalues of A, verifying exact kernel
   dimension, semisimplicity of 0 (rank(J) == rank(J^2)), Hurwitz (T, N) blocks,
   and exact unstable eigenvalue count on non-principal families.
"""

import math
import random


# ---------------------------------------------------------------------------
# Pure-Python linear algebra primitives
# ---------------------------------------------------------------------------

def zeros(m, n):
    return [[0.0] * n for _ in range(m)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = 1.0
    return M


def mat_copy(A):
    return [row[:] for row in A]


def transpose(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_add(A, B, alpha=1.0, beta=1.0):
    m, n = len(A), len(A[0])
    return [[alpha * A[i][j] + beta * B[i][j] for j in range(n)] for i in range(m)]


def mat_scale(A, s):
    return [[s * x for x in row] for row in A]


def mat_mul(A, B):
    m, p, n = len(A), len(A[0]), len(B[0])
    C = zeros(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for k in range(p):
            aik = Ai[k]
            if aik != 0.0:
                Bk = B[k]
                for j in range(n):
                    Ci[j] += aik * Bk[j]
    return C


def mat_sym(A):
    n = len(A)
    return [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def frob_sq(A):
    return sum(x * x for row in A for x in row)


def frob_norm(A):
    return math.sqrt(frob_sq(A))


def frob_inner(A, B):
    m, n = len(A), len(A[0])
    return sum(A[i][j] * B[i][j] for i in range(m) for j in range(n))


def solve_linear(A, B):
    """Solve A X = B via Gaussian elimination with partial pivoting."""
    n = len(A)
    rhs_cols = len(B[0])
    M = [A[i][:] + B[i][:] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            raise ValueError("Singular matrix in solve_linear")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        row_c = M[col]
        for j in range(col, n + rhs_cols):
            row_c[j] /= diag
        for r in range(n):
            if r != col:
                f = M[r][col]
                if f != 0.0:
                    row_r = M[r]
                    for j in range(col, n + rhs_cols):
                        row_r[j] -= f * row_c[j]
    return [M[i][n:] for i in range(n)]


def mat_inv(A):
    return solve_linear(A, eye(len(A)))


def solve_sylvester_exact(B, C, RHS):
    """Solve B U + U C = RHS via exact Kronecker linear system (small r, q)."""
    r = len(B)
    q = len(C)
    N = r * q
    K = zeros(N, N)
    b = zeros(N, 1)
    for i in range(r):
        for j in range(q):
            row = i * q + j
            b[row][0] = RHS[i][j]
            for l in range(r):
                K[row][l * q + j] += B[i][l]
            for m in range(q):
                K[row][i * q + m] += C[m][j]
    x = solve_linear(K, b)
    return [[x[i * q + j][0] for j in range(q)] for i in range(r)]


def jacobi_eigh(A, max_sweeps=60, tol=1e-14):
    """Symmetric eigendecomposition A = V diag(vals) V^T, sorted DESCENDING."""
    n = len(A)
    S = mat_sym(A)
    V = eye(n)
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = S[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) > tol:
                    app = S[p][p]
                    aqq = S[q][q]
                    tau = (aqq - app) / (2.0 * apq)
                    t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    S[p][p] = app - t * apq
                    S[q][q] = aqq + t * apq
                    S[p][q] = S[q][p] = 0.0
                    for k in range(n):
                        if k != p and k != q:
                            skp, skq = S[k][p], S[k][q]
                            S[k][p] = S[p][k] = c * skp - s * skq
                            S[k][q] = S[q][k] = s * skp + c * skq
                    for k in range(n):
                        vkp, vkq = V[k][p], V[k][q]
                        V[k][p] = c * vkp - s * vkq
                        V[k][q] = s * vkp + c * vkq
        if max_off < tol:
            break
    vals = [S[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: vals[i], reverse=True)
    vals_s = [vals[i] for i in order]
    V_s = [[V[r][order[c]] for c in range(n)] for r in range(n)]
    return vals_s, V_s


def spd_power(A, p):
    vals, V = jacobi_eigh(A)
    n = len(A)
    D = zeros(n, n)
    for i in range(n):
        D[i][i] = vals[i] ** p
    return mat_sym(mat_mul(mat_mul(V, D), transpose(V)))


def mat_exp(A, terms=20):
    """Scaling-and-squaring Taylor matrix exponential (for small matrices)."""
    n = len(A)
    normA = frob_norm(A)
    s = max(0, int(math.ceil(math.log2(max(1.0, normA * 2.0)))))
    B = mat_scale(A, 1.0 / (2 ** s))
    res = eye(n)
    term = eye(n)
    for k in range(1, terms + 1):
        term = mat_scale(mat_mul(term, B), 1.0 / k)
        res = mat_add(res, term)
    for _ in range(s):
        res = mat_mul(res, res)
    return res


def random_orth(rng, n):
    """Random orthogonal matrix via Gram-Schmidt."""
    G = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    cols = []
    for j in range(n):
        v = [G[i][j] for i in range(n)]
        for u in cols:
            dot = sum(v[i] * u[i] for i in range(n))
            v = [v[i] - dot * u[i] for i in range(n)]
        nrm = math.sqrt(sum(x * x for x in v))
        cols.append([x / nrm for x in v])
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def random_spd(rng, n, scale=1.0, log_cond=1.5):
    Q = random_orth(rng, n)
    eigs = [scale * math.exp(rng.uniform(-log_cond, log_cond)) for _ in range(n)]
    D = zeros(n, n)
    for i in range(n):
        D[i][i] = eigs[i]
    return mat_sym(mat_mul(mat_mul(Q, D), transpose(Q)))


def matrix_rank(A, tol=1e-6):
    """Rank via Gaussian elimination with complete pivoting."""
    m, n = len(A), len(A[0])
    M = mat_copy(A)
    rank = 0
    for step in range(min(m, n)):
        best = 0.0
        pr, pc = step, step
        for r in range(step, m):
            for c in range(step, n):
                if abs(M[r][c]) > best:
                    best = abs(M[r][c])
                    pr, pc = r, c
        if best <= tol:
            break
        if pr != step:
            M[step], M[pr] = M[pr], M[step]
        if pc != step:
            for r in range(m):
                M[r][step], M[r][pc] = M[r][pc], M[r][step]
        piv = M[step][step]
        for r in range(step + 1, m):
            f = M[r][step] / piv
            if f != 0.0:
                for c in range(step, n):
                    M[r][c] -= f * M[step][c]
        rank += 1
    return rank


def qr_decomp(A):
    """Householder QR decomposition of square matrix A."""
    n = len(A)
    R = mat_copy(A)
    Q = eye(n)
    for k in range(n - 1):
        x = [R[i][k] for i in range(k, n)]
        norm_x = math.sqrt(sum(v * v for v in x))
        if norm_x < 1e-15:
            continue
        sign = 1.0 if x[0] >= 0 else -1.0
        u0 = x[0] + sign * norm_x
        v = [1.0] + [xi / u0 for xi in x[1:]]
        beta = 2.0 / sum(vi * vi for vi in v)
        # Apply to R from left
        for j in range(k, n):
            dot = sum(v[i - k] * R[i][j] for i in range(k, n))
            for i in range(k, n):
                R[i][j] -= beta * dot * v[i - k]
        # Apply to Q from right
        for i in range(n):
            dot = sum(Q[i][j] * v[j - k] for j in range(k, n))
            for j in range(k, n):
                Q[i][j] -= beta * dot * v[j - k]
    return Q, R


def general_eigvals(A, max_iter=400):
    """Real Schur form via shifted QR iteration; returns list of complex eigenvalues."""
    n = len(A)
    H = mat_copy(A)
    # Reduce to upper Hessenberg via Householder
    for k in range(n - 2):
        x = [H[i][k] for i in range(k + 1, n)]
        norm_x = math.sqrt(sum(v * v for v in x))
        if norm_x < 1e-15:
            continue
        sign = 1.0 if x[0] >= 0 else -1.0
        u0 = x[0] + sign * norm_x
        v = [1.0] + [xi / u0 for xi in x[1:]]
        beta = 2.0 / sum(vi * vi for vi in v)
        for j in range(k, n):
            dot = sum(v[i - (k + 1)] * H[i][j] for i in range(k + 1, n))
            for i in range(k + 1, n):
                H[i][j] -= beta * dot * v[i - (k + 1)]
        for i in range(n):
            dot = sum(H[i][j] * v[j - (k + 1)] for j in range(k + 1, n))
            for j in range(k + 1, n):
                H[i][j] -= beta * dot * v[j - (k + 1)]

    # Shifted QR iteration with deflation
    eigs = []
    m = n
    it = 0
    while m > 0 and it < max_iter * n:
        it += 1
        if m == 1:
            eigs.append(complex(H[0][0], 0.0))
            break
        # Check deflation at bottom
        if abs(H[m - 1][m - 2]) <= 1e-12 * (abs(H[m - 2][m - 2]) + abs(H[m - 1][m - 1]) + 1e-12):
            eigs.append(complex(H[m - 1][m - 1], 0.0))
            m -= 1
            continue
        if m == 2 or abs(H[m - 2][m - 3]) <= 1e-12 * (abs(H[m - 3][m - 3]) + abs(H[m - 2][m - 2]) + 1e-12):
            a, b = H[m - 2][m - 2], H[m - 2][m - 1]
            c, d = H[m - 1][m - 2], H[m - 1][m - 1]
            tr = a + d
            det = a * d - b * c
            disc = tr * tr - 4.0 * det
            if disc < 0.0:
                sq = math.sqrt(-disc)
                eigs.append(complex(0.5 * tr, 0.5 * sq))
                eigs.append(complex(0.5 * tr, -0.5 * sq))
                m -= 2
                continue
        # Wilkinson shift from bottom 2x2
        a, b = H[m - 2][m - 2], H[m - 2][m - 1]
        c, d = H[m - 1][m - 2], H[m - 1][m - 1]
        delta = 0.5 * (a - d)
        sgn = 1.0 if delta >= 0 else -1.0
        denom = abs(delta) + math.sqrt(delta * delta + b * c) if (delta * delta + b * c >= 0) else abs(delta) + 1.0
        mu = d - sgn * b * c / denom if abs(denom) > 1e-15 else d
        if it % 20 == 0:
            mu += 0.371 * (abs(a) + abs(d) + 1.0)
        sub = [[H[i][j] - (mu if i == j else 0.0) for j in range(m)] for i in range(m)]
        Q, R = qr_decomp(sub)
        Hnew = mat_mul(R, Q)
        for i in range(m):
            for j in range(m):
                H[i][j] = Hnew[i][j] + (mu if i == j else 0.0)
    # Collect any remaining blocks if max_iter reached
    if len(eigs) < n:
        i = 0
        while i < m:
            if i + 1 < m and abs(H[i + 1][i]) > 1e-8:
                a, b = H[i][i], H[i][i + 1]
                c, d = H[i + 1][i], H[i + 1][i + 1]
                tr, det = a + d, a * d - b * c
                disc = tr * tr - 4.0 * det
                if disc >= 0:
                    sq = math.sqrt(disc)
                    eigs.extend([complex(0.5 * (tr + sq), 0.0), complex(0.5 * (tr - sq), 0.0)])
                else:
                    sq = math.sqrt(-disc)
                    eigs.extend([complex(0.5 * tr, 0.5 * sq), complex(0.5 * tr, -0.5 * sq)])
                i += 2
            else:
                eigs.append(complex(H[i][i], 0.0))
                i += 1
    return eigs


# ---------------------------------------------------------------------------
# Hebbian/anti-Hebbian ODE, V_tau, block dissipation, fast-time blowup
# ---------------------------------------------------------------------------

def rhs_W(A, W, M):
    F = solve_linear(M, W)
    return mat_add(mat_mul(F, A), W, 2.0, -2.0)


def rhs_M(tau, A, W, M):
    F = solve_linear(M, W)
    FAF = mat_mul(mat_mul(F, A), transpose(F))
    return mat_sym(mat_add(FAF, M, 1.0 / tau, -1.0 / tau))


def V_tau_form1(tau, A, W, M):
    WT = transpose(W)
    WWT = mat_mul(W, WT)
    M2 = mat_mul(M, M)
    M4 = mat_mul(M2, M2)
    W2 = (
        0.5 * trace(mat_mul(mat_mul(M, W), mat_mul(A, WT)))
        - 0.5 * trace(mat_mul(M2, WWT))
        + 0.125 * trace(M4)
    )
    D = mat_add(WWT, M2, 1.0, -1.0)
    return W2 - (1.0 / (4.0 * (1.0 - 2.0 * tau))) * frob_sq(D)


def V_tau_form2(tau, A, W, M):
    WT = transpose(W)
    WWT = mat_mul(W, WT)
    M2 = mat_mul(M, M)
    C = mat_add(WWT, M2, 1.0, -2.0 * tau)
    return (
        0.5 * trace(mat_mul(mat_mul(M, W), mat_mul(A, WT)))
        - (1.0 / (4.0 * (1.0 - 2.0 * tau))) * frob_sq(C)
        - ((1.0 + 4.0 * tau) / 8.0) * frob_sq(M2)
    )


def dissipation(tau, A, W, M):
    P = rhs_W(A, W, M)
    Q = rhs_M(tau, A, W, M)
    D = mat_add(mat_mul(W, transpose(W)), mat_mul(M, M), 1.0, -1.0)
    t1 = 0.5 * frob_sq(mat_mul(M, P))
    t2 = 0.5 * tau * trace(mat_mul(mat_mul(Q, M), mat_mul(Q, M)))
    t3 = (2.0 / (1.0 - 2.0 * tau)) * frob_sq(D)
    return t1 + t2 + t3


def coercivity_C0(k, h, tau):
    return (
        2.0 * (h ** 4) * ((1.0 - 2.0 * tau) ** 2) * k / (1.0 + 4.0 * tau)
        + 3456.0 * (tau ** 4) * (h ** 4) * k / ((1.0 + 4.0 * tau) ** 3)
    )


def fast_time_rhs(tau, A, Q, X, B, P, d, f):
    """Exact fast-time ODE in (Q, X, B, P, d, f) with ds = dt / d."""
    r, n = len(X), len(X[0])
    q = len(f)
    k = r + q
    Binv_X = solve_linear(B, X)
    rhs_sylv = mat_scale(mat_mul(mat_mul(Binv_X, A), transpose(f)), 1.0 / tau)
    # B U - d U P = rhs_sylv  <=>  B U + U (-d P) = rhs_sylv
    U = solve_sylvester_exact(B, mat_scale(P, -d), rhs_sylv)

    Omega = zeros(k, k)
    for i in range(r):
        for j in range(q):
            Omega[i][r + j] = -U[i][j]
            Omega[r + j][i] = U[i][j]

    Q_s = mat_scale(mat_mul(Q, Omega), d)
    UPf = mat_mul(U, mat_mul(P, f))
    X_s = mat_scale(
        mat_add(mat_add(mat_mul(Binv_X, A), X, 2.0, -2.0), UPf, 1.0, d),
        d,
    )
    B_s = mat_sym(
        mat_scale(
            mat_add(mat_mul(mat_mul(Binv_X, A), transpose(Binv_X)), B, 1.0, -1.0),
            d / tau,
        )
    )

    fAf = mat_sym(mat_mul(mat_mul(f, A), transpose(f)))
    tr_fAf = trace(fAf)
    d_s = (d / tau) * (tr_fAf - d)
    P_s = mat_sym(mat_scale(mat_add(fAf, P, 1.0, -tr_fAf), 1.0 / tau))

    inner = mat_add(
        mat_add(mat_mul(f, A), mat_mul(transpose(U), X), 2.0, -1.0),
        mat_mul(fAf, f),
        1.0,
        -1.0 / tau,
    )
    f_s = mat_add(solve_linear(P, inner), f, 1.0, (1.0 / tau - 2.0) * d)
    return Q_s, X_s, B_s, P_s, d_s, f_s, U


# ---------------------------------------------------------------------------
# Test 1: Global V_tau identities, coercivity, and block dissipation
# ---------------------------------------------------------------------------

def test_1_lyapunov_and_block_dissipation():
    print("=== Test 1: Global V_tau identities, coercivity, and block dissipation ===")
    rng = random.Random(42)
    max_form_err = 0.0
    max_deriv_err = 0.0
    max_coerc_viol = -1e100
    max_block_id_err = 0.0
    min_block_margin = 1e100

    for _ in range(60):
        k = rng.randint(2, 5)
        n = rng.randint(k + 1, k + 3)
        r = rng.randint(1, k - 1)
        tau = rng.uniform(0.03, 0.47)
        scale = 10.0 ** rng.uniform(-1.0, 1.0)

        A = random_spd(rng, n, scale=1.0, log_cond=1.5)
        A_eigs, _ = jacobi_eigh(A)
        h = A_eigs[0]
        W = [[rng.gauss(0.0, scale) for _ in range(n)] for _ in range(k)]
        M = random_spd(rng, k, scale=scale, log_cond=1.5)

        v1 = V_tau_form1(tau, A, W, M)
        v2 = V_tau_form2(tau, A, W, M)
        max_form_err = max(max_form_err, abs(v1 - v2) / (1.0 + abs(v1)))

        C = mat_add(mat_mul(W, transpose(W)), mat_mul(M, M), 1.0, -2.0 * tau)
        M2 = mat_mul(M, M)
        rhs_bound = (
            coercivity_C0(k, h, tau)
            - (1.0 / (8.0 * (1.0 - 2.0 * tau))) * frob_sq(C)
            - ((1.0 + 4.0 * tau) / 16.0) * frob_sq(M2)
        )
        max_coerc_viol = max(max_coerc_viol, v1 - rhs_bound)

        P = rhs_W(A, W, M)
        Q_m = rhs_M(tau, A, W, M)
        m_eigs, evecs = jacobi_eigh(M)
        eps = 1e-7 * min(1.0, m_eigs[-1] / (1.0 + frob_norm(Q_m)))
        dv_num = (
            V_tau_form1(tau, A, mat_add(W, P, 1.0, eps), mat_add(M, Q_m, 1.0, eps))
            - V_tau_form1(tau, A, mat_add(W, P, 1.0, -eps), mat_add(M, Q_m, 1.0, -eps))
        ) / (2.0 * eps)
        dv_ana = dissipation(tau, A, W, M)
        max_deriv_err = max(max_deriv_err, abs(dv_num - dv_ana) / (1.0 + abs(dv_ana)))

        # Block dissipation exact identity
        M_rot = mat_mul(mat_mul(transpose(evecs), M), evecs)
        B = mat_sym([[M_rot[i][j] for j in range(r)] for i in range(r)])
        D_blk = mat_sym([[M_rot[r + i][r + j] for j in range(k - r)] for i in range(k - r)])
        W_rot = mat_mul(transpose(evecs), W)
        X = W_rot[:r]
        Y = W_rot[r:]

        D_k = dissipation(tau, A, W, M)
        D_r = dissipation(tau, A, X, B)
        D_q = dissipation(tau, A, Y, D_blk)
        B_mh = spd_power(B, -0.5)
        D_mh = spd_power(D_blk, -0.5)
        cross_t2 = (1.0 / tau) * frob_sq(mat_mul(mat_mul(B_mh, X), mat_mul(A, mat_mul(transpose(Y), D_mh))))
        cross_t3 = (4.0 / (1.0 - 2.0 * tau)) * frob_sq(mat_mul(X, transpose(Y)))
        D_k_recon = D_r + D_q + cross_t2 + cross_t3
        max_block_id_err = max(max_block_id_err, abs(D_k - D_k_recon) / (1.0 + abs(D_k)))
        min_block_margin = min(min_block_margin, D_k - D_r)

    print(f"  max |V_form1 - V_form2| rel err : {max_form_err:.3e}")
    print(f"  max |dV_num - dV_ana|  rel err  : {max_deriv_err:.3e}")
    print(f"  max coercivity violation (<=0)  : {max_coerc_viol:.3e}")
    print(f"  max block identity rel err      : {max_block_id_err:.3e}")
    print(f"  min (D_k - D_r) (>=0)           : {min_block_margin:.3e}")
    assert max_form_err < 1e-12
    assert max_deriv_err < 1e-6
    assert max_coerc_viol <= 1e-10
    assert max_block_id_err < 1e-12
    assert min_block_margin >= -1e-12
    print("  PASSED!\n")


# ---------------------------------------------------------------------------
# Test 2: Nontrivial collapsing trajectories (RK4)
# ---------------------------------------------------------------------------

def rk4_step(f, t, y, dt):
    k1 = f(t, y)
    k2 = f(t + 0.5 * dt, [yi + 0.5 * dt * k1i for yi, k1i in zip(y, k1)])
    k3 = f(t + 0.5 * dt, [yi + 0.5 * dt * k2i for yi, k2i in zip(y, k2)])
    k4 = f(t + dt, [yi + dt * k3i for yi, k3i in zip(y, k3)])
    return [yi + (dt / 6.0) * (k1i + 2.0 * k2i + 2.0 * k3i + k4i)
            for yi, k1i, k2i, k3i, k4i in zip(y, k1, k2, k3, k4)]


def flatten(M):
    return [x for row in M for x in row]


def unflatten(v, m, n):
    return [v[i * n : (i + 1) * n] for i in range(m)]


def test_2_collapsing_trajectories():
    print("=== Test 2: Nontrivial collapsing trajectories (k=3 r=1 q=2 & k=4 r=2 q=2) ===")
    cases = [
        dict(
            name="k=3, r=1, q=2, n=5 (repeated A=[5,5,3,2,1], ill-cond 2x2 D)",
            k=3, r=1, n=5, tau=0.30,
            A_eigs=[5.0, 5.0, 3.0, 2.0, 1.0],
            sel_idx=[0],
            t_split=0.15, t_end=1.45, seed=101,
        ),
        dict(
            name="k=4, r=2, q=2, n=6 (repeated A=[6,4,4,2,2,1], 2x2 B & 2x2 D saddle)",
            k=4, r=2, n=6, tau=0.35,
            A_eigs=[6.0, 4.0, 4.0, 2.0, 2.0, 1.0],
            sel_idx=[1, 2],
            t_split=0.20, t_end=1.80, seed=202,
        ),
    ]

    for cfg in cases:
        print(f"  -- {cfg['name']} --")
        rng = random.Random(cfg["seed"])
        k, r, n, tau = cfg["k"], cfg["r"], cfg["n"], cfg["tau"]
        q = k - r

        # Use diagonal A so unselected columns stay EXACTLY 0.0 in IEEE 754 (no roundoff escape
        # along the superexponentially unstable transverse directions!), while M0 is a dense
        # generic non-commuting SPD matrix and ALL k rows of W0 are nonzero (so Y(0) != 0,
        # U(t) != 0, and the parallel frame Q(t) rotates nontrivially).
        A = zeros(n, n)
        A_half = zeros(n, n)
        for i in range(n):
            A[i][i] = cfg["A_eigs"][i]
            A_half[i][i] = math.sqrt(cfg["A_eigs"][i])
        max_A = max(cfg["A_eigs"])

        W0 = zeros(k, n)
        for i in range(k):
            for idx_pos, col in enumerate(cfg["sel_idx"]):
                val = rng.gauss(0.0, 0.9)
                if i == idx_pos:
                    val += 2.0
                W0[i][col] = val

        # Generic non-commuting SPD M0 with ill-conditioned small eigenvalues
        Qm = random_orth(rng, k)
        m_eigs = [2.2 + 0.6 * i for i in range(r)] + [0.18 * (3.5 ** j) for j in range(q)]
        DM0 = zeros(k, k)
        for i in range(k):
            DM0[i][i] = m_eigs[i]
        M0 = mat_sym(mat_mul(mat_mul(Qm, DM0), transpose(Qm)))

        def pack_phys(W, M):
            return flatten(W) + flatten(M)

        def unpack_phys(y):
            W = unflatten(y[: k * n], k, n)
            M = mat_sym(unflatten(y[k * n :], k, k))
            return W, M

        def ode_phys(t_cur, y):
            W, M = unpack_phys(y)
            return pack_phys(rhs_W(A, W, M), rhs_M(tau, A, W, M))

        # Adaptive stability-safe RK4 step dt <= c * lambda_min(M) / (max_A / tau)
        def choose_dt(M_cur, rem):
            m_min = jacobi_eigh(M_cur)[0][-1]
            dt_stab = 0.12 * m_min / (max_A / tau)
            return min(rem, 2e-3, dt_stab)

        # Integrate physical ODE up to t_split
        y_phys = pack_phys(W0, M0)
        t = 0.0
        while t < cfg["t_split"] - 1e-12:
            _, M_cur = unpack_phys(y_phys)
            dt = choose_dt(M_cur, cfg["t_split"] - t)
            y_phys = rk4_step(ode_phys, t, y_phys, dt)
            t += dt

        # Initialize Kato parallel frame at t = t_split
        W_s, M_s = unpack_phys(y_phys)
        ev0, Q0 = jacobi_eigh(M_s)
        M_rot0 = mat_mul(mat_mul(transpose(Q0), M_s), Q0)
        B0 = mat_sym([[M_rot0[i][j] for j in range(r)] for i in range(r)])
        D0 = mat_sym([[M_rot0[r + i][r + j] for j in range(q)] for i in range(q)])
        W_rot0 = mat_mul(transpose(Q0), W_s)
        X0, Y0 = W_rot0[:r], W_rot0[r:]
        print(f"     at t_split={t:.2f}: M eigs={[round(x, 5) for x in ev0]}, ||Y0||={frob_norm(Y0):.4e}")

        def pack_lift(Q, X, B, D, Y):
            return flatten(Q) + flatten(X) + flatten(B) + flatten(D) + flatten(Y)

        def unpack_lift(z):
            o = 0
            Q = unflatten(z[o : o + k * k], k, k); o += k * k
            X = unflatten(z[o : o + r * n], r, n); o += r * n
            B = mat_sym(unflatten(z[o : o + r * r], r, r)); o += r * r
            D = mat_sym(unflatten(z[o : o + q * q], q, q)); o += q * q
            Y = unflatten(z[o : o + q * n], q, n)
            return Q, X, B, D, Y

        def ode_lift(t_cur, z):
            Q, X, B, D, Y = unpack_lift(z)
            d = trace(D)
            P = mat_scale(D, 1.0 / d)
            f = solve_linear(D, Y)
            Q_s, X_s, B_s, P_s, d_s, f_s, U = fast_time_rhs(tau, A, Q, X, B, P, d, f)
            Q_t = mat_scale(Q_s, 1.0 / d)
            X_t = mat_scale(X_s, 1.0 / d)
            B_t = mat_scale(B_s, 1.0 / d)
            D_t = mat_sym(mat_add(mat_mul(mat_mul(f, A), transpose(f)), D, 1.0 / tau, -1.0 / tau))
            Y_t = mat_add(mat_add(mat_mul(f, A), Y, 2.0, -2.0), mat_mul(transpose(U), X), 1.0, -1.0)
            return pack_lift(Q_t, X_t, B_t, D_t, Y_t)

        # Integrate BOTH physical and lifted ODEs simultaneously from t_split to t_end
        z_lift = pack_lift(Q0, X0, B0, D0, Y0)
        max_recon_err = 0.0
        max_fs_err = 0.0
        max_block_viol = -1e100
        samples = []
        next_sample_t = t

        def record_sample(t_cur):
            nonlocal max_recon_err, max_fs_err, max_block_viol
            Wp, Mp = unpack_phys(y_phys)
            Q, X, B, D, Y = unpack_lift(z_lift)
            W_rec = mat_mul(Q, X + Y)
            BD = zeros(k, k)
            for i in range(r):
                for j in range(r):
                    BD[i][j] = B[i][j]
            for i in range(q):
                for j in range(q):
                    BD[r + i][r + j] = D[i][j]
            M_rec = mat_mul(mat_mul(Q, BD), transpose(Q))
            max_recon_err = max(
                max_recon_err,
                frob_norm(mat_add(Wp, W_rec, 1.0, -1.0)) + frob_norm(mat_add(Mp, M_rec, 1.0, -1.0)),
            )

            d = trace(D)
            P = mat_scale(D, 1.0 / d)
            f = solve_linear(D, Y)
            Q_s, X_s, B_s, P_s, d_s, f_s, U = fast_time_rhs(tau, A, Q, X, B, P, d, f)
            D_t = mat_sym(mat_add(mat_mul(mat_mul(f, A), transpose(f)), D, 1.0 / tau, -1.0 / tau))
            Y_t = mat_add(mat_add(mat_mul(f, A), Y, 2.0, -2.0), mat_mul(transpose(U), X), 1.0, -1.0)
            f_t_dir = solve_linear(D, mat_add(Y_t, mat_mul(D_t, f), 1.0, -1.0))
            max_fs_err = max(
                max_fs_err,
                frob_norm(mat_add(f_s, f_t_dir, 1.0, -d)) / (1.0 + frob_norm(f_s)),
            )

            Dr = dissipation(tau, A, X, B)
            Dk = dissipation(tau, A, Wp, Mp)
            max_block_viol = max(max_block_viol, Dr - Dk)
            samples.append((t_cur, Q, X, B, D, Y, f, Dr, Dk))

        record_sample(t)
        next_sample_t = t + 0.05
        while t < cfg["t_end"] - 1e-12:
            _, M_cur = unpack_phys(y_phys)
            dt = choose_dt(M_cur, min(cfg["t_end"] - t, max(1e-6, next_sample_t - t)))
            y_phys = rk4_step(ode_phys, t, y_phys, dt)
            z_lift = rk4_step(ode_lift, t, z_lift, dt)
            t += dt
            if t >= next_sample_t - 1e-9 or t >= cfg["t_end"] - 1e-9:
                record_sample(t)
                next_sample_t = t + 0.05

        # Check endpoint equilibrium, signed energy V_{1/2} <= 0, superexponential decay, D_inf > 0
        t_end, Q_e, X_e, B_e, D_e, Y_e, f_e, Dr_e, _ = samples[-1]
        F_star = solve_linear(B_e, X_e)
        Pi_star = mat_sym(mat_mul(transpose(F_star), F_star))
        P_plus = mat_add(eye(n), Pi_star, 1.0, -1.0)
        P_minus = Pi_star

        V_half_max_late = -1e100
        for s_item in samples[len(samples) // 2 :]:
            Y_cur = s_item[5]
            Z = mat_mul(Y_cur, A_half)
            a_val = frob_sq(mat_mul(Z, P_plus))
            b_val = frob_sq(mat_mul(Z, P_minus))
            V_half_max_late = max(V_half_max_late, a_val - 0.5 * b_val)

        D_scaled_end = mat_scale(D_e, math.exp(t_end / tau))
        t_prev, _, _, _, D_prev, _, _, _, _ = samples[-4]
        D_scaled_prev = mat_scale(D_prev, math.exp(t_prev / tau))
        D_scaled_drift = frob_norm(mat_add(D_scaled_end, D_scaled_prev, 1.0, -1.0)) / frob_norm(D_scaled_end)
        D_inf_eigs, _ = jacobi_eigh(D_scaled_end)
        P_e = mat_scale(D_e, 1.0 / trace(D_e))
        P_eigs, _ = jacobi_eigh(P_e)
        Q_rot_total = frob_norm(mat_add(Q_e, Q0, 1.0, -1.0))

        print(f"     total ||Q_end - Q_split||       : {Q_rot_total:.4e} (nontrivial frame rotation!)")
        print(f"     max lifted-to-phys recon err    : {max_recon_err:.3e}")
        print(f"     max fast-time f_s eq rel err    : {max_fs_err:.3e}")
        print(f"     max (D_r - D_k) (<= 0)          : {max_block_viol:.3e}")
        print(f"     D_r: {samples[0][7]:.3e} -> {Dr_e:.3e}")
        print(f"     ||Y||: {frob_norm(samples[0][5]):.3e} -> {frob_norm(Y_e):.3e}")
        print(f"     ||f||: {frob_norm(samples[0][6]):.3e} -> {frob_norm(f_e):.3e}")
        print(f"     max late V_{{1/2}} (<= 0)        : {V_half_max_late:.3e}")
        print(f"     e^{{t/tau}} D tail drift={D_scaled_drift:.3e}, D_inf eigs={[round(x, 4) for x in D_inf_eigs]}, P_* eigs={[round(x, 4) for x in P_eigs]}")

        assert max_recon_err < 1e-8
        assert max_fs_err < 1e-12
        assert max_block_viol <= 1e-11
        assert Dr_e < samples[0][7] * 0.05
        assert frob_norm(Y_e) < 1e-20
        assert frob_norm(f_e) < 1e-18
        assert V_half_max_late <= 1e-14
        assert D_scaled_drift < 1e-9
        assert D_inf_eigs[-1] > 0.0
    print("  PASSED!\n")


# ---------------------------------------------------------------------------
# Basis helpers for tangent spaces of O(k), Sym(r), Sym_0(q)
# ---------------------------------------------------------------------------

def sym_basis(m, traceless=False):
    mats = []
    s2 = 1.0 / math.sqrt(2.0)
    for i in range(m):
        for j in range(i + 1, m):
            E = zeros(m, m)
            E[i][j] = E[j][i] = s2
            mats.append(E)
    if not traceless:
        for i in range(m):
            E = zeros(m, m)
            E[i][i] = 1.0
            mats.append(E)
    else:
        for i in range(m - 1):
            E = zeros(m, m)
            v = [1.0] * (i + 1) + [-(i + 1.0)] + [0.0] * (m - i - 2)
            nrm = math.sqrt(sum(x * x for x in v))
            for idx, x in enumerate(v):
                E[idx][idx] = x / nrm
            mats.append(E)
    return mats


def skew_basis(m):
    mats = []
    s2 = 1.0 / math.sqrt(2.0)
    for i in range(m):
        for j in range(i + 1, m):
            E = zeros(m, m)
            E[i][j] = s2
            E[j][i] = -s2
            mats.append(E)
    return mats


def lincomb(coeffs, basis, m):
    M = zeros(m, m)
    for c, E in zip(coeffs, basis):
        if c != 0.0:
            for i in range(m):
                for j in range(m):
                    M[i][j] += c * E[i][j]
    return M


# ---------------------------------------------------------------------------
# Test 3: Full numerical Jacobian of fast-time ODE at d=0, f=0
# ---------------------------------------------------------------------------

def test_3_fast_time_boundary_jacobian():
    print("=== Test 3: Full numerical Jacobian of fast-time ODE at d=0, f=0 ===")
    rng = random.Random(303)
    configs = [
        (2, 1, 3, 0.25, [5.0, 2.0, 1.0], [1]),
        (3, 1, 5, 0.30, [5.0, 5.0, 3.0, 2.0, 1.0], [0]),
        (4, 2, 6, 0.40, [6.0, 4.0, 4.0, 2.0, 2.0, 1.0], [1, 3]),
        (4, 2, 6, 0.15, [4.0, 4.0, 4.0, 4.0, 1.0, 1.0], [0, 1]),
    ]

    for k, r, n, tau, A_eigs, sel_idx in configs:
        q = k - r
        Qa = random_orth(rng, n)
        DA = zeros(n, n)
        for i in range(n):
            DA[i][i] = A_eigs[i]
        A = mat_sym(mat_mul(mat_mul(Qa, DA), transpose(Qa)))

        R_out = random_orth(rng, r)
        V_sel_T = [[Qa[j][i] for j in range(n)] for i in sel_idx]  # r x n
        F_star = mat_mul(R_out, V_sel_T)
        B_star = mat_sym(mat_mul(mat_mul(F_star, A), transpose(F_star)))
        X_star = mat_mul(B_star, F_star)
        Pi_star = mat_sym(mat_mul(transpose(F_star), F_star))

        Q_star = random_orth(rng, k)
        P_star = random_spd(rng, q, scale=1.0, log_cond=2.0)
        P_star = mat_scale(P_star, 1.0 / trace(P_star))

        b_Q = skew_basis(k)
        b_B = sym_basis(r, traceless=False)
        b_P = sym_basis(q, traceless=True)
        dim_Q, dim_X, dim_B, dim_P, dim_d, dim_f = (
            len(b_Q), r * n, len(b_B), len(b_P), 1, q * n
        )
        dim_tot = dim_Q + dim_X + dim_B + dim_P + dim_d + dim_f
        dim_non_f = dim_tot - dim_f

        def eval_tangent(vec):
            o = 0
            cQ = vec[o : o + dim_Q]; o += dim_Q
            cX = vec[o : o + dim_X]; o += dim_X
            cB = vec[o : o + dim_B]; o += dim_B
            cP = vec[o : o + dim_P]; o += dim_P
            cd = vec[o]; o += 1
            cf = vec[o : o + dim_f]

            Theta = lincomb(cQ, b_Q, k)
            Q = mat_mul(Q_star, mat_exp(Theta))
            X = mat_add(X_star, unflatten(cX, r, n))
            B = mat_add(B_star, lincomb(cB, b_B, r))
            P = mat_add(P_star, lincomb(cP, b_P, q))
            f = unflatten(cf, q, n)

            Q_s, X_s, B_s, P_s, d_s, f_s, _ = fast_time_rhs(tau, A, Q, X, B, P, cd, f)
            Omega_s = mat_mul(transpose(Q), Q_s)
            out_Q = [frob_inner(Omega_s, E) for E in b_Q]
            out_X = flatten(X_s)
            out_B = [frob_inner(B_s, E) for E in b_B]
            out_P = [frob_inner(P_s, E) for E in b_P]
            out_d = [d_s]
            out_f = flatten(f_s)
            return out_Q + out_X + out_B + out_P + out_d + out_f

        assert math.sqrt(sum(x * x for x in eval_tangent([0.0] * dim_tot))) < 1e-13

        eps = 1e-6
        J = zeros(dim_tot, dim_tot)
        for j in range(dim_tot):
            vp = [0.0] * dim_tot
            vm = [0.0] * dim_tot
            vp[j] = eps
            vm[j] = -eps
            fp = eval_tangent(vp)
            fm = eval_tangent(vm)
            for i in range(dim_tot):
                J[i][j] = (fp[i] - fm[i]) / (2.0 * eps)

        # Analytic J_ff: row-major vec(P_*^{-1} H L_*) = (P_*^{-1} \otimes L_*^T) vec(H)
        L_star = mat_sym(mat_add(A, mat_mul(A, Pi_star), 2.0, -1.0 / tau))
        Pinv = mat_inv(P_star)
        J_ff_ana = zeros(dim_f, dim_f)
        for a in range(q):
            for b in range(n):
                row = a * n + b
                for c in range(q):
                    for d_idx in range(n):
                        col = c * n + d_idx
                        J_ff_ana[row][col] = Pinv[a][c] * L_star[d_idx][b]

        J_ff_num = [[J[dim_non_f + i][dim_non_f + j] for j in range(dim_f)] for i in range(dim_f)]
        non_ff_sq = 0.0
        for i in range(dim_tot):
            for j in range(dim_tot):
                if i < dim_non_f or j < dim_non_f:
                    non_ff_sq += J[i][j] ** 2
        non_ff_norm = math.sqrt(non_ff_sq)
        ff_err = frob_norm(mat_add(J_ff_num, J_ff_ana, 1.0, -1.0)) / (1.0 + frob_norm(J_ff_ana))

        # J_ff_ana is real symmetric! Use Jacobi eigensolver on symmetrized J_ff_num (and verify symmetry!)
        sym_err = frob_norm(mat_add(J_ff_num, transpose(J_ff_num), 1.0, -1.0))
        eigs_ff, _ = jacobi_eigh(J_ff_num)
        n_pos = sum(1 for e in eigs_ff if e > 1e-7)
        n_neg = sum(1 for e in eigs_ff if e < -1e-7)

        expected_dim = k * n + k * (k + 1) // 2 + r * (r - 1) // 2 + q * (q - 1) // 2
        assert dim_tot == expected_dim

        print(
            f"  (k={k}, r={r}, q={q}, n={n}, tau={tau}): dim={dim_tot}, "
            f"||non-(f,f)||={non_ff_norm:.2e}, ||J_ff - ana||={ff_err:.2e}, "
            f"sym_err={sym_err:.2e}, pos={n_pos} (exp {q*(n-r)}), neg={n_neg} (exp {q*r})"
        )
        assert non_ff_norm < 1e-8
        assert ff_err < 1e-8
        assert sym_err < 1e-8
        assert n_pos == q * (n - r)
        assert n_neg == q * r
    print("  PASSED!\n")


# ---------------------------------------------------------------------------
# Test 4: Interior equilibrium linearization & normal hyperbolicity
# ---------------------------------------------------------------------------

def test_4_interior_equilibrium_normal_hyperbolicity():
    print("=== Test 4: Interior equilibrium linearization & normal hyperbolicity ===")
    rng = random.Random(404)
    configs = [
        (2, 5, 0.25, [5.0, 5.0, 5.0, 2.0, 1.0], [0, 1], "k=2 inside triple top eig (m1=2, d1=3)"),
        (3, 6, 0.35, [6.0, 4.0, 4.0, 4.0, 2.0, 2.0], [1, 2, 4], "k=3 non-principal saddle w/ repeated eigs"),
        (3, 6, 0.499, [6.0, 6.0, 4.0, 2.0, 2.0, 1.0], [0, 1, 2], "k=3 principal near tau=1/2"),
    ]

    for k, n, tau, A_eigs, sel_idx, desc in configs:
        Qa = random_orth(rng, n)
        DA = zeros(n, n)
        for i in range(n):
            DA[i][i] = A_eigs[i]
        A = mat_sym(mat_mul(mat_mul(Qa, DA), transpose(Qa)))

        R_out = random_orth(rng, k)
        V_sel_T = [[Qa[j][i] for j in range(n)] for i in sel_idx]
        F_star = mat_mul(R_out, V_sel_T)
        M_star = mat_sym(mat_mul(mat_mul(F_star, A), transpose(F_star)))
        W_star = mat_mul(M_star, F_star)

        b_M = sym_basis(k, traceless=False)
        dim_W, dim_M = k * n, len(b_M)
        dim_tot = dim_W + dim_M

        def eval_rhs(vec):
            W = mat_add(W_star, unflatten(vec[:dim_W], k, n))
            M = mat_add(M_star, lincomb(vec[dim_W:], b_M, k))
            rW = rhs_W(A, W, M)
            rM = rhs_M(tau, A, W, M)
            return flatten(rW) + [frob_inner(rM, E) for E in b_M]

        assert math.sqrt(sum(x * x for x in eval_rhs([0.0] * dim_tot))) < 1e-12

        eps = 1e-6
        J = zeros(dim_tot, dim_tot)
        for j in range(dim_tot):
            vp = [0.0] * dim_tot
            vm = [0.0] * dim_tot
            vp[j] = eps
            vm[j] = -eps
            fp = eval_rhs(vp)
            fm = eval_rhs(vm)
            for i in range(dim_tot):
                J[i][j] = (fp[i] - fm[i]) / (2.0 * eps)

        eigs = general_eigvals(J)
        n_zero = sum(1 for e in eigs if abs(e) < 1e-5)
        n_pos = sum(1 for e in eigs if e.real > 1e-5)
        n_neg = sum(1 for e in eigs if e.real < -1e-5)

        sel_eigs = [A_eigs[i] for i in sel_idx]
        unsel_eigs = [A_eigs[i] for i in range(n) if i not in sel_idx]
        exp_zero = k * (k - 1) // 2 + sum(
            1 for lam in sel_eigs for gam in unsel_eigs if abs(lam - gam) < 1e-12
        )
        exp_pos = sum(1 for lam in sel_eigs for gam in unsel_eigs if gam > lam + 1e-12)
        exp_neg = k * (k + 1) + sum(
            1 for lam in sel_eigs for gam in unsel_eigs if gam < lam - 1e-12
        )

        rank_J = matrix_rank(J, tol=1e-5)
        rank_J2 = matrix_rank(mat_mul(J, J), tol=1e-5)

        print(
            f"  {desc}:\n"
            f"     zero={n_zero} (exp {exp_zero}), pos={n_pos} (exp {exp_pos}), "
            f"neg={n_neg} (exp {exp_neg}), rank(J)={rank_J}, rank(J^2)={rank_J2}"
        )
        assert n_zero == exp_zero
        assert n_pos == exp_pos
        assert n_neg == exp_neg
        assert rank_J == dim_tot - exp_zero
        assert rank_J2 == rank_J
    print("  PASSED!\n")


if __name__ == "__main__":
    test_1_lyapunov_and_block_dissipation()
    test_2_collapsing_trajectories()
    test_3_fast_time_boundary_jacobian()
    test_4_interior_equilibrium_normal_hyperbolicity()
    print("ALL PURE-PYTHON VERIFICATION TESTS PASSED!")
