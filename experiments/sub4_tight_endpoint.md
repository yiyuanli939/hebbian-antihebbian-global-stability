# Tightening the Endpoint Polar Lyapunov Window — and an Exact Global Quartic Lyapunov Function for All $0 < \tau \le 1/2$ and All $\kappa \ge 1$

2026-12-01 · Subagent 4 (Endpoint Window Tightener & Bridge Analyst).
Companion pure-Python verification and interval-certification script: `experiments/sub4_endpoint_budget.py`.

## Executive Summary

We analyze the Lipshutz–Lipshutz continuous-time Hebbian/anti-Hebbian principal subspace ODE
$$
W' = 2(M^{-1} W A - W), \qquad \tau M' = M^{-1} W A W^\top M^{-1} - M,
$$
for arbitrary output dimension $k \ge 1$, symmetric positive definite covariance $A \in \mathbb{S}_{++}^n$ with eigenvalues in $[\ell, a]$ ($\kappa = a/\ell \ge 1$), and $0 < \tau \le 1/2$ ($\delta := 1 - 2\tau \in [0, 1)$).

Starting from Codex's exact spectral box $\ell I \preceq M, B, S \preceq a I$ and left window $\tau \le 2/\kappa$ (`experiments/HebbianEnvelopeWindow.md`), and Codex's polar endpoint proof (`experiments/HebbianEndpointWindow.md`, which gave $[19999/40000, 1/2]$ for $A = \operatorname{diag}(5, 4, 1)$), we construct a **four-rung hierarchy** of progressively sharper certified Lyapunov functions. The progression culminates in an **exact global degree-4 polynomial Lyapunov function $\mathcal{V}_\tau(W, M)$** that closes the **entire** conjecture interval $(0, 1/2]$ for **every** condition number $\kappa \in [1, \infty)$, **every** $k \ge 1$, and **every** $(W, M)$ with $M \succ 0$ — without requiring a compact invariant set, a spectral box, or the left-window Lyapunov $\Phi = 2 L_0 - L$.

### Master Comparison Table

| Rung | Lyapunov Function | $\kappa = 5$ Right Window ($A = \operatorname{diag}(5,4,1)$) | $\varepsilon(5)$ Gain vs. Codex | $\kappa = 6$ Window | $\kappa = 8$ Window | $\kappa = 10$ Window | Certified Overlap $\kappa_{\max}$ with $\tau \le 2/\kappa$ |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- | :--- |
| **Baseline** | Codex $L = J - \frac{\alpha}{2} r^2 - \frac{\beta}{2} z^2$ (loose barrier box) | $[0.499975,\; 0.5]$ | $1\times$ | $[0.5 - 7.7\times 10^{-10},\; 0.5]$ | $[0.5 - 2.4\times 10^{-10},\; 0.5]$ | $[0.5 - 1.0\times 10^{-10},\; 0.5]$ | $4.000$ |
| **1A** | Codex $L$, exact spectral box + op-norm drop-in + opt $(\alpha, \beta)$ | $[0.499271,\; 0.5]$ | **$29\times$** | $[0.499601,\; 0.5]$ | $[0.499847,\; 0.5]$ | $[0.499927,\; 0.5]$ | **$4.012$** |
| **1B** | Codex $L$, exact box + complete-orbit + zero $qz$ + shifted $S$ + $B$-Sylvester | $[0.48845,\; 0.5]$ | **$462\times$** | $[0.49214,\; 0.5]$ | $[0.49570,\; 0.5]$ | $[0.49729,\; 0.5]$ | **$4.143$** |
| **1C** | Codex $L$, Rung 1B + exact $\Omega = 2[M^{-1},E]+\Omega_{\mathrm{rem}}$ cancellation | $[0.48512,\; 0.5]$ | **$595\times$** | $[0.48959,\; 0.5]$ | $[0.49409,\; 0.5]$ | $[0.49620,\; 0.5]$ | **$4.177$** |
| **2** | Scale-normalized polar $V_1 - \frac{\beta}{2}\|M^{-1/2} D M^{-1/2}\|_F^2$ | $[0.48469,\; 0.5]$ | **$612\times$** | $[0.48905,\; 0.5]$ | $[0.49352,\; 0.5]$ | $[0.49567,\; 0.5]$ | **$4.178$** |
| **3A** | Polar-free cubic $W_0 - \frac{\beta}{2}\|D\|_F^2$ (sym-$M'$ interval cert.) | $[0.1809,\; 0.5]$ | **$12{,}764\times$** | $[0.2192,\; 0.5]$ | $[0.2803,\; 0.5]$ | $[0.3246,\; 0.5]$ | **$7.498$** |
| **3B** | Polar-free cubic $W_0 - \frac{\beta}{2}\operatorname{tr}(M^{-1} D^2)$ (interval cert.) | $[0.1456,\; 0.5]$ | **$14{,}176\times$** | $[0.1805,\; 0.5]$ | $[0.2483,\; 0.5]$ | $[0.3181,\; 0.5]$ | **$8.018$** |
| **3C** | $W_0 - \lambda L_{\mathrm{saddle}} - \frac{\beta}{2}\|D\|_F^2$ (interval cert.) | $[0.0655,\; 0.5]$ | **$17{,}380\times$** | $[0.0782,\; 0.5]$ | $[0.1000,\; 0.5]$ | $[0.1299,\; 0.5]$ | **$12.402$** |
| **3D** | $W_0 - \lambda L_{\mathrm{saddle}} - \frac{\beta}{2}\operatorname{tr}((M+sI)^{-1} D^2)$ (interval cert.) | $[0.0448,\; 0.5]$ | **$18{,}208\times$** | $[0.0518,\; 0.5]$ | $[0.0755,\; 0.5]$ | $[0.0928,\; 0.5]$ | **$14.730$** |
| **4 (fixed $\beta$)** | Single $\tau$-independent quartic $W_2 - \frac{\beta}{2}\|D\|_F^2$ (incl. $\tau=1/2$ off $D=0$) | $[0.0282,\; 0.5]$ | **$18{,}872\times$** | $[0.0637,\; 0.5]$ | $[0.1309,\; 0.5]$ | $[0.1843,\; 0.5]$ | **$10.373$** |
| **4 (global)** | **Exact global quartic $\mathcal{V}_\tau = W_2 - \frac{1}{4(1-2\tau)}\|D\|_F^2$** | **$(0,\; 1/2]$** | **$20{,}000\times$ (full)** | **$(0,\; 1/2]$** | **$(0,\; 1/2]$** | **$(0,\; 1/2]$** | **$\infty$ (all $\kappa \ge 1$)** |

---

## 1. Exact Global Quartic Lyapunov Function $\mathcal{V}_\tau(W, M)$ (Rung 4)

The decisive discovery of this investigation is that raising the $M$-weight in the polar-free polynomial $W_0$ by one power yields an **exact cancellation** of the cross term between $D = W W^\top - M^2$ and $M'$.

Define the degree-4 matrix polynomials on $\mathbb{R}^{k \times n} \times \mathbb{S}^k$:
$$
W_2(W, M) := \frac{1}{2}\operatorname{tr}(M W A W^\top) - \frac{1}{2}\operatorname{tr}(M^2 W W^\top) + \frac{1}{8}\operatorname{tr}(M^4),
$$
and, for any $\tau \in (0, 1/2)$ (with $\delta := 1 - 2\tau > 0$, $G := W W^\top$, $D := G - M^2$, and $C := G - 2\tau M^2$),
$$
\mathcal{V}_\tau(W, M) := W_2(W, M) - \frac{1}{4(1 - 2\tau)}\|W W^\top - M^2\|_F^2.
$$

### Theorem 1 (Exact Global Derivative Identity)
*Let $k \ge 1$, $n \ge 1$, $A = A^\top \in \mathbb{R}^{n \times n}$, and $0 < \tau < 1/2$. Along every solution $(W(t), M(t))$ of $W' = 2(M^{-1} W A - W)$, $\tau M' = M^{-1} W A W^\top M^{-1} - M$ with $M(t) \in \mathbb{S}_{++}^k$,*
$$
\frac{d}{dt}\mathcal{V}_\tau(W, M)
= \frac{1}{2}\|M W'\|_F^2 + \frac{\tau}{2}\|M^{1/2} M' M^{1/2}\|_F^2 + \frac{2}{1 - 2\tau}\|W W^\top - M^2\|_F^2 \;\ge\; 0.
$$
*In particular, $\frac{d}{dt}\mathcal{V}_\tau(W, M) = 0$ if and only if $(W', M') = (0, 0)$ (which automatically implies $W W^\top = M^2$).*

**Proof.** Write $S_W := W A W^\top$, $G := W W^\top$, $D := G - M^2$, and $\delta := 1 - 2\tau > 0$. Since $M, M', A, G, D$ are symmetric:

1. Differentiating $W_2 = \frac{1}{2}\operatorname{tr}(M S_W) - \frac{1}{2}\operatorname{tr}(M^2 G) + \frac{1}{8}\operatorname{tr}(M^4)$ using $\operatorname{tr}(X^\top) = \operatorname{tr}(X)$ and cyclicity of trace gives
   $$
   W_2' = \langle M W A - M^2 W,\; W' \rangle_F + \operatorname{tr}\!\left(M'\left[\frac{1}{2} S_W - \frac{1}{2}(M G + G M) + \frac{1}{2} M^3\right]\right).
   $$
2. From the $W$-equation, $M W A - M^2 W = M^2(M^{-1} W A - W) = \frac{1}{2} M^2 W'$, so
   $$
   \langle M W A - M^2 W,\; W' \rangle_F = \frac{1}{2}\operatorname{tr}((W')^\top M^2 W') = \frac{1}{2}\|M W'\|_F^2.
   $$
3. From the $M$-equation, $S_W = M(\tau M' + M)M = \tau M M' M + M^3$. Substituting $G = M^2 + D$ gives $M G + G M = 2 M^3 + M D + D M$, hence
   $$
   \frac{1}{2} S_W - \frac{1}{2}(M G + G M) + \frac{1}{2} M^3 = \frac{\tau}{2} M M' M - \frac{1}{2}(M D + D M).
   $$
   Taking the trace with $M'$ yields
   $$
   W_2' = \frac{1}{2}\|M W'\|_F^2 + \frac{\tau}{2}\|M^{1/2} M' M^{1/2}\|_F^2 - \frac{1}{2}\operatorname{tr}\!\big(D (M' M + M M')\big),
   $$
   since $\operatorname{tr}(M' M M' M) = \operatorname{tr}((M^{1/2} M' M^{1/2})^2) = \|M^{1/2} M' M^{1/2}\|_F^2$.
4. For the Gram matrix $G = W W^\top$,
   $$
   G' = W' W^\top + W(W')^\top = 2(M^{-1} S_W + S_W M^{-1}) - 4 G.
   $$
   Using $M^{-1} S_W = \tau M' M + M^2$ and $S_W M^{-1} = \tau M M' + M^2$, we obtain
   $$
   G' = 2\tau(M' M + M M') + 4 M^2 - 4 G = 2\tau(M' M + M M') - 4 D,
   $$
   and hence
   $$
   D' = G' - (M' M + M M') = -\delta(M' M + M M') - 4 D.
   $$
5. Differentiating $-\frac{1}{4\delta}\|D\|_F^2$ therefore yields
   $$
   -\frac{d}{dt}\left(\frac{1}{4\delta}\|D\|_F^2\right)
   = -\frac{1}{2\delta}\operatorname{tr}(D D')
   = +\frac{1}{2}\operatorname{tr}\!\big(D (M' M + M M')\big) + \frac{2}{\delta}\|D\|_F^2.
   $$
6. Summing Steps 3 and 5 cancels $\mp \frac{1}{2}\operatorname{tr}(D(M' M + M M'))$ identically, giving the theorem. $\blacksquare$

### Proposition 2 (Exact Cone Identity & Global Boundedness for All $0 < \tau < 1/2$)
*Completing the square in the degree-4 terms of $\mathcal{V}_\tau$ yields the exact cone identity (with $C = W W^\top - 2\tau M^2$):*
$$
\mathcal{V}_\tau(W, M) = \frac{1}{2}\operatorname{tr}(M W A W^\top) - \frac{1}{4(1 - 2\tau)}\|W W^\top - 2\tau M^2\|_F^2 - \frac{1 + 4\tau}{8}\|M^2\|_F^2.
$$
*Consequently, whenever $A \preceq a I$ and $0 < \tau < 1/2$, $-\mathcal{V}_\tau$ is globally coercive on $\mathbb{R}^{k\times n} \times \mathbb{S}_{++}^k$: every forward trajectory starting in $M_0 \succ 0$ remains uniformly bounded for all $t \ge 0$ (extending global boundedness from $\tau \in [1/4, 1/2]$ to all $\tau \in (0, 1/2)$ and all $k \ge 1$).*

**Proof.** Expanding the squared norm using $2\tau = 1 - \delta$ and $1 + 4\tau = 3 - 2\delta$:
$$
-\frac{1}{4\delta}\|G - (1-\delta)M^2\|_F^2 - \frac{3 - 2\delta}{8}\|M^2\|_F^2
= -\frac{1}{4\delta}\|G\|_F^2 + \left(\frac{1}{2\delta} - \frac{1}{2}\right)\operatorname{tr}(G M^2) + \left(\frac{1}{8} - \frac{1}{4\delta}\right)\|M^2\|_F^2,
$$
which equals $-\frac{1}{2}\operatorname{tr}(M^2 G) + \frac{1}{8}\operatorname{tr}(M^4) - \frac{1}{4\delta}\|G - M^2\|_F^2$ identically. For coercivity, $M \succ 0$ and $A \preceq a I$ imply $\frac{1}{2}\operatorname{tr}(M W A W^\top) \le \frac{a}{2}\operatorname{tr}(M G) = \frac{a}{2}\operatorname{tr}(M C) + a\tau\operatorname{tr}(M^3) \le \frac{a}{2}\|M\|_F\|C\|_F + a\tau\|M\|_F\|M^2\|_F$. Since $\|M\|_F \le k^{1/4}\|M^2\|_F^{1/2}$, Young's inequality absorbs the degree-3 upper bound into half of the degree-4 negative terms:
$$
\mathcal{V}_\tau(W, M) \le K(\tau, a, k) - \frac{1}{8(1 - 2\tau)}\|C\|_F^2 - \frac{1 + 4\tau}{16}\|M^2\|_F^2.
$$
Because $\mathcal{V}_\tau(W(t), M(t)) \ge \mathcal{V}_\tau(W(0), M(0))$, both $\|M(t)^2\|_F$ and $\|C(t)\|_F$ (hence $\|W(t)\|_F$ and $\|M(t)\|_F$) remain uniformly bounded for all $t \ge 0$. $\blacksquare$

### Proposition 3 (Closed Endpoint $\tau = 1/2$ and Uniform-$\beta$ Polynomial)
1. **At $\tau = 1/2$ on any compact invariant interior set $K$:** Since $D' = -4 D$, every complete bounded orbit satisfies $D \equiv 0$, so $W_2$ itself satisfies
   $$
   W_2' = \frac{1}{2}\|M W'\|_F^2 + \frac{1}{4}\|M^{1/2} M' M^{1/2}\|_F^2 > 0
   $$
   at every non-equilibrium point.
2. **Uniform finite-$\beta$ polynomial including $\tau = 1/2$ off $D = 0$:** Fix $\beta > 1/3$ (ensuring degree-4 global coercivity since $(\beta - \frac{1}{2})^2 - 4(\frac{\beta}{2})(\frac{\beta}{2} - \frac{1}{8}) = \frac{1 - 3\beta}{4} < 0$) and set $L_{\mathrm{end}} := W_2 - \frac{\beta}{2}\|D\|_F^2$. Then
   $$
   L_{\mathrm{end}}' = \frac{1}{2}\|M W'\|_F^2 + \frac{\tau}{2}\|M^{1/2} M' M^{1/2}\|_F^2 + 4\beta\|D\|_F^2 + (2\beta\delta - 1)\operatorname{tr}(D M M').
   $$
   In an eigenbasis of $M$, $\|M^{-1/2} D M^{1/2}\|_F^2 = \frac{1}{2}\sum_{i,j}\left(\frac{m_j}{m_i} + \frac{m_i}{m_j}\right) D_{ij}^2 \le \frac{\kappa + \kappa^{-1}}{2}\|D\|_F^2$. By Young's inequality on $\operatorname{tr}(D M M') = \langle M^{-1/2} D M^{1/2}, M^{1/2} M' M^{1/2}\rangle_F$, $L_{\mathrm{end}}' > 0$ on all non-equilibria of the spectral box $\ell I \preceq M \preceq a I$ whenever
   $$
   4\beta > \frac{(1 - 2\beta(1 - 2\tau))^2(\kappa + \kappa^{-1})}{4\tau}.
   $$
   Because the right-hand side is convex in $\tau > 0$, checking the two endpoints certifies an entire closed interval $[\tau_0(\kappa), 1/2]$ with a **single $\tau$-independent polynomial**:
   - For $A = \operatorname{diag}(5, 4, 1)$ ($\kappa = 5$): fixed $\beta = 0.6565$ (or clean rational $\beta = 1$) certifies **$[0.0282,\; 0.5]$** (for $\beta = 1$: $[0.112,\; 0.5]$), including $\tau = 1/2$ off $D = 0$.
   - Even a **single $\tau$-independent** polynomial $W_2 - \frac{\beta}{2}\|D\|_F^2$ overlaps Codex's left window $\tau \le 2/\kappa$ up to **$\kappa_{\max} = 10.373$** ($\beta = 1.3217$).

### Corollary 4 (Consequences for Global Convergence)
- **All $k \ge 1$, all $A \succ 0$, all $0 < \tau \le 1/2$:** On every compact invariant interior set $K \subset \{M \succ 0\}$ (and for every bounded trajectory whose $\omega$-limit set lies in $M \succ 0$), every limit point is an equilibrium; no compact interior periodic orbit or non-equilibrium recurrent set exists for any $\kappa \ge 1$.
- **All $k = 2$, all $A \succ 0$ with $\lambda_2 > \lambda_3$, all $0 < \tau \le 1/2$:** Combining Theorem 1 & Proposition 2 (global boundedness + strict global Lyapunov function on $M \succ 0$) with the boundary-collapse null-set proof in `HebbianCollapseTwoOutputs.md` (which already holds for all $0 < \tau < 1/2$ and all $A \succ 0$) and the normal hyperbolicity & foliation argument in `HebbianEndpointWindow.md` §5 (which already holds for all $0 < \tau \le 1/2$) gives **global almost-everywhere convergence to a single principal equilibrium for the entire conjecture range $0 < \tau \le 1/2$ and arbitrary condition number $\kappa(A) \ge 1$**.

*(Note: At equilibrium $W_* W_*^\top = M_*^2$ and $W_* A W_*^\top = M_*^3$, $\mathcal{V}_\tau(W_*, M_*) = \frac{1}{8}\operatorname{tr}(M_*^4) = \frac{1}{8}\sum_{i=1}^k \lambda_{j_i}^4$, taking only finitely many critical values.)*

---

## 2. Tightened Polar-Lyapunov Inequalities on the Exact Spectral Box (Rungs 1 & 2)

We now document the complete re-derivation of the polar-Lyapunov differential inequalities requested in the analysis, establishing exact operator-norm bounds on Codex's spectral box and diagnosing the exact analytic ceiling of polar ($\Omega$-based) proofs.

By scale invariance ($(A, W, M) \mapsto (A, W, M)/\ell$), we normalize $\ell = 1$, $a = \kappa \ge 1$ in the computational budgets; general $(\ell, a)$ formulas follow by multiplying $J, r, q$ by $\ell$, $z$ by $\ell^2$, $\alpha$ by $\ell^{-1}$, and $\beta$ by $\ell^{-3}$.

### 2.1 Exact Spectral Box & Complete-Orbit A Priori Bounds

On any compact invariant interior set $K$, `HebbianEnvelopeWindow.md` establishes
$$
\ell I \preceq M \preceq a I, \qquad \ell I \preceq B \preceq a I, \qquad \ell I \preceq S \preceq a I, \qquad \|R\|_{\mathrm{op}} = \|M - S\|_{\mathrm{op}} \le a - \ell,
$$
and the complete-orbit representation $G = (1 - \delta) M^2 + \delta \bar{M^2}$ with $\ell^2 I \preceq \bar{M^2} \preceq a^2 I$, $\delta = 1 - 2\tau$. This yields four immediate a priori operator-norm bounds:

1. **A priori bound on $D = G - M^2 = \delta(\bar{M^2} - M^2)$:**
   $$
   -\delta(M^2 - \ell^2 I) \preceq D \preceq \delta(a^2 I - M^2)
   \implies \|D\|_{\mathrm{op}} \le \delta(a^2 - \ell^2), \qquad z = \|D\|_F \le \sqrt{k}\,\delta(a^2 - \ell^2).
   $$
2. **Exact singular-value bounds on $X := M^{-1} B$ (since $X X^\top = M^{-1} G M^{-1} = I + M^{-1} D M^{-1}$):**
   $$
   \sigma_-^2 I \preceq M^{-1} G M^{-1} \preceq \sigma_+^2 I, \qquad
   \sigma_- := \sqrt{1 - \delta(1 - \kappa^{-2})}, \qquad
   \sigma_+ := \sqrt{1 + \delta(\kappa^2 - 1)}.
   $$
   Hence $\|M^{-1} B\|_{\mathrm{op}} \le \sigma_+$ (at $\kappa = 5, \delta = 0.05$: $\sigma_+ = 1.483$, vs. Codex's $\|B\|_{\mathrm{op}}/m < 12.63$).
3. **Exact two-sided Loewner bound on $E := B - M$ (by Löwner–Heinz operator monotonicity of $\sqrt{\cdot}$):**
   Since $(1-\delta)M^2 + \delta \ell^2 I \preceq G \preceq (1-\delta)M^2 + \delta a^2 I$, taking square roots gives
   $$
   -e_-(\delta) I \preceq E \preceq e_+(\delta) I,
   $$
   where
   $$
   e_+(\delta) := \sqrt{(1-\delta)\ell^2 + \delta a^2} - \ell = \ell(\sigma_+ - 1), \qquad
   e_-(\delta) := a - \sqrt{(1-\delta)a^2 + \delta \ell^2}.
   $$
   Moreover, $\|M^{-1} E\|_{\mathrm{op}} \le e_+/\ell = \sigma_+ - 1$.
4. **Sylvester & product bounds from $B E + E M = D$:**
   In the left eigenbasis of $B$ and right eigenbasis of $M$, $\hat E_{ij} = \hat D_{ij}/(b_i + m_j)$, giving
   $$
   \|E\|_F \le \frac{z}{2\ell}, \qquad \|M^{-1} E\|_F \le \frac{z}{2\ell^2}, \qquad \|E M\|_F = \|M E\|_F \le \frac{a}{a + \ell} z = \frac{\kappa}{\kappa + 1} z.
   $$

### 2.2 Five Key Tightening Improvements in the Polar Inequalities

1. **Exact elimination of the $q z$ cross term in $J'$:**
   Since $U A = S U + K$, $K U^\top = 0$, $U' = \Omega U + 2 B^{-1} M^{-1} B K$, and $\operatorname{tr}(\Omega S) = 0$:
   $$
   J' = 2\operatorname{tr}(U' A U^\top) = 4\operatorname{tr}\!\big(B^{-1} M^{-1} B\, K K^\top\big).
   $$
   There is **no $q z$ term whatsoever**! Furthermore, setting $u = B^{-1} v$ and writing $\bar{M^2} = \mu_0 I + \Delta_2$ ($\mu_0 = \frac{a^2+\ell^2}{2}$, $\|\Delta_2\|_{\mathrm{op}} \le r_0 = \frac{a^2-\ell^2}{2}$), for any $c \in (0, 1/a]$ and $\gamma > 0$:
   $$
   v^\top \operatorname{sym}(B^{-1} M^{-1} B - c I) v
   \ge \sum_{i=1}^k u_i^2 \left[(1-\delta)(m_i - c m_i^2) + \delta \mu_0 (m_i^{-1} - c) - \frac{\delta r_0}{2}\left(\frac{(m_i^{-1}-c)^2}{\gamma} + \gamma\right)\right].
   $$
   Multiplying the bracket by $m^2$ yields a quartic $P_4(m) = (A_3 m^3 + A_1 m) - (|A_4| m^4 + |A_2| m^2 + |A_0|)$ whose strict positivity on $[\ell, a]$ is rigorously certified via monotone interval bounds, giving $J' \ge 4 c_J(\delta) q^2$ with **zero $q z$ term**. Because $C_q = 0$, $\alpha > 0$ cancels completely out of the $(r, z)$ Schur condition for Codex's $L = J - \frac{\alpha}{2} r^2 - \frac{\beta}{2} z^2$, reducing it to the single closed-form inequality
   $$
   \delta\big(C_3 + \tau C_2 C_4\big) < 4.
   $$
2. **Exact midpoint shift $S = \sigma_S I + \tilde S$ ($\sigma_S = \frac{a+\ell}{2}$, $\|\tilde S\|_{\mathrm{op}} \le \frac{a-\ell}{2}$):**
   - **In $\Delta_S = F A F^\top - S$:** $\Delta_S = \sigma_S M^{-1} D M^{-1} + (M^{-1} E)\tilde S X^\top + \tilde S (E M^{-1})$, giving
     $$
     \|\Delta_S\|_F \le C_M(\delta) z, \qquad C_M(\delta) = \frac{3a + \ell}{4\ell^2} + \frac{a - \ell}{4\ell^2}\sigma_+.
     $$
     At $\kappa = 5, \delta = 0.023$: $C_M \approx 5.25$ (vs. Codex's $C_M < 38$).
   - **In $(z^2/2)' = -4 z^2 + \frac{2\delta}{\tau}\langle D, R M \rangle_F - \frac{2\delta}{\tau}\langle D, \Delta_S M \rangle_F$:**
     The scalar part $\sigma_S I$ produces a **beneficial** term $-\frac{2\delta}{\tau}\sigma_S\operatorname{tr}(D M^{-1} D) \le -\frac{2\delta}{\tau}\frac{a+\ell}{2a} z^2$ (adding to $-4 z^2$!). The remainder $\Delta_{\tilde S} M = \tilde S E + M^{-1} E \tilde S B$ has $\|\Delta_{\tilde S} M\|_F \le \frac{a^2-\ell^2}{4\ell^2} z$, yielding
     $$
     C_3 = \frac{2}{\tau}\left(\frac{a^2 - \ell^2}{4\ell^2} - \frac{a + \ell}{2 a}\right), \qquad C_4 = \frac{2 a}{\tau}.
     $$
     At $\kappa = 5, \tau = 0.4885$: $C_3 = 22.11$ (vs. Codex's $1872$ — an **$85\times$ reduction**) and $C_4 = 20.47$ (vs. Codex's $50$).
3. **Exact $B$-eigenbasis Sylvester bound for $\Omega$:**
   Since $B \Omega + \Omega B = H$ and $M R - R M = (B R - R B) - (E R - R E)$, expanding $\operatorname{tr}(\Omega(B R - R B))$ in $B$'s eigenbasis gives $\sum_{i,j} \frac{b_j - b_i}{b_i + b_j} \tilde H_{ij} \tilde R_{ji}$, hence
   $$
   \left|\operatorname{tr}\!\big(\Omega(M R - R M)\big)\right| \le \left(\frac{\kappa - 1}{\kappa + 1} + \frac{e_+ + e_-}{2\ell}\right) \|H\|_F r.
   $$
   The leading factor $\frac{\kappa-1}{\kappa+1} < 1$ stays bounded for all $\kappa$, whereas bounding $\|\Omega\|_F$ and $\|[M, R]\|_F$ separately loses a factor of $\frac{\kappa-1}{2}$. For $H = 2(M^{-1} E S - S E M^{-1})$, shifting $M^{-1}$ by the optimal scalar $\mu^* \in [1/a, 1/\ell]$ minimizing $\frac{\mu(a-\ell)}{2\ell} + 2 a \max_{m \in [\ell, a]} \frac{|m^{-1}-\mu|}{m+\ell}$ cuts $\|H\|_F/z$ by more than $2\times$ (at $\kappa = 5$: $\mu^* = 0.7776$, $\|H\|_F \le 5.38 z$).
4. **Exact $\Omega$–$\Delta_S$ cancellation (Rung 1C):**
   Setting $\Omega_0 := 2[M^{-1}, E]$ solves $B\Omega_0 + \Omega_0 B = 2(M^{-1} B^2 - B^2 M^{-1})$ **identically**, so $\Omega_{\mathrm{rem}} := \Omega - \Omega_0$ satisfies the purely quadratic-order Sylvester equation
   $$
   B\Omega_{\mathrm{rem}} + \Omega_{\mathrm{rem}} B = -2(M^{-1} E R - R E M^{-1}) - 2[M^{-1}, E^2].
   $$
   Substituting $\Omega = \Omega_0 + \Omega_{\mathrm{rem}}$ and $\frac{1}{\tau} = 2 + \frac{\delta}{\tau}$ into $-(r^2/2)'|_{K=0} = \frac{1}{\tau} r^2 + \operatorname{tr}(\Omega(M R - R M)) - \frac{1}{\tau}\operatorname{tr}(R \Delta_S)$ **cancels the entire $O(\kappa)$ linear-in-$E$ cross term** $\pm 2\operatorname{tr}(R(M^{-1} E M + M E M^{-1}))$, leaving
   $$
   -(r^2/2)'\big|_{K=0} = \frac{1}{\tau} r^2 - 4\operatorname{tr}(R E) + \operatorname{tr}\!\big(\Omega_{\mathrm{rem}}(M R - R M)\big) - 2\operatorname{tr}(R M^{-1} E M E M^{-1}) + 2\operatorname{tr}\!\big(R(X R X^\top - R)\big) - \frac{\delta}{\tau}\operatorname{tr}(R\Delta_S).
   $$
   Moreover, $D = M E + E M + E^2 \implies M^{-1} E + E M^{-1} = M^{-1} D M^{-1} - M^{-1} E^2 M^{-1}$ yields the one-sided lower bound
   $$
   2\operatorname{tr}\!\big(R(X R X^\top - R)\big) \ge -2\delta(1 - \kappa^{-2}) r^2 - 4(e_+/\ell)^2 r^2.
   $$
5. **Exact $r q^2$-cancelling polar functional $V_1$ and scale-normalized residuals (Rung 2):**
   Replacing $J = \operatorname{tr}(S)$ by $\frac{1}{2}\operatorname{tr}(S^2)$ at $\alpha = 1$ gives
   $$
   V_1(U, M) := \frac{1}{2}\operatorname{tr}(S^2) - \frac{1}{2}\|R\|_F^2 = \operatorname{tr}(M S) - \frac{1}{2}\operatorname{tr}(M^2),
   $$
   whose exact derivative cancels $r q^2$ identically:
   $$
   V_1' = 4\operatorname{tr}\!\big(M B^{-1} M^{-1} B\, K K^\top\big) + \frac{1}{\tau}\|R\|_F^2 + \operatorname{tr}\!\big(\Omega(M R - R M)\big) - \frac{1}{\tau}\operatorname{tr}(R \Delta_S),
   $$
   with $\operatorname{sym}(M B^{-1} M^{-1} B) = I - \operatorname{sym}(E B^{-1}[M^{-1}, E]) \succeq \big(1 - \frac{a-\ell}{2 a \ell^2} e_+(e_+ + e_-)\big) I = I - O(\delta^2)$.
   Pairing $V_1$ with $\hat D := M^{-1/2} D M^{-1/2}$ ($\Phi_{\hat D} := \frac{1}{2}\operatorname{tr}(M^{-1} D M^{-1} D)$) gives the exact derivative
   $$
   -\Phi_{\hat D}' = 4\|\hat D\|_F^2 + \frac{1}{\tau}\operatorname{tr}\!\big(\hat D^2(M^{-1/2} F A F^\top M^{-1/2} - I)\big) - \frac{2\delta}{\tau}\operatorname{tr}(D M^{-1} R) + \frac{2\delta}{\tau}\operatorname{tr}(D M^{-1}\Delta_S),
   $$
   reducing $C_4$ from $2\kappa/\tau$ to $2\sqrt{\kappa}/\tau$ while keeping $\|E\|_F, \|M^{-1} E\|_F \le \frac{1}{2\sigma_-^{1/2}}\|\hat D\|_F$.

### 2.3 Certified Polar Windows & Scale-Normalized Residual Comparison

For $A = \operatorname{diag}(5, 4, 1)$ ($\ell = 1, a = 5, \kappa = 5$), `experiments/sub4_endpoint_budget.py` certifies:

- **Rung 1A** (exact box + op-norm drop-in into Codex's $L$, keeping $q z$): $\delta \le 0.001458$, explicit witness at $\delta = 0.0014$ ($\tau = 0.4993$, $\varepsilon = 7/10000$, **$28\times$** wider than Codex's $1/40000$): $\alpha = 0.025$, $\beta = 329.45$. Overlap with $\tau \le 2/\kappa$: $\kappa_{\max} = 4.0120$.
- **Rung 1B** (+ complete-orbit bounds & zero $q z$ term in Codex's $L$): $\delta \le 0.02310$, explicit witness at $\delta = 0.0230$ ($\tau = 0.4885$, $\varepsilon = 0.0115$, **$460\times$** wider): $\delta(C_3 + \tau C_2 C_4) = 3.9811 < 4$ with $C_2 = 15.098$, $C_3 = 22.108$, $C_4 = 20.471$, $c_J \ge 0.01$. Overlap: $\kappa_{\max} = 4.1429$.
- **Rung 1C** (+ exact $\Omega$–$\Delta_S$ cancellation in Codex's $L$): $\delta \le 0.02976$ ($\tau \in [0.48512, 0.5]$, $\varepsilon = 0.01488$, **$595\times$** wider). Overlap: $\kappa_{\max} = 4.1767$.
- **Rung 2** ($V_1 - \frac{\beta}{2}\|M^{-1/2} D M^{-1/2}\|_F^2$): $\delta \le 0.03062$ ($\tau \in [0.48469, 0.5]$, $\varepsilon = 0.01531$, **$612\times$** wider). Overlap: $\kappa_{\max} = 4.1783$.

**Pointwise feasibility comparison of scale-normalized polar residuals** at $\kappa = 5$, $\tau = 0.40$ ($\delta = 0.20$, $2\times 2$ exact spectral box, 2000 samples) for $V_f - \beta \Phi_d$ (reporting the feasible $\beta$-interval ratio $\beta_{\max}/\beta_{\min}$; $> 1$ means strictly positive everywhere):

| $V_f$ choice | $d = D = G - M^2$ | $d = \hat D = M^{-1/2} D M^{-1/2}$ | $d = \tilde D = M^{-1} D M^{-1}$ | $d = E = B - M$ |
| :--- | ---: | ---: | ---: | ---: |
| $f(m) = m$ ($V_1$, unweighted $R$) | $199.0\times$ | $334.0\times$ | **$389.9\times$** | $306.2\times$ |
| $f(m) = \log m$ ($V_{\log}$) | $87.6\times$ | $246.2\times$ | $353.7\times$ | $179.4\times$ |
| $f(m) = -1/m$ ($V_{-1}$, $\hat R = M^{-1/2} R M^{-1/2}$) | $35.2\times$ | $157.8\times$ | $276.9\times$ | $77.5\times$ |

*Diagnosis:* Scale-normalizing the Gram residual ($\hat D$, $\tilde D$, or $E = B - M$) widens the pointwise $\beta$-margin by $1.5\times$–$2\times$ over unweighted $D$, and all polar variants remain strictly feasible pointwise well past $\tau = 0.40$ at $\kappa = 5$. However, any analytic polar proof that bounds $\Omega_{\mathrm{rem}}$ separately via triangle inequalities pays $O(e_+ r^2)$ and stalls near $\varepsilon(5) \approx 0.015$ ($\kappa_{\max} \approx 4.18$). **Eliminating $\Omega$ altogether** unlocks orders-of-magnitude wider certified windows (Rungs 3 & 4).

---

## 3. Polar-Free Cubic Family $W_0 - \lambda L_{\mathrm{saddle}} - \frac{1}{2}\operatorname{tr}(f(M) D^2)$ (Rung 3)

Removing the polar gauge $\Omega$ by replacing $\operatorname{tr}(M S)$ with $\frac{1}{2}\operatorname{tr}(W A W^\top) = \frac{1}{2}\operatorname{tr}(G S)$ produces the unique cubic polynomial in $(W, M)$ with $\nabla_W W_0 = \frac{1}{2} M W'$ and $\nabla_M W_0 = -\frac{1}{2} D$:
$$
W_0(W, M) := \frac{1}{2}\operatorname{tr}(W A W^\top) - \frac{1}{2}\operatorname{tr}(W W^\top M) + \frac{1}{6}\operatorname{tr}(M^3),
\qquad W_0' = \frac{1}{2}\|M^{1/2} W'\|_F^2 - \frac{1}{2}\operatorname{tr}(D M').
$$
Recall the saddle function $L_{\mathrm{saddle}}(W, M) = \operatorname{tr}(M^{-1} W A W^\top) + \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^\top)$, whose derivative is $L_{\mathrm{saddle}}' = \|W'\|_F^2 - \tau\|M'\|_F^2$. For any $0 \le \lambda < \ell/2$ and any Stieltjes weight $f(M) = b_0 I + b (M + s I)^{-1}$ ($b_0, b \ge 0$, $s > -\ell$), define
$$
\mathcal{L}_3(W, M) := W_0(W, M) - \lambda L_{\mathrm{saddle}}(W, M) - \frac{1}{2}\operatorname{tr}\!\big(f(M) D^2\big).
$$
Decomposing $W' = W'(I - P) + (W' W^\top) G^{-1} W$ and using the exact symmetry identity $W' W^\top = 2\tau M' M - 2 D$ (writing $Y := M'$) yields:
$$
\begin{aligned}
W_0' - \lambda L_{\mathrm{saddle}}'
&= \frac{1}{2}\|(M - 2\lambda I)^{1/2} W'(I - P)\|_F^2
 + 2\operatorname{tr}\!\Big(G^{-1}(\tau M Y - D)(M - 2\lambda I)(\tau Y M - D)\Big) \\
&\quad + \lambda \tau \|Y\|_F^2 - \frac{1}{2}\operatorname{tr}(D Y).
\end{aligned}
$$
Because $G \preceq g(M) := (1-\delta)M^2 + \delta a^2 I$, matrix inversion gives $G^{-1} \succeq g(M)^{-1}$. Likewise, for $\Phi_s := \frac{1}{2}\operatorname{tr}((M + s I)^{-1} D^2)$, using $Y = \frac{1}{\tau}(F A F^\top - M)$ and $F A F^\top \succeq \ell((1-\delta)I + \delta \ell^2 M^{-2}) =: \underline{f}(M)$ in the congruent term $\frac{1}{2}\operatorname{tr}((M+sI)^{-1} Y (M+sI)^{-1} D^2)$ yields a lower bound that **decouples completely in $M$'s eigenbasis** into independent $2\times 2$ quadratic forms $q_{ij}(Y_{ij}, D_{ij}) = a_{yy} Y_{ij}^2 + 2 a_{yd} Y_{ij} D_{ij} + a_{dd} D_{ij}^2$ for each eigenvalue pair $(m_i, m_j) \in [\ell, a]^2$:
$$
\begin{aligned}
a_{yy} &= \tau^2\!\left(\frac{(m_i - 2\lambda) m_j^2}{g(m_j)} + \frac{(m_j - 2\lambda) m_i^2}{g(m_i)}\right) + \lambda \tau, \\
a_{dd} &= \frac{m_i - 2\lambda}{g(m_j)} + \frac{m_j - 2\lambda}{g(m_i)} + 2(f(m_i) + f(m_j))
        + \frac{1}{4\tau}\Big((\underline{f}(m_i) - m_i)(-f'(m_i)) + (\underline{f}(m_j) - m_j)(-f'(m_j))\Big), \\
a_{yd} &= -\tau\!\left(\frac{(m_i - 2\lambda) m_j}{g(m_j)} + \frac{(m_j - 2\lambda) m_i}{g(m_i)}\right)
        - \frac{1}{4} + \frac{\delta}{4}(m_i + m_j)(f(m_i) + f(m_j)).
\end{aligned}
$$
In `experiments/sub4_endpoint_budget.py`, strict positivity of the Schur complement $a_{dd} - a_{yd}^2/a_{yy} > 0$ over **all** $(m_i, m_j) \in [1, \kappa]^2$ is certified by **100% rigorous 2D interval arithmetic** (covering $[1, \kappa]^2$ with sub-rectangles and exact monotonicity bounds, zero grid loopholes), yielding:

- **3A** ($W_0 - \frac{b_0}{2}\|D\|_F^2$): $\kappa = 5 \implies [0.1809, 0.5]$; certified overlap with $\tau \le 2/\kappa$ up to **$\kappa_{\max} = 7.498$**.
- **3B** ($W_0 - \frac{b}{2}\operatorname{tr}(M^{-1} D^2)$): $\kappa = 5 \implies [0.1456, 0.5]$; certified overlap up to **$\kappa_{\max} = 8.018$**.
- **3C** ($W_0 - \lambda L_{\mathrm{saddle}} - \frac{b_0}{2}\|D\|_F^2$): $\kappa = 5 \implies [0.0655, 0.5]$; certified overlap up to **$\kappa_{\max} = 12.402$**.
- **3D** ($W_0 - \lambda L_{\mathrm{saddle}} - \frac{b}{2}\operatorname{tr}((M+sI)^{-1} D^2)$): $\kappa = 5 \implies [0.0448, 0.5]$; certified overlap up to **$\kappa_{\max} = 14.730$**.

Finally, raising $W_0$ by one more power of $M$ to $W_2$ produces $+\frac{\tau}{2}\|M^{1/2} M' M^{1/2}\|_F^2$ natively and matches $-\operatorname{tr}(D M M')$ to $-\frac{1}{4\delta}(\|D\|_F^2)'$ identically — taking us from $\kappa_{\max} = 14.730$ to **$\kappa_{\max} = \infty$** (Section 1).

---

## 4. Verification Summary (`experiments/sub4_endpoint_budget.py`)

Running `python3 experiments/sub4_endpoint_budget.py` (pure Python, zero external dependencies) verifies every algebraic identity, derivative, and interval certificate:

- Exact algebraic identities ($\Omega_{\mathrm{rem}}$ Sylvester equation, $M^{-1} E + E M^{-1} = M^{-1} D M^{-1} - M^{-1} E^2 M^{-1}$, $\operatorname{sym}(M B^{-1} M^{-1} B) = I - \operatorname{sym}(E B^{-1}[M^{-1}, E])$, and $\mathcal{V}_\tau$ Form 1 vs. Cone Form 2): residuals $4.69 \times 10^{-16}$ to $7.11 \times 10^{-15}$.
- Central finite-difference derivative checks ($J', V_1', W_0', W_2', \mathcal{V}_\tau'$ on random $3\times 5$ states): relative errors $3.01 \times 10^{-10}$ to $4.13 \times 10^{-9}$.
- RK4 trajectory integration (200 steps, $dt = 10^{-4}$) starting from Codex's extreme counterexample state ($A = \operatorname{diag}(257, 4, 1)$, $\tau = 1/4$, where $\Phi' < 0$ in `HebbianEnvelopeWindow.md`): $\mathcal{V}_\tau$ increases monotonically at every step ($\min \Delta \mathcal{V}_\tau = +1.048$), with $\mathcal{V}_\tau(T) - \mathcal{V}_\tau(0)$ matching $\int_0^T \mathcal{V}_\tau'\,dt$ to relative error **$5.38 \times 10^{-11}$**.
- Interval-arithmetic certificates for $P_4(m) > 0$ (Rung 1B/1C) and 2D Schur complements on $[1, \kappa]^2$ (Rungs 3A–3D): all reported windows and $\kappa_{\max}$ values have strictly positive certified interval lower bounds.
