# General-$k$ Singular-Boundary Persistence and Complete Global Stability Proof via the Exact Quartic Lyapunov Function $V_\tau$

This manuscript proves **almost-sure singular-boundary persistence** for the Hebbian/anti-Hebbian principal-subspace flow in **arbitrary output dimension** $1 \le k < n$, for **every** symmetric positive definite input covariance $A \in \mathrm{Sym}^{++}_n$ (allowing arbitrary eigenvalue multiplicities), and for **every** timescale $0 < \tau < 1/2$, and assembles the resulting **complete proof of the Lipshutz–Lipshutz global stability conjecture** for all $1 \le k < n$ and all $0 < \tau \le 1/2$.

The proof leverages our brand-new **exact global quartic polynomial Lyapunov function** $V_\tau(W, M)$ (formally verified in Lean 4 in [HebbianQuarticLyapunov.lean](HebbianQuarticLyapunov.lean)). Compared with earlier pre-$V_\tau$ general-$k$ manuscripts ([HebbianGeneralCollapse.md](HebbianGeneralCollapse.md), [HebbianSpectralPeeling.md](HebbianSpectralPeeling.md), [HebbianGlobalStability.md](HebbianGlobalStability.md)), $V_\tau$ produces an **exact orthogonal block dissipation inequality** $\mathcal{D}_r(X, B) \le \mathcal{D}_k(W, M) = \dot V_\tau(W, M)$ that yields direct convergence of the surviving active block $(X, B) \to (X_*, B_*)$ *before* the fast-time decay estimate. This eliminates six heavy machinery blocks at once:
1. the cubic trace barrier $H$,
2. the unit-window spectral-subspace continuity bound $\|P_r(t+h) - P_r(t)\| = O(e^{-t})$,
3. the $C$-compression lower bound $X X^\top - 2\tau B^2 \succeq c_0 I_r$,
4. the moving-average matrix $S_0(t)$ and time-varying Riesz projectors $P_\pm(t)$ in the signed-energy argument (replaced by **constant** projectors $P_+ = I_n - \Pi_*$, $P_- = \Pi_*$ with $\dot P_\pm \equiv 0$),
5. the cutoff flow $\phi_t$ and shadow orbit $b(t) = \phi_{-t}(z(t))$, and
6. the entire interior spectral-peeling / dimension-preserving induction / Benaïm internal chain-transitivity machinery (and Hirsch–Pugh–Shub invariant-manifold black boxes, replaced throughout by the 8-line Lean-verified Trapped-Fiber Cone Lemma).

Every identity, block ODE, collapsing trajectory (including $k=3, r=1, q=2$ and $k=4, r=2, q=2$ with repeated eigenvalues of $A$, ill-conditioned collapsing $2 \times 2$ block $D$, and nontrivial frame rotation), boundary fast-time Jacobian, and interior equilibrium linearization is independently cross-checked to machine precision in pure Python in [sub5_verify_collapse.py](sub5_verify_collapse.py).

---

## Statements of the Main Theorems

Consider the continuous-time Hebbian/anti-Hebbian ODE on the open phase space $\mathcal{M} := \mathbb{R}^{k \times n} \times \mathrm{Sym}^{++}_k$:
$$
F = M^{-1} W, \qquad
\dot W = 2(F A - W) = 2(M^{-1} W A - W), \qquad
\tau \dot M = F A F^\top - M = M^{-1} W A W^\top M^{-1} - M. \tag{ODE}
$$
Endow $\mathcal{M}$ with Lebesgue measure in the $kn + \frac{k(k+1)}{2}$ independent real coordinates (all entries of $W$ and the upper-triangular entries of symmetric $M$). Global forward existence in $\mathcal{M}$ for all $(W_0, M_0) \in \mathcal{M}$ and all $\tau > 0$ is established in [Lipshutz and Lipshutz, Theorem 1 / Appendix A Theorem 3](https://arxiv.org/html/2601.13170v1). Throughout, write $\ell := \lambda_{\min}(A) > 0$ and $h := \lambda_{\max}(A) > 0$, and denote the Frobenius norm by $\|\cdot\|_F$ and the operator ($2 \to 2$) norm by $\|\cdot\|_{\mathrm{op}}$.

**Theorem A (General-$k$ Almost-Sure Singular-Boundary Persistence).**
Let $1 \le k < n$, let $A \in \mathrm{Sym}^{++}_n$ (arbitrary eigenvalue multiplicities allowed), and fix $0 < \tau < 1/2$. For Lebesgue-almost every $(W_0, M_0) \in \mathcal{M}$, the forward solution $(W(t), M(t))$ of (ODE) is uniformly bounded on $[0, \infty)$ and satisfies
$$
\liminf_{t \to \infty} \lambda_{\min}(M(t)) \ge 2\tau \lambda_{\min}(A) > 0.
$$
In particular, $(W(t), M(t))$ has compact closure inside $\mathcal{M}$.

**Theorem B (Global Point Convergence to the Principal Subspace).**
Let $1 \le k < n$, let $A \in \mathrm{Sym}^{++}_n$ have descending eigenvalues satisfying the outer spectral gap $\lambda_k(A) > \lambda_{k+1}(A)$ (all other multiplicities allowed), and fix $0 < \tau \le 1/2$. For Lebesgue-almost every $(W_0, M_0) \in \mathcal{M}$, the solution $(W(t), M(t))$ of (ODE) converges (at an exponential rate on the tail) to a **single** equilibrium $(W_*, M_*) \in \mathcal{M}$ whose filter $F_* = M_*^{-1} W_*$ has orthonormal rows ($F_* F_*^\top = I_k$) spanning the principal $k$-dimensional eigenspace of $A$. The null exception set may depend on $(A, k, n, \tau)$.

---

## Section 1. Exact Global Quartic Lyapunov Function $V_\tau$ and Explicit Coercivity

For every $k, n \ge 1$, symmetric $A \in \mathrm{Sym}_n$, $0 < \tau < 1/2$, and $(W, M) \in \mathcal{M}$, define the quartic polynomial
$$
V_\tau(W, M) := \frac12 \operatorname{tr}(M W A W^\top) - \frac12 \operatorname{tr}(M^2 W W^\top) + \frac18 \operatorname{tr}(M^4) - \frac{1}{4(1 - 2\tau)} \|W W^\top - M^2\|_F^2. \tag{1.1}
$$

**Proposition 1.1 (Exact Cone Reformulation, Monotonicity, and Zero Characterization).**
For every $0 < \tau < 1/2$, $A \in \mathrm{Sym}^{++}_n$, and $(W, M) \in \mathcal{M}$:
1. *(Cone form)* Setting $C := W W^\top - 2\tau M^2$,
   $$
   V_\tau(W, M) = \frac12 \operatorname{tr}(M W A W^\top) - \frac{1}{4(1 - 2\tau)} \|W W^\top - 2\tau M^2\|_F^2 - \frac{1 + 4\tau}{8} \|M^2\|_F^2. \tag{1.2}
   $$
2. *(Exact dissipation identity)* Along every solution $(W(t), M(t))$ of (ODE),
   $$
   \frac{d}{dt} V_\tau(W(t), M(t)) = \mathcal{D}_k(W(t), M(t)) \ge 0, \tag{1.3}
   $$
   where the nonnegative dissipation functional is
   $$
   \mathcal{D}_k(W, M) := \frac12 \|M \, \mathrm{rhs}_W(A, W, M)\|_F^2 + \frac{\tau}{2} \|M^{1/2} \, \mathrm{rhs}_M(\tau, A, W, M) \, M^{1/2}\|_F^2 + \frac{2}{1 - 2\tau} \|W W^\top - M^2\|_F^2. \tag{1.4}
   $$
   Here $\mathrm{rhs}_W(A, W, M) = 2(M^{-1} W A - W)$ and $\mathrm{rhs}_M(\tau, A, W, M) = \tau^{-1}(M^{-1} W A W^\top M^{-1} - M)$, so $M \, \mathrm{rhs}_W = 2(W A - M W)$ and $\|M^{1/2} \mathrm{rhs}_M M^{1/2}\|_F^2 = \operatorname{tr}(\mathrm{rhs}_M M \mathrm{rhs}_M M)$.
3. *(Strict Lyapunov property)* $\mathcal{D}_k(W, M) = 0$ if and only if $\mathrm{rhs}_W(A, W, M) = 0$ and $\mathrm{rhs}_M(\tau, A, W, M) = 0$.

*Proof.* All three parts are formally verified in Lean 4 without `sorry` in [HebbianQuarticLyapunov.lean](HebbianQuarticLyapunov.lean) (`V_tau_eq_cone_form`, `V_tau_hasDerivWithinAt`, `V_tau_deriv_nonneg`, `V_tau_deriv_eq_zero_iff`). For self-containment: (1.2) is a direct expansion of the Frobenius squares using $\operatorname{tr}(W W^\top M^2) = \operatorname{tr}(M^2 W W^\top)$; for (1.3), write $W_2 = \frac12\operatorname{tr}(M W A W^\top) - \frac12\operatorname{tr}(M^2 W W^\top) + \frac18\operatorname{tr}(M^4)$, $P = \dot W$, $Q = \dot M$, $D = W W^\top - M^2$, and substitute $M P = 2(W A - M W)$ and $W A W^\top = M^3 + \tau M Q M$ to get $\dot W_2 = \frac12\|M P\|_F^2 + \frac{\tau}{2}\operatorname{tr}(Q M Q M) - \frac12\operatorname{tr}((Q M + M Q) D)$, while $\dot D = -4 D - (1 - 2\tau)(Q M + M Q)$ cancels the cross term exactly when subtracting $\frac{1}{4(1-2\tau)}\|D\|_F^2$. $\square$

**Proposition 1.2 (Explicit Global Coercivity, Uniform Boundedness, and $L^2$ Dissipation).**
For every $0 < \tau < 1/2$, $A \in \mathrm{Sym}^{++}_n$ with $h = \lambda_{\max}(A)$, and $(W, M) \in \mathcal{M}$,
$$
V_\tau(W, M) \le C_0(k, h, \tau) - \frac{1}{8(1 - 2\tau)} \|W W^\top - 2\tau M^2\|_F^2 - \frac{1 + 4\tau}{16} \|M^2\|_F^2, \tag{1.5}
$$
where
$$
C_0(k, h, \tau) := \frac{2 h^4 (1 - 2\tau)^2 k}{1 + 4\tau} + \frac{3456 \, \tau^4 h^4 k}{(1 + 4\tau)^3}.
$$
Consequently, along **every** forward solution $(W(t), M(t))$ of (ODE):
1. $\|W(t)\|_F$ and $\|M(t)\|_F$ are uniformly bounded on $[0, \infty)$;
2. $\lim_{t \to \infty} V_\tau(W(t), M(t)) = V_\infty \le C_0(k, h, \tau)$ exists and is finite; and
3. the total dissipation is unconditionally integrable:
   $$
   \int_0^\infty \mathcal{D}_k(W(t), M(t)) \, dt = V_\infty - V_\tau(W_0, M_0) < \infty. \tag{1.6}
   $$

*Proof.* Set $C = W W^\top - 2\tau M^2$. Since $M \succ 0$ and $A \preceq h I_n$,
$$
\operatorname{tr}(M W A W^\top) = \operatorname{tr}(M^{1/2} W A W^\top M^{1/2}) \le h \operatorname{tr}(M W W^\top) = h \operatorname{tr}(M C) + 2\tau h \operatorname{tr}(M^3).
$$
By Cauchy–Schwarz and $\|M\|_F^2 = \operatorname{tr}(M^2) = \langle I_k, M^2 \rangle_F \le \sqrt{k}\,\|M^2\|_F$:
1. Using $ab \le \varepsilon a^2 + \frac{1}{4\varepsilon} b^2$ twice:
   $$
   \frac{h}{2}\operatorname{tr}(M C) \le \frac{h}{2}\|M\|_F\|C\|_F \le \frac{1}{8(1 - 2\tau)}\|C\|_F^2 + \frac{h^2(1 - 2\tau)}{2}\|M\|_F^2
   $$
   $$
   \le \frac{1}{8(1 - 2\tau)}\|C\|_F^2 + \frac{h^2(1 - 2\tau)\sqrt{k}}{2}\|M^2\|_F \le \frac{1}{8(1 - 2\tau)}\|C\|_F^2 + \frac{1 + 4\tau}{32}\|M^2\|_F^2 + \frac{2 h^4 (1 - 2\tau)^2 k}{1 + 4\tau}.
   $$
2. Since $\operatorname{tr}(M^3) = \langle M, M^2 \rangle_F \le \|M\|_F \|M^2\|_F \le k^{1/4}\|M^2\|_F^{3/2}$, Young's inequality $ab \le \frac34 a^{4/3} + \frac14 b^4$ gives
   $$
   \tau h \operatorname{tr}(M^3) \le \left(\left(\frac{1 + 4\tau}{24}\right)^{3/4} \|M^2\|_F^{3/2}\right) \left(\tau h k^{1/4}\left(\frac{24}{1 + 4\tau}\right)^{3/4}\right) \le \frac{1 + 4\tau}{32}\|M^2\|_F^2 + \frac{3456\,\tau^4 h^4 k}{(1 + 4\tau)^3}.
   $$
Substituting (1) and (2) into (1.2) yields (1.5). Along any solution, monotonicity $V_\tau(W(t), M(t)) \ge V_\tau(W_0, M_0)$ combined with (1.5) uniformly bounds $\|M(t)^2\|_F$ (hence $\|M(t)\|_F$) and $\|C(t)\|_F$ (hence $\|W(t) W(t)^\top\|_F$ and $\|W(t)\|_F^2 = \operatorname{tr}(W W^\top) \le \sqrt{k}\|W W^\top\|_F$) on $[0, \infty)$. Since $V_\tau(W(t), M(t))$ is nondecreasing and bounded above by $C_0(k, h, \tau)$, it has a finite limit $V_\infty$, giving (1.6). $\square$

---

## Section 2. Courant–Fischer Spectral Dichotomy and Exclusion of Complete Collapse ($r = 0$)

We first record two exact matrix differential relations valid for every solution of (ODE) on $[0, \infty)$:
1. Setting $C(t) := W(t) W(t)^\top - 2\tau M(t)^2$, direct differentiation gives
   $$
   \dot C + 4 C = 4(1 - 2\tau) M^2 \succeq 0 \qquad (0 < \tau \le 1/2), \tag{2.1}
   $$
   so $(e^{4t} C(t))' \succeq 0$ and hence
   $$
   C(t) \succeq e^{-4t} C(0) \succeq -K e^{-4t} I_k, \qquad K := \max\!\big(0, -\lambda_{\min}(C(0))\big) \ge 0. \tag{2.2}
   $$
2. Since $\tau \dot M + M = F A F^\top \succeq 0$, $(e^{t/\tau} M(t))' \succeq 0$, so
   $$
   M(t) \succeq e^{-(t - s)/\tau} M(s) \qquad \text{for all } t \ge s \ge 0. \tag{2.3}
   $$

**Lemma 2.1 (Spectral Dichotomy for All Ordered Eigenvalues, Arbitrary Collisions Allowed).**
Let $m_1(t) \ge m_2(t) \ge \cdots \ge m_k(t) > 0$ be the ordered eigenvalues of $M(t)$. For each $i \in \{1, \dots, k\}$, **either**
$$
m_i(t) = O(e^{-2t}) \quad (t \to \infty)
\qquad\text{or}\qquad
\liminf_{t \to \infty} m_i(t) \ge 2\tau \ell. \tag{2.4}
$$

*Proof.* Fix $i$ and set $u(t) := m_i(t)$. By Weyl's inequality, $|u(t) - u(s)| \le \|M(t) - M(s)\|_{\mathrm{op}}$; since $M$ is $C^1$, $u$ is locally Lipschitz on $[0, \infty)$, hence absolutely continuous on compact intervals and differentiable almost everywhere.

Let $t_0 \ge 0$ be any point where $u'(t_0)$ exists. Let $V_i \subset \mathbb{R}^k$ be the $i$-dimensional subspace spanned by orthonormal eigenvectors of $M(t_0)$ corresponding to $m_1(t_0), \dots, m_i(t_0)$, so $v^\top M(t_0) v \ge u(t_0)$ for every unit $v \in V_i$. By the Courant–Fischer min-max characterization, for every $t \ge 0$,
$$
u(t) = \max_{\dim V = i} \min_{v \in V,\,\|v\|=1} v^\top M(t) v \ge \min_{v \in V_i,\,\|v\|=1} v^\top M(t) v.
$$
Choose $h_m \downarrow 0$ and unit vectors $v_m \in V_i$ attaining $\min_{v \in V_i, \|v\|=1} v^\top M(t_0 + h_m) v$. Passing to a convergent subsequence $v_m \to v \in V_i$ ($\|v\| = 1$), continuity of $u$ and $M$ gives
$$
u(t_0) \le v_m^\top M(t_0) v_m = v_m^\top M(t_0 + h_m) v_m + O(h_m) \le u(t_0 + h_m) + O(h_m) \to u(t_0),
$$
so $v^\top M(t_0) v = u(t_0)$. Because $M(t_0)|_{V_i} \succeq u(t_0) I_{V_i}$, any unit vector $v \in V_i$ attaining $v^\top M(t_0) v = u(t_0)$ must be an eigenvector: $M(t_0) v = u(t_0) v$. Moreover,
$$
u(t_0 + h_m) - u(t_0) \ge v_m^\top M(t_0 + h_m) v_m - v_m^\top M(t_0) v_m = h_m v_m^\top \dot M(t_0) v_m + o(h_m).
$$
Dividing by $h_m$ and letting $m \to \infty$ gives $u'(t_0) \ge v^\top \dot M(t_0) v$. Since $M(t_0) v = u(t_0) v$, $A \succeq \ell I_n$, and (2.2) gives $W W^\top \succeq 2\tau M^2 - K e^{-4t} I_k$,
$$
\tau u'(t_0) \ge \tau v^\top \dot M(t_0) v = \frac{v^\top W A W^\top v}{u(t_0)^2} - u(t_0) \ge \ell \frac{v^\top W W^\top v}{u(t_0)^2} - u(t_0) \ge \ell\!\left(2\tau - \frac{K e^{-4 t_0}}{u(t_0)^2}\right) - u(t_0). \tag{2.5}
$$

If $K = 0$, then $(e^{t/\tau} u(t))' \ge 2\ell e^{t/\tau}$ a.e.; integrating by absolute continuity immediately gives $\liminf_{t \to \infty} u(t) \ge 2\tau\ell$.

Suppose $K > 0$. Define the barrier $b(t) := \sqrt{K/\tau}\, e^{-2t}$ and choose $T_b \ge 0$ so that $b(T_b) < \tau\ell$.
- If $u(t) \le b(t)$ for all $t \ge T_b$, then $u(t) = O(e^{-2t})$.
- Otherwise, there exists $s_0 \ge T_b$ with $u(s_0) > b(s_0)$. We claim $u(t) > b(t)$ for all $t \ge s_0$. Suppose for contradiction that $t_1 := \inf\{t > s_0 : u(t) \le b(t)\} < \infty$. By continuity, $u(t_1) = b(t_1)$ and $u(t) \ge b(t)$ on $[s_0, t_1]$. Hence $K e^{-4t}/u(t)^2 \le \tau$ on $[s_0, t_1]$, so (2.5) gives $\tau u'(t) + u(t) \ge \tau\ell$ a.e. on $[s_0, t_1]$. Integrating $(e^{t/\tau} u(t))' \ge \ell e^{t/\tau}$ from $s_0$ to $t_1$ yields
  $$
  u(t_1) \ge e^{-(t_1 - s_0)/\tau} u(s_0) + \big(1 - e^{-(t_1 - s_0)/\tau}\big)\tau\ell \ge \min(u(s_0), \tau\ell) > b(s_0) \ge b(t_1),
  $$
  contradicting $u(t_1) = b(t_1)$. Thus $u(t) > b(t)$ for all $t \ge s_0$, and the same integration on $[s_0, t]$ yields $\liminf_{t \to \infty} u(t) \ge \tau\ell > 0$. Therefore $K e^{-4t}/u(t)^2 \to 0$. For any $\varepsilon \in (0, 2\tau)$, picking $T_\varepsilon \ge s_0$ with $K e^{-4t}/u(t)^2 \le \varepsilon$ on $[T_\varepsilon, \infty)$ gives $\tau u' + u \ge (2\tau - \varepsilon)\ell$ a.e. on $[T_\varepsilon, \infty)$, hence $\liminf_{t \to \infty} u(t) \ge (2\tau - \varepsilon)\ell$. Letting $\varepsilon \downarrow 0$ yields $\liminf_{t \to \infty} u(t) \ge 2\tau\ell$. $\square$

**Lemma 2.2 (Exclusion of Complete Collapse $r = 0$).**
For every $(W_0, M_0) \in \mathcal{M}$ with $W_0 \ne 0$, the largest eigenvalue $m_1(t) = \lambda_{\max}(M(t))$ cannot converge to $0$; consequently $\liminf_{t \to \infty} m_1(t) \ge 2\tau\ell > 0$.

*Proof.* Rotate inputs into an orthonormal eigenbasis of $A = \operatorname{diag}(\lambda_1, \dots, \lambda_n)$ ($\lambda_j > 0$). Each column $w_j(t) \in \mathbb{R}^k$ of $W(t)$ solves the decoupled smooth linear ODE $\dot w_j = 2(\lambda_j M(t)^{-1} - I_k) w_j$. Since $W_0 \ne 0$, some column satisfies $w_j(0) \ne 0$, hence $w_j(t) \ne 0$ for all $t \ge 0$ by uniqueness for linear ODEs. Differentiating gives
$$
\frac{d}{dt}\log\|w_j(t)\|_2 = \frac{2(\lambda_j w_j^\top M(t)^{-1} w_j - \|w_j\|_2^2)}{\|w_j\|_2^2} \ge 2\!\left(\frac{\lambda_j}{m_1(t)} - 1\right).
$$
If $m_1(t) \to 0$, then $(\log\|w_j\|)' \to +\infty$, forcing $\|w_j(t)\|_2 \to \infty$ and contradicting the uniform boundedness of $W(t)$ from Proposition 1.2. Lemma 2.1 therefore forces $\liminf_{t \to \infty} m_1(t) \ge 2\tau\ell$. $\square$

**Consequence of Section 2.** Discard the Lebesgue-null hyperplane $\{W_0 = 0\}$. For $k = 1$, Lemma 2.2 already completes Theorem A! For $k \ge 2$, every trajectory that fails $\liminf_{t \to \infty} \lambda_{\min}(M(t)) \ge 2\tau\ell$ has a unique **asymptotic rank** $r \in \{1, \dots, k - 1\}$ (with $q := k - r \in \{1, \dots, k - 1\}$) and a tail $[T_0, \infty)$ on which
$$
m_1(t) \ge \cdots \ge m_r(t) \ge c_* > 0, \qquad 0 < m_{r+1}(t) \le \cdots \le m_k(t) \le C_0 e^{-2t}, \qquad \frac{m_{r+1}(t)}{m_r(t)} \le \frac12. \tag{2.6}
$$
Fix such a collapsing trajectory and its splitting $(r, q)$ throughout Sections 3–5. All trajectory-dependent constants $C, c > 0$ below are allowed to depend on this trajectory.

---

## Section 3. Kato Parallel-Transport Block Frame, Sylvester Series, and $L^1$ Tail Bounds

On the separated tail $[T_0, \infty)$, let $P_r(t)$ and $P_q(t) = I_k - P_r(t)$ be the orthogonal projections onto the spectral subspaces of $M(t)$ corresponding to $\{m_1, \dots, m_r\}$ and $\{m_{r+1}, \dots, m_k\}$, respectively. Because the two spectral clusters stay separated by a uniform gap (at least $c_*/2 > 0$), the Riesz integral formula
$$
P_r(t) = \frac{1}{2\pi i} \oint_\Gamma (z I_k - M(t))^{-1} dz
$$
(for a fixed contour $\Gamma \subset \mathbb{C}$ enclosing $[c_*, \sup m_1]$ and excluding $[0, c_*/2]$) shows that $P_r(t)$ and $P_q(t)$ are $C^\infty$ functions of $t$ on $[T_0, \infty)$—**even across arbitrary eigenvalue collisions inside the large cluster or inside the small cluster**.

Construct an adapted **parallel-transported orthogonal frame** $Q(t) \in O(k)$ on $[T_0, \infty)$ via Kato's ODE:
$$
\dot Q(t) = K(t) Q(t), \qquad K(t) := [\dot P_r(t), P_r(t)] = \dot P_r(t) P_r(t) - P_r(t) \dot P_r(t), \tag{3.1}
$$
with initial orthogonal frame $Q(T_0) \in O(k)$ satisfying $Q(T_0)^\top P_r(T_0) Q(T_0) = \operatorname{diag}(I_r, 0)$. Since $K^\top = -K$, $Q(t) \in O(k)$ for all $t \ge T_0$. Using $P_r^2 = P_r \implies P_r \dot P_r P_r = 0$ and $\dot P_r P_r + P_r \dot P_r = \dot P_r$, one checks $K P_r - P_r K = \dot P_r$, hence $\frac{d}{dt}(Q^\top P_r Q) = Q^\top(\dot P_r - K P_r + P_r K)Q = 0$, so $Q(t)^\top P_r(t) Q(t) \equiv \operatorname{diag}(I_r, 0)$. Moreover $P_r K P_r = 0$ and $P_q K P_q = 0$, so both diagonal blocks of $Q^\top \dot Q = Q^\top K Q$ vanish identically!

Write the block variables in this parallel frame:
$$
Q^\top M Q = \begin{pmatrix} B & 0 \\ 0 & D \end{pmatrix}, \qquad
Q^\top W = \begin{pmatrix} X \\ Y \end{pmatrix}, \qquad
f := D^{-1} Y, \qquad
Q^\top \dot Q = \begin{pmatrix} 0 & -U \\ U^\top & 0 \end{pmatrix}, \tag{3.2}
$$
where $B(t) \in \mathrm{Sym}^{++}_r$ satisfies $c_* I_r \preceq B(t) \preceq C_M I_r$, $D(t) \in \mathrm{Sym}^{++}_q$ satisfies $\|D(t)\|_{\mathrm{op}} \le C_0 e^{-2t}$, $X(t) \in \mathbb{R}^{r \times n}$, $Y(t), f(t) \in \mathbb{R}^{q \times n}$, and $U(t) \in \mathbb{R}^{r \times q}$.

**Lemma 3.1 (Exact Block ODEs, Condition-Number-Free Remainder, and $L^1$ Tail Bounds).**
On $[T_0, \infty)$:
1. The block variables satisfy the exact coupled ODEs:
   $$
   \begin{aligned}
   B U - U D &= \frac{1}{\tau} B^{-1} X A f^\top, &
   \dot X &= 2 B^{-1} X A - 2 X + U Y, \\
   \tau \dot B &= B^{-1} X A X^\top B^{-1} - B, &
   \dot Y &= 2 f A - 2 Y - U^\top X, \\
   \tau \dot D &= f A f^\top - D. & &
   \end{aligned} \tag{3.3}
   $$
2. For all $t \ge T_0$ (where $\|D\|_{\mathrm{op}} \|B^{-1}\|_{\mathrm{op}} \le 1/2$), the Sylvester solution expands as the norm-convergent geometric series
   $$
   U^\top = \frac{1}{\tau} \sum_{j=0}^\infty D^j f A X^\top B^{-j-2}, \tag{3.4}
   $$
   giving $\|U\|_F \le C \|f\|_F$ and the condition-number-free row equation
   $$
   \dot Y = D^{-1} Y L + R, \qquad L := 2 A - \frac{1}{\tau} A X^\top B^{-2} X, \qquad \|R\|_F \le C \|Y\|_F, \tag{3.5}
   $$
   where $C > 0$ does **not** depend on $\|D\|_{\mathrm{op}}\|D^{-1}\|_{\mathrm{op}}$.
3. The disappearing rows satisfy the tail integral bounds
   $$
   \int_t^\infty \|f(s)\|_F^2 \, ds = O(e^{-2t}), \qquad
   \int_t^\infty \|f(s)\|_F \, ds = O(e^{-t}), \qquad
   \int_t^\infty \|U(s)\|_F \, ds = O(e^{-t}), \tag{3.6}
   $$
   and hence $Q(t)$ converges exponentially to a single orthogonal matrix $Q_* \in O(k)$ as $t \to \infty$. Furthermore, the additive forcing $E(t) := U(t) Y(t)$ in the active $\dot X$ equation satisfies
   $$
   \int_t^\infty \|E(s)\|_F \, ds = O(e^{-4t}). \tag{3.7}
   $$

*Proof.*
(1) Differentiating $Q^\top M Q = \operatorname{diag}(B, D)$ gives $\operatorname{diag}(\dot B, \dot D) = [Q^\top M Q, Q^\top \dot Q] + Q^\top \dot M Q$. Since $Q^\top F = \binom{B^{-1} X}{f}$ and
$$
\left[\begin{pmatrix} B & 0 \\ 0 & D \end{pmatrix}, \begin{pmatrix} 0 & -U \\ U^\top & 0 \end{pmatrix}\right]
= \begin{pmatrix} 0 & -(B U - U D) \\ -(U^\top B - D U^\top) & 0 \end{pmatrix},
$$
equating the four blocks yields the $\dot B$, $\dot D$, and Sylvester equations in (3.3). Differentiating $Q^\top W = \binom{X}{Y}$ gives $\binom{\dot X}{\dot Y} = -(Q^\top \dot Q)\binom{X}{Y} + 2\big((Q^\top F) A - \binom{X}{Y}\big)$, yielding the $\dot X$ and $\dot Y$ equations.

(2) Taking transposes in the Sylvester equation and multiplying on the right by $B^{-1}$ gives $U^\top - D U^\top B^{-1} = \tau^{-1} f A X^\top B^{-2}$. Since $\|D\|_{\mathrm{op}}\|B^{-1}\|_{\mathrm{op}} \le 1/2$, inverting the contraction $Z \mapsto D Z B^{-1}$ gives (3.4) and $\|U\|_F \le C\|f\|_F$. Crucially, for every $j \ge 1$ we have the algebraic cancellation $D^j f = D^{j-1}(D f) = D^{j-1} Y$! Isolating the $j = 0$ term in $U^\top X$ therefore gives
$$
\dot Y = 2 D^{-1} Y A - 2 Y - \frac{1}{\tau} D^{-1} Y A X^\top B^{-2} X - \frac{1}{\tau} \sum_{j=1}^\infty D^{j-1} Y A X^\top B^{-j-2} X = D^{-1} Y L + R,
$$
where $\|R\|_F \le \big(2 + \frac{2}{\tau}\|A\|_{\mathrm{op}}\|X\|_{\mathrm{op}}^2\|B^{-1}\|_{\mathrm{op}}^3\big)\|Y\|_F \le C\|Y\|_F$, completely independent of $\|D^{-1}\|_{\mathrm{op}}$.

(3) Taking the trace of $\tau \dot D = f A f^\top - D$ and using $A \succeq \ell I_n$ gives $\ell \|f\|_F^2 \le \operatorname{tr}(f A f^\top) = \tau(\operatorname{tr} D)' + \operatorname{tr} D$. Integrating over $[t, T]$ and letting $T \to \infty$ (using $\operatorname{tr} D(T) \to 0$ and $\operatorname{tr} D(s) \le q C_0 e^{-2s}$) yields
$$
\ell \int_t^\infty \|f(s)\|_F^2 \, ds \le -\tau \operatorname{tr} D(t) + \int_t^\infty \operatorname{tr} D(s) \, ds \le \frac{q C_0}{2} e^{-2t}.
$$
Summing Cauchy–Schwarz over unit intervals $[t+m, t+m+1]$ ($m = 0, 1, \dots$) gives $\int_t^\infty \|f\|_F \le C' \sum_{m=0}^\infty e^{-(t+m)} = O(e^{-t})$. Since $\|U\|_F \le C\|f\|_F$ and $\|\dot Q\|_F = \sqrt{2}\|U\|_F$, we get $\int_t^\infty \|U\|_F = O(e^{-t})$ and $Q(t) \to Q_* \in O(k)$. Finally, $\|U Y\|_F = \|U D f\|_F \le C \|D\|_{\mathrm{op}} \|f\|_F^2 \le C' e^{-2s} \|f(s)\|_F^2$, whose integral over $[t, \infty)$ is $O(e^{-4t})$. $\square$

---

## Section 4. Direct Convergence of the Active Block $(X(t), B(t)) \to (X_*, B_*)$ via $V_\tau$

This is the key simplification powered by $V_\tau$: we obtain exact point convergence of the active block $(X, B)$ **directly at the end of Section 3**, with zero spectral peeling, zero shadow orbit, and zero chain transitivity.

**Lemma 4.1 (Exact Orthogonal Block Dissipation Identity).**
At every $t \ge T_0$, in the block frame (3.2), the full $k$-output dissipation $\mathcal{D}_k(W, M)$ decomposes as an exact sum of nonnegative squares:
$$
\mathcal{D}_k(W, M) = \mathcal{D}_r(X, B) + \mathcal{D}_q(Y, D) + \frac{1}{\tau}\|B^{-1/2} X A Y^\top D^{-1/2}\|_F^2 + \frac{4}{1 - 2\tau}\|X Y^\top\|_F^2. \tag{4.1}
$$
In particular,
$$
0 \le \mathcal{D}_r(X(t), B(t)) \le \mathcal{D}_k(W(t), M(t)) = \frac{d}{dt} V_\tau(W(t), M(t)) \qquad \text{for all } t \ge T_0. \tag{4.2}
$$

*Proof.* Conjugating each of the three Frobenius-norm terms in (1.4) by the orthogonal matrix $Q$ preserves Frobenius norms:
1. $Q^\top (M \, \mathrm{rhs}_W(A, W, M)) = 2(Q^\top W A - Q^\top M Q Q^\top W) = 2\binom{X A - B X}{Y A - D Y} = \binom{B\,\mathrm{rhs}_W(A, X, B)}{D\,\mathrm{rhs}_W(A, Y, D)}$.
2. Since $Q^\top M^{\pm 1/2} Q = \operatorname{diag}(B^{\pm 1/2}, D^{\pm 1/2})$ and $\tau M^{1/2} \mathrm{rhs}_M M^{1/2} = M^{-1/2} W A W^\top M^{-1/2} - M^2$,
   $$
   \tau Q^\top (M^{1/2} \mathrm{rhs}_M M^{1/2}) Q = \begin{pmatrix} B^{-1/2} X A X^\top B^{-1/2} - B^2 & B^{-1/2} X A Y^\top D^{-1/2} \\ D^{-1/2} Y A X^\top B^{-1/2} & D^{-1/2} Y A Y^\top D^{-1/2} - D^2 \end{pmatrix}.
   $$
   The $(1, 1)$ block is $\tau B^{1/2} \mathrm{rhs}_M(\tau, A, X, B) B^{1/2}$ and the $(2, 2)$ block is $\tau D^{1/2} \mathrm{rhs}_M(\tau, A, Y, D) D^{1/2}$, while the two symmetric off-diagonal blocks contribute $\frac{\tau}{2} \cdot \frac{2}{\tau^2}\|B^{-1/2} X A Y^\top D^{-1/2}\|_F^2$.
3. $Q^\top(W W^\top - M^2) Q = \begin{pmatrix} X X^\top - B^2 & X Y^\top \\ Y X^\top & Y Y^\top - D^2 \end{pmatrix}$, whose off-diagonal blocks contribute $\frac{2}{1-2\tau} \cdot 2\|X Y^\top\|_F^2$.
Summing the squared Frobenius norms of all blocks gives (4.1), hence (4.2). $\square$

**Proposition 4.2 (Convergence of the Active Block to a Rank-$r$ Equilibrium Manifold).**
As $t \to \infty$, $\mathcal{D}_r(X(t), B(t)) \to 0$. Consequently, the $\omega$-limit set $\Omega_{X, B}$ of $(X(t), B(t))$ is a nonempty, compact, connected subset of a single compact smooth rank-$r$ equilibrium manifold $N = \mathcal{E}_{r, \alpha} \subset \mathbb{R}^{r \times n} \times \mathrm{Sym}^{++}_r$, and $\operatorname{dist}((X(t), B(t)), N) \to 0$.

*Proof.* By (1.6) and (4.2), $\int_{T_0}^\infty \mathcal{D}_r(X(t), B(t)) \, dt < \infty$. On $[T_0, \infty)$, $(X(t), B(t))$ stays in the compact set $K_r := \{(X, B) : \|X\|_F \le C_W, \, c_* I_r \preceq B \preceq C_M I_r\} \subset \mathbb{R}^{r \times n} \times \mathrm{Sym}^{++}_r$, on which $\mathcal{D}_r$ is smooth (hence Lipschitz). Furthermore, $\dot B(t)$ is uniformly bounded on $[T_0, \infty)$, and $\dot X(t) = v_0(t) + E(t)$ where $v_0(t) = 2 B^{-1} X A - 2 X$ is uniformly bounded and $\|E(\cdot)\|_F \in L^1([T_0, \infty))$ by (3.7). For any $t \ge T_0$ and $h \ge 0$,
$$
\|X(t + h) - X(t)\|_F \le C_v h + \int_t^{t + h} \|E(s)\|_F \, ds.
$$
Because $\|E\|_F \in L^1([T_0, \infty))$, $\sup_{t \ge T_0} \int_t^{t+h} \|E(s)\|_F \, ds \to 0$ as $h \downarrow 0$. Thus $t \mapsto (X(t), B(t))$, and hence $g(t) := \mathcal{D}_r(X(t), B(t))$, is uniformly continuous on $[T_0, \infty)$. By Barbalat's Lemma (if $g(t_m) \ge \varepsilon$ along $t_m \to \infty$, uniform continuity gives $g \ge \varepsilon/2$ on disjoint intervals of fixed length $\delta$, contradicting $\int_{T_0}^\infty g < \infty$), we conclude $\mathcal{D}_r(X(t), B(t)) \to 0$.

By compactness of $K_r$ and continuity of $(X, B)$, the $\omega$-limit set $\Omega_{X, B} \subset K_r$ is nonempty, compact, and connected. Every $(X_\infty, B_\infty) \in \Omega_{X, B}$ satisfies $B_\infty \succ 0$ and $\mathcal{D}_r(X_\infty, B_\infty) = 0$, so by Proposition 1.1(3) it is an interior rank-$r$ equilibrium: with $F = B^{-1} X$, $\mathrm{rhs}_W = 0 \iff F A = B F$ and $\mathrm{rhs}_M = 0 \iff F A F^\top = B$, which together are equivalent to $F F^\top = I_r$ and $\operatorname{row}(F)$ being an $r$-dimensional $A$-invariant subspace (with $B = F A F^\top$ and $X = B F$).

Let $\mu_1 > \cdots > \mu_d > 0$ be the distinct eigenvalues of $A$ with eigenspaces $E_1, \dots, E_d$ of multiplicities $d_1, \dots, d_d$. Every $r$-dimensional $A$-invariant subspace $S$ splits as $S = \bigoplus_{a=1}^d (S \cap E_a)$ with occupation tuple $\alpha = (m_1, \dots, m_d)$, $0 \le m_a \le d_a$, $\sum_a m_a = r$. The rank-$r$ equilibrium set $\mathcal{E}_r$ is the finite union of subsets $\mathcal{E}_{r, \alpha}$ indexed by these tuples. Each $\mathcal{E}_{r, \alpha}$ is a single smooth orbit of the compact Lie group $O(r) \times \prod_{a=1}^d O(E_a)$ acting by $(R, (O_a)) \cdot (X, B) = (R X O^\top, R B R^\top)$, hence is a compact embedded smooth submanifold of dimension
$$
\dim \mathcal{E}_{r, \alpha} = \frac{r(r - 1)}{2} + \sum_{a=1}^d m_a(d_a - m_a). \tag{4.3}
$$
Distinct tuples $\alpha \ne \alpha'$ yield distinct ordered spectra of $B$, so the finitely many compact submanifolds $\mathcal{E}_{r, \alpha}$ are pairwise disjoint. Connectedness of $\Omega_{X, B}$ places $\Omega_{X, B} \subset N := \mathcal{E}_{r, \alpha}$ for a single tuple $\alpha$, and compactness gives $\operatorname{dist}((X(t), B(t)), N) \to 0$. $\square$

**Lemma 4.3 (Normal Hyperbolicity of Every Interior Equilibrium Manifold $\mathcal{E}_{r, \alpha}$).**
For every $1 \le r \le n$, every valid occupation tuple $\alpha$, every $0 < \tau \le 1/2$, and every $p \in \mathcal{E}_{r, \alpha}$, let $A_p := D V_r(p)$ be the linearization of the $r$-output ODE vector field $V_r = (\mathrm{rhs}_W, \mathrm{rhs}_M)$ at $p$. Then:
1. $\ker(A_p) = T_p \mathcal{E}_{r, \alpha}$ and $0$ is a **semisimple** eigenvalue of $A_p$;
2. all remaining eigenvalues of $A_p$ have strictly nonzero real part; specifically, writing $\lambda_1, \dots, \lambda_r$ for the selected eigenvalues of $A$ and $\gamma_1, \dots, \gamma_{n-r}$ for the unselected eigenvalues (with multiplicities), the nonzero spectrum consists of:
   - $r(r + 1)$ eigenvalues strictly in $\{\operatorname{Re} \mu < 0\}$ (from $r(r+1)/2$ decoupled $2 \times 2$ blocks), and
   - the real numbers $2(\gamma_j / \lambda_i - 1)$ for all pairs $(i, j)$ with $\gamma_j \ne \lambda_i$.

*Proof.* By $O(r) \times \prod_a O(E_a)$-equivariance of (ODE), work at a representative where $A = \operatorname{diag}(\Lambda, \Gamma)$ with $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_r)$, $\Gamma = \operatorname{diag}(\gamma_1, \dots, \gamma_{n-r})$, $X = [\Lambda, 0]$, $B = \Lambda$. Write perturbations $\delta X = [U_1, Z]$ and $\delta B = Y = Y^\top$, and introduce the linear coordinate isomorphism $(\delta X, \delta B) \mapsto (T, N, \Omega, Z)$ via
$$
V := \Lambda^{-1}(U_1 - Y), \qquad T := V + V^\top, \qquad N := Y - V\Lambda - \Lambda V^\top, \qquad \Omega := \frac12(V - V^\top), \qquad \kappa_\tau := \frac{1}{\tau} - 2 \ge 0.
$$
(Inverse: $V = \frac12 T + \Omega$, $Y = N + V\Lambda + \Lambda V^\top$, $U_1 = Y + \Lambda V$.) Since $\delta F = [V, \Lambda^{-1} Z]$, the linearized equations are
$$
\dot U_1 = 2(V\Lambda - U_1) = -2 N - 2\Lambda T, \qquad \dot Y = -\frac{1}{\tau} N, \qquad \dot Z_{ij} = 2\!\left(\frac{\gamma_j}{\lambda_i} - 1\right) Z_{ij}.
$$
Hence $\dot V = \Lambda^{-1}(\dot U_1 - \dot Y) = -2 T + \kappa_\tau \Lambda^{-1} N$, giving the decoupled system
$$
\begin{aligned}
\dot T &= -4 T + \kappa_\tau(\Lambda^{-1} N + N \Lambda^{-1}), \\
\dot N &= 2(T \Lambda + \Lambda T) - \frac{1}{\tau} N - \kappa_\tau(\Lambda^{-1} N \Lambda + \Lambda N \Lambda^{-1}), \\
\dot \Omega &= \frac{\kappa_\tau}{2}(\Lambda^{-1} N - N \Lambda^{-1}), \\
\dot Z_{ij} &= 2\!\left(\frac{\gamma_j}{\lambda_i} - 1\right) Z_{ij}.
\end{aligned} \tag{4.4}
$$
For each symmetric pair $1 \le i \le j \le r$, $(T_{ij}, N_{ij})$ evolves under the $2 \times 2$ matrix
$$
L_{ij} = \begin{pmatrix} -4 & \kappa_\tau(\lambda_i^{-1} + \lambda_j^{-1}) \\ 2(\lambda_i + \lambda_j) & -\tau^{-1} - \kappa_\tau r_{ij} \end{pmatrix}, \qquad r_{ij} := \frac{\lambda_i}{\lambda_j} + \frac{\lambda_j}{\lambda_i} \ge 2.
$$
Using $(\lambda_i + \lambda_j)(\lambda_i^{-1} + \lambda_j^{-1}) = 2 + r_{ij}$, we have $\operatorname{tr}(L_{ij}) = -4 - \tau^{-1} - \kappa_\tau r_{ij} < 0$ and $\det(L_{ij}) = 4\tau^{-1} + 2\kappa_\tau(r_{ij} - 2) \ge 4\tau^{-1} > 0$. Thus every $(T_{ij}, N_{ij})$ block is strictly Hurwitz ($\operatorname{Re} \mu < 0$).

In the ordering $(\Omega, Z_{\gamma=\lambda}; \, T, N, Z_{\gamma\ne\lambda})$, the linearization $A_p$ has block form $\begin{pmatrix} 0 & B_0 \\ 0 & A_{\perp} \end{pmatrix}$ where $A_\perp$ is invertible (no zero eigenvalue). Therefore $\operatorname{rank}(A_p^2) = \operatorname{rank}(A_p) = \operatorname{rank}(A_\perp)$, so $0$ is semisimple and $\dim \ker(A_p)$ equals $\dim \mathfrak{so}(r) + \#\{(i, j) : \gamma_j = \lambda_i\} = \frac{r(r-1)}{2} + \sum_{a=1}^d m_a(d_a - m_a) = \dim \mathcal{E}_{r, \alpha}$. Since $T_p \mathcal{E}_{r, \alpha} \subset \ker(A_p)$ (by differentiating $V_r|_{\mathcal{E}_{r, \alpha}} \equiv 0$), we obtain $\ker(A_p) = T_p \mathcal{E}_{r, \alpha}$. $\square$

**Lemma 4.4 (Self-Contained Integrable-Phase Lemma; cf. [HebbianIntegrablePhase.md](HebbianIntegrablePhase.md)).**
Let $V$ be a $C^\infty$ vector field on an open set $\mathcal{U} \subset \mathbb{R}^d$, and let $N \subset \mathcal{U}$ be a compact connected embedded smooth submanifold of equilibria ($V|_N \equiv 0$) such that at every $p \in N$, $\ker(DV(p)) = T_p N$, $0$ is semisimple, and all nonzero eigenvalues of $A_p := DV(p)$ have nonzero real part. If $y : [T_0, \infty) \to \mathcal{U}$ is a $C^1$ solution of
$$
\dot y(t) = V(y(t)) + e(t), \qquad \int_{T_0}^\infty \|e(t)\| \, dt < \infty, \qquad \lim_{t \to \infty} \operatorname{dist}(y(t), N) = 0,
$$
then $y(t)$ converges as $t \to \infty$ to a **single** point $p_* \in N$.

*Proof.* By compactness of $N$, there is a uniform spectral gap $\gamma > 0$ such that every nonzero eigenvalue $\mu$ of $A_p$ satisfies $|\operatorname{Re}\mu| \ge \gamma$ for all $p \in N$. Using fixed complex-conjugate-symmetric contours surrounding $\{\operatorname{Re} z \le -\gamma\}$ and $\{\operatorname{Re} z \ge \gamma\}$, the Riesz spectral projections $\Pi^s(p), \Pi^u(p)$ are real and $C^\infty$ in $p \in N$, defining smooth $A_p$-invariant subbundles $E^s, E^u$ with $\mathbb{R}^d = T_p N \oplus E^s_p \oplus E^u_p$.

By the Tubular Neighborhood Theorem, $\Phi(p, v) := p + v$ maps $\{(p, v) \in (E^s \oplus E^u) : \|v\| < \rho_0\}$ diffeomorphically onto an open neighborhood $\mathcal{N}$ of $N$. Write $\pi : \mathcal{N} \to N$ for the smooth projection $\pi(p + v) = p$, $v(x) := x - \pi(x)$, $v_s(x) := \Pi^s(\pi(x)) v(x)$, $v_u(x) := \Pi^u(\pi(x)) v(x)$. For fixed $p \in N$, the map $g(v) := D\pi_{p+v} V(p + v)$ satisfies $g(0) = D\pi_p V(p) = 0$ and, for every $w \in E^s_p \oplus E^u_p$, $Dg_0(w) = D\pi_p(A_p w) = 0$ because $A_p w \in E^s_p \oplus E^u_p = \ker(D\pi_p)$. By Taylor's theorem and compactness of $N$, on a smaller tube $\|v\| \le \rho_1 < \rho_0$:
$$
\|D\pi_{p+v} V(p + v)\| \le C_1 \|v\|^2. \tag{4.5}
$$

Define smooth symmetric matrix fields on $N$:
$$
\mathcal{P}_s(p) := \int_0^\infty (e^{u A_p} \Pi^s(p))^\top (e^{u A_p} \Pi^s(p)) \, du, \qquad
\mathcal{P}_u(p) := \int_0^\infty (e^{-u A_p} \Pi^u(p))^\top (e^{-u A_p} \Pi^u(p)) \, du,
$$
which solve the exact Lyapunov identities $2\langle A_p w, \mathcal{P}_s(p) w \rangle = -\|w\|^2$ ($w \in E^s_p$) and $2\langle A_p w, \mathcal{P}_u(p) w \rangle = +\|w\|^2$ ($w \in E^u_p$). Set the signed quadratic form
$$
Q(x) := \langle v_s(x), \mathcal{P}_s(\pi(x)) v_s(x) \rangle - \langle v_u(x), \mathcal{P}_u(\pi(x)) v_u(x) \rangle.
$$
At $x = p + v$, $V(p + v) = A_p v + O(\|v\|^2)$ and $D\pi_x V(x) = O(\|v\|^2)$ by (4.5). Differentiating $Q$ along $V$ gives
$$
DQ_x \cdot V(x) = 2\langle A_p v_s, \mathcal{P}_s(p) v_s \rangle - 2\langle A_p v_u, \mathcal{P}_u(p) v_u \rangle + O(\|v\|^3) = -\|v_s\|^2 - \|v_u\|^2 + O(\|v\|^3).
$$
Since $\|v\|^2 = \|v_s + v_u\|^2 \le 2(\|v_s\|^2 + \|v_u\|^2)$ and every term of $DQ_x$ contains at least one factor of $v_s$ or $v_u$, there exist $\rho_2 \in (0, \rho_1]$ and $C_2 > 0$ such that on the tube $\|v\| \le \rho_2$:
$$
DQ_x \cdot V(x) \le -\frac14 \|v\|^2, \qquad \|DQ_x\| \le C_2 \|v\|.
$$
Choose $T_* \ge T_0$ so that $y(t)$ stays in $\|v(t)\| \le \rho_2$ for all $t \ge T_*$. Along $y(t)$:
$$
\frac{d}{dt} Q(y(t)) = DQ_{y(t)} \cdot V(y(t)) + DQ_{y(t)} \cdot e(t) \le -\frac14 \|v(t)\|^2 + C_2 \rho_2 \|e(t)\|.
$$
Since $Q(y(t))$ is bounded on $[T_*, \infty)$ and $\|e\| \in L^1([T_*, \infty))$, integrating yields $\int_{T_*}^\infty \|v(t)\|^2 \, dt < \infty$. Finally, setting $p(t) := \pi(y(t))$, (4.5) yields
$$
\|\dot p(t)\| = \|D\pi_{y(t)} V(y(t)) + D\pi_{y(t)} e(t)\| \le C_1 \|v(t)\|^2 + C_3 \|e(t)\| \in L^1([T_*, \infty)).
$$
Hence $p(t) \to p_* \in N$, and since $v(t) \to 0$, $y(t) = p(t) + v(t) \to p_*$. $\square$

**Corollary 4.5 (Active-Block Point Convergence).**
Along our collapsing trajectory, $(X(t), B(t)) \to (X_*, B_*) \in \mathcal{E}_r$ as $t \to \infty$. Setting $F_* := B_*^{-1} X_*$, the matrix $\Pi_* := F_*^\top F_* = X_*^\top B_*^{-2} X_*$ is an orthogonal projection of rank $r$ commuting with $A$ ($A \Pi_* = \Pi_* A$).

*Proof.* Apply Lemma 4.4 to $y(t) = (X(t), B(t))$ with $e(t) = (E(t), 0)$ on the connected component of $N = \mathcal{E}_{r, \alpha}$ containing $\Omega_{X, B}$, using (3.7), Proposition 4.2, and Lemma 4.3. $\square$

---

## Section 5. Constant-Projector Superexponential Decay of $Y, f$ and Single-Scale Limit of $D$

Because Corollary 4.5 ALREADY gives $(X(t), B(t)) \to (X_*, B_*)$, the coefficient matrix governing $\dot Y$ converges to a **constant** symmetric matrix! We therefore need **no** moving average $S_0(t)$ and **no** time-varying Riesz projections.

Set $Z(t) := Y(t) A^{1/2}$ and symmetrize $L(t)$ in (3.5) as
$$
S(t) := A^{-1/2} L(t) A^{1/2} = A^{1/2}\!\left(2 I_n - \frac{1}{\tau} X(t)^\top B(t)^{-2} X(t)\right) A^{1/2}. \tag{5.1}
$$
From (3.5), $Z$ obeys
$$
\dot Z = D^{-1} Z S + R_1, \qquad \|R_1\|_F = \|R A^{1/2}\|_F \le C_R \|Z\|_F, \tag{5.2}
$$
with $C_R$ independent of $\|D^{-1}\|_{\mathrm{op}}$. By Corollary 4.5, as $t \to \infty$,
$$
S(t) \longrightarrow S_* := A^{1/2}\!\left(2 I_n - \frac{1}{\tau} \Pi_*\right) A^{1/2} = A\!\left(2 I_n - \frac{1}{\tau} \Pi_*\right) \tag{5.3}
$$
(using $A \Pi_* = \Pi_* A$). Define the **constant** orthogonal projections and **constant** symmetric signed weight matrices:
$$
P_+ := I_n - \Pi_*, \qquad P_- := \Pi_*, \qquad J_\kappa := P_+ - \kappa P_- \qquad (\kappa \in \{1/2, 1\}). \tag{5.4}
$$

**Proposition 5.1 (Superexponential Decay of $Y, f$ and Single-Scale Limit of $D$).**
There exist $T_1 \ge T_0$ and constants $C, c, c' > 0$ such that for all $t \ge T_1$:
1. $\|Y(t)\|_F \le C \exp(-c e^{2t})$ and $\|f(t)\|_F \le C \exp(-c' e^{2t})$;
2. $e^{t/\tau} D(t) \to D_\infty \in \mathrm{Sym}^{++}_q$ as $t \to \infty$;
3. setting $d(t) := \operatorname{tr}(D(t)) > 0$ and $P(t) := D(t) / d(t)$, we have
   $$
   d(t) \longrightarrow 0^+, \qquad P(t) \longrightarrow P_* := \frac{D_\infty}{\operatorname{tr}(D_\infty)} \in \mathrm{Sym}^{++}_q \quad (\operatorname{tr} P_* = 1). \tag{5.5}
   $$

*Proof.* Since $A \succeq \ell I_n$ commutes with $P_\pm$ and $0 < \tau < 1/2$, we have
$$
S_* J_\kappa + J_\kappa S_* = 4 A P_+ + 2\kappa\!\left(\frac{1}{\tau} - 2\right) A P_- \succeq 2 c_2 I_n, \qquad c_2 := \ell \min\!\left(2, \frac{1}{2\tau} - 1\right) > 0,
$$
for both $\kappa = 1/2$ and $\kappa = 1$. Since $S(t) \to S_*$, there exists $T_1' \ge T_0$ such that for all $t \ge T_1'$ and $\kappa \in \{1/2, 1\}$,
$$
S(t) J_\kappa + J_\kappa S(t) \succeq c_2 I_n. \tag{5.6}
$$
Define $V_\kappa(t) := \operatorname{tr}(Z(t) J_\kappa Z(t)^\top) = a(t) - \kappa b(t)$, where $a(t) := \|Z(t) P_+\|_F^2 \ge 0$ and $b(t) := \|Z(t) P_-\|_F^2 \ge 0$ satisfy $a(t) + b(t) = \|Z(t)\|_F^2 \le K_Z$. Since $\dot J_\kappa \equiv 0$, differentiating via (5.2) and cyclicity of trace (Lean-verified in [CodexCollapseFastTime.lean](CodexCollapseFastTime.lean), `fast_directional_trace` and `weighted_signed_trace`) gives
$$
\dot V_\kappa = \operatorname{tr}\!\big(D^{-1} Z (S J_\kappa + J_\kappa S) Z^\top\big) + \operatorname{tr}\!\big(R_1 J_\kappa Z^\top + Z J_\kappa R_1^\top\big).
$$
Since $D^{-1} \succeq \|D\|_{\mathrm{op}}^{-1} I_q \succ 0$ and $Z(S J_\kappa + J_\kappa S) Z^\top \succeq c_2 Z Z^\top \succeq 0$, the product trace satisfies
$$
\operatorname{tr}\!\big(D^{-1} Z (S J_\kappa + J_\kappa S) Z^\top\big) \ge \frac{c_2}{\|D\|_{\mathrm{op}}} \|Z\|_F^2 \ge \frac{c_2}{C_0} e^{2t} \|Z\|_F^2,
$$
completely independently of the condition number of $D(t)$! Meanwhile $|\operatorname{tr}(R_1 J_\kappa Z^\top + Z J_\kappa R_1^\top)| \le 2 C_R \|Z\|_F^2$. Choosing $T_1 \ge T_1'$ large enough that $\frac{c_2}{2 C_0} e^{2 T_1} \ge 2 C_R$, we obtain for all $t \ge T_1$ and $\kappa \in \{1/2, 1\}$:
$$
\dot V_\kappa(t) \ge c_3 e^{2t} (a(t) + b(t)), \qquad c_3 := \frac{c_2}{2 C_0} > 0. \tag{5.7}
$$
Now apply the signed-energy capture inequality (Lean-verified in [CodexCollapseFastTime.lean](CodexCollapseFastTime.lean), `signed_energy_capture`):
- Since $V_{1/2} = a - b/2 \le K_Z$ is bounded above while $\dot V_{1/2} \ge c_3 e^{2t}(a + b) \ge \max(0, c_3 e^{2 T_1} V_{1/2})$, we must have $V_{1/2}(t) \le 0$ for all $t \ge T_1$ (if $V_{1/2}(t_*) > 0$, it would grow at least linearly at rate $c_3 e^{2 T_1} V_{1/2}(t_*) > 0$, contradicting $V_{1/2} \le K_Z$).
- Thus $a(t) \le \frac12 b(t)$, so $a(t) + b(t) \le 3(b(t) - a(t)) = 3(-V_1(t))$ while $a(t) + b(t) \ge b(t) - a(t) = -V_1(t)$.
- From (5.7) with $\kappa = 1$, $\frac{d}{dt}(-V_1) \le -c_3 e^{2t}(-V_1)$, so $\frac{d}{dt}\big(\exp(\frac{c_3}{2} e^{2t})(-V_1(t))\big) \le 0$. Integrating from $T_1$ to $t$ yields
  $$
  \|Z(t)\|_F^2 = a(t) + b(t) \le 3(-V_1(T_1)) \exp\!\left(\frac{c_3}{2}(e^{2 T_1} - e^{2t})\right).
  $$
Hence $\|Y(t)\|_F = \|Z(t) A^{-1/2}\|_F \le C \exp(-c e^{2t})$ with $c = c_3 / 4 > 0$. By (2.3), $M(t) \succeq e^{-t/\tau} M(0)$, so $D(t) = Q_q(t)^\top M(t) Q_q(t) \succeq e^{-t/\tau}\lambda_{\min}(M(0)) I_q$ and $\|D(t)^{-1}\|_{\mathrm{op}} \le C_1 e^{t/\tau}$. Multiplying gives
$$
\|f(t)\|_F = \|D(t)^{-1} Y(t)\|_F \le C C_1 e^{t/\tau} \exp(-c e^{2t}) \le C' \exp(-c' e^{2t}) \qquad (c' = c / 2 > 0).
$$

Finally, in the parallel frame, $(e^{t/\tau} D(t))' = \frac{1}{\tau} e^{t/\tau} f(t) A f(t)^\top \succeq 0$ has Frobenius norm bounded by $C'' e^{t/\tau} \exp(-2 c' e^{2t}) \in L^1([T_1, \infty))$. Hence the monotone matrix function $e^{t/\tau} D(t)$ converges as $t \to \infty$ to a limit $D_\infty \succeq e^{T_1/\tau} D(T_1) \succ 0$. Taking traces and ratios yields (5.5). $\square$

**Summary of Sections 3–5.** Every collapsing trajectory with asymptotic rank $r \in \{1, \dots, k - 1\}$ satisfies, in ANY parallel frame lift starting on its separated tail, exact point convergence as $t \to \infty$:
$$
(Q(t), X(t), B(t), P(t), d(t), f(t)) \longrightarrow p_* = (Q_*, X_*, B_*, P_*, 0, 0), \tag{5.8}
$$
where $Q_* \in O(k)$, $(X_*, B_*) \in \mathcal{E}_r$, and $P_* \in \mathrm{Sym}^{++}_q$ with $\operatorname{tr}(P_*) = 1$.

---

## Section 6. Fast-Time Blowup, Exact Boundary Linearization, and Measure-Zero Pullback

### 6.1. Principal $(O(r) \times O(q))$-bundle structure and fast-time extension

Let $\mathcal{U}_{r, q} := \{(W, M) \in \mathcal{M} : \lambda_r(M) > \lambda_{r+1}(M)\}$ be the open separated physical domain. Define the lifted manifold
$$
\widetilde{\mathcal{U}}_{r, q} := \left\{ (Q, X, B, P, d, f) \in O(k) \times \mathbb{R}^{r \times n} \times \mathrm{Sym}^{++}_r \times \mathcal{S}^1_q \times (0, \infty) \times \mathbb{R}^{q \times n} : \lambda_{\min}(B) > d\,\lambda_{\max}(P) \right\},
$$
where $\mathcal{S}^1_q := \{P \in \mathrm{Sym}^{++}_q : \operatorname{tr}(P) = 1\}$. Let $\widehat{\mathcal{U}}_{r, q}$ be the extended smooth manifold obtained by replacing $d \in (0, \infty)$ with $d \in \mathbb{R}$ and replacing the separation condition with the open condition that the linear Sylvester operator $U \mapsto B U - d U P$ on $\mathbb{R}^{r \times q}$ is invertible (which holds on an open neighborhood of $d = 0$ for all $B \succ 0, P \in \mathcal{S}^1_q$, since at $d = 0$ it is $U \mapsto B U$).

Check the dimensions explicitly: with $k = r + q$,
$$
\dim \widetilde{\mathcal{U}}_{r, q} = \frac{k(k-1)}{2} + rn + \frac{r(r+1)}{2} + \left(\frac{q(q+1)}{2} - 1\right) + 1 + qn = kn + \frac{k(k+1)}{2} + \frac{r(r-1)}{2} + \frac{q(q-1)}{2}
$$
$$
= \dim \mathcal{U}_{r, q} + \dim(O(r) \times O(q)). \tag{6.1}
$$
The smooth projection $\Pi_{\mathrm{phys}} : \widetilde{\mathcal{U}}_{r, q} \to \mathcal{U}_{r, q}$ defined by
$$
\Pi_{\mathrm{phys}}(Q, X, B, P, d, f) := \left(Q \begin{pmatrix} X \\ d P f \end{pmatrix}, \; Q \begin{pmatrix} B & 0 \\ 0 & d P \end{pmatrix} Q^\top\right) \tag{6.2}
$$
is a **smooth principal $(O(r) \times O(q))$-bundle** under the free smooth right action of $G := O(r) \times O(q)$:
$$
(R_1, R_2) \cdot (Q, X, B, P, d, f) := \big(Q \operatorname{diag}(R_1, R_2), \, R_1^\top X, \, R_1^\top B R_1, \, R_2^\top P R_2, \, d, \, R_2^\top f\big). \tag{6.3}
$$
Indeed, because $\lambda_{\min}(B) > d \lambda_{\max}(P)$, the first $r$ and last $q$ columns of $Q$ must span the unique separated spectral subspaces $\operatorname{im} P_r(M)$ and $\operatorname{im} P_q(M)$, so the fibers of $\Pi_{\mathrm{phys}}$ are precisely the $G$-orbits; local smooth trivializations $\Pi_{\mathrm{phys}}^{-1}(V) \cong V \times O(r) \times O(q)$ exist around every point of $\mathcal{U}_{r, q}$ by applying Gram–Schmidt to the smooth Riesz projections $P_r(M), P_q(M)$.

On $\widetilde{\mathcal{U}}_{r, q}$, introduce the fast time $s$ by $ds = dt / d(t)$ (note $s(t) = \int_0^t \frac{du}{d(u)} \to +\infty$ as $t \to \infty$ because $d(t) = \operatorname{tr} D(t)$ is bounded above). From (3.3), differentiating $f = D^{-1} Y$, $d = \operatorname{tr} D$, and $P = D / d$ yields
$$
\dot d = \frac{1}{\tau}(\operatorname{tr}(f A f^\top) - d), \qquad
\dot P = \frac{1}{\tau d}\big(f A f^\top - \operatorname{tr}(f A f^\top) P\big), \qquad
\dot f = D^{-1}\!\left(2 f A - U^\top X - \frac{1}{\tau}(f A f^\top) f\right) + \left(\frac{1}{\tau} - 2\right) f.
$$
Multiplying every physical-time derivative by $d$ (using $D = d P$ and $d D^{-1} = P^{-1}$) produces the **extended fast-time vector field** $\mathcal{F}_s$ on $\widehat{\mathcal{U}}_{r, q}$:
$$
\begin{aligned}
Q_s &= d\, Q \begin{pmatrix} 0 & -U \\ U^\top & 0 \end{pmatrix}, &
X_s &= d\big(2 B^{-1} X A - 2 X + d\, U P f\big), \\
B_s &= \frac{d}{\tau}\big(B^{-1} X A X^\top B^{-1} - B\big), &
d_s &= \frac{d}{\tau}\big(\operatorname{tr}(f A f^\top) - d\big), \\
P_s &= \frac{1}{\tau}\big(f A f^\top - \operatorname{tr}(f A f^\top) P\big), &
f_s &= P^{-1}\!\left(2 f A - U^\top X - \frac{1}{\tau}(f A f^\top) f\right) + \left(\frac{1}{\tau} - 2\right) d f,
\end{aligned} \tag{6.4}
$$
where $U = U(X, B, P, d, f)$ is the unique smooth solution of the Sylvester equation $B U - d U P = \tau^{-1} B^{-1} X A f^\top$. Note that $\operatorname{tr}(P_s) \equiv 0$ on $\operatorname{tr}(P) = 1$, so $\mathcal{F}_s$ is tangent to $\widehat{\mathcal{U}}_{r, q}$ and $C^\infty$ across $d = 0$. Moreover, both the lifted physical-time ODE $\frac{1}{d}\mathcal{F}_s$ (on $\widetilde{\mathcal{U}}_{r, q}$) and the fast-time ODE $\mathcal{F}_s$ (on $\widehat{\mathcal{U}}_{r, q}$) are **$G$-equivariant** under (6.3), and $d$ is $G$-invariant.

### 6.2. Exact linearization at every boundary limit point

Let $\mathcal{B}_{r, q} \subset \widehat{\mathcal{U}}_{r, q}$ be the set of all possible endpoints $p_* = (Q_*, X_*, B_*, P_*, 0, 0)$ with $Q_* \in O(k)$, $(X_*, B_*) \in \mathcal{E}_r$, and $P_* \in \mathcal{S}^1_q$.

**Proposition 6.1 (Exact Boundary Linearization).**
At every $p_* = (Q_*, X_*, B_*, P_*, 0, 0) \in \mathcal{B}_{r, q}$:
1. $\mathcal{F}_s(p_*) = 0$.
2. In the product tangent space $T_{p_*} \widehat{\mathcal{U}}_{r, q} = T_{Q_*} O(k) \oplus \mathbb{R}^{r \times n} \oplus \mathrm{Sym}_r \oplus \mathrm{Sym}^0_q \oplus \mathbb{R} \oplus \mathbb{R}^{q \times n}$ (where $\mathrm{Sym}^0_q$ denotes traceless symmetric $q \times q$ matrices), **every** Jacobian block of $D\mathcal{F}_s(p_*)$ vanishes identically except the $(f, f)$ block, which is
   $$
   \mathcal{L}_*(H) = P_*^{-1} H L_*, \qquad L_* := 2 A - \frac{1}{\tau} A \Pi_*, \qquad \Pi_* := X_*^\top B_*^{-2} X_*. \tag{6.5}
   $$
3. $\mathcal{L}_*$ is self-adjoint under the Frobenius inner product on $\mathbb{R}^{q \times n}$, with **exact** orthonormal eigenbasis $\{u_i v_j^\top : 1 \le i \le q, \, 1 \le j \le n\}$ (where $\{u_i\}$ is an orthonormal eigenbasis of $P_*$ with eigenvalues $\rho_i > 0$, and $\{v_j\}$ is an orthonormal eigenbasis of $A$ adapted to $\operatorname{im} \Pi_*$ with eigenvalues $\lambda_j > 0$). In particular, $D\mathcal{F}_s(p_*)$ has:
   - exactly $q(n - r) \ge 1$ strictly positive real eigenvalues $2\lambda_j / \rho_i > 0$ ($r + 1 \le j \le n$),
   - exactly $q r$ strictly negative real eigenvalues $(2 - \tau^{-1})\lambda_j / \rho_i < 0$ ($1 \le j \le r$), and
   - all remaining eigenvalues equal to $0$ (semisimple).

*Proof.* At $p_*$, $d = 0$, $f = 0$, $U = 0$, and $(X_*, B_*) \in \mathcal{E}_r$ satisfies $2 B_*^{-1} X_* A - 2 X_* = 0$ and $B_*^{-1} X_* A X_*^\top B_*^{-1} - B_* = 0$. Thus every equation in (6.4) for $Q_s, X_s, B_s, d_s$ is a product of two quantities that both vanish at $p_*$, and $P_s$ is quadratic in $f$; hence all first derivatives of $(Q_s, X_s, B_s, d_s, P_s)$ vanish at $p_*$. In $f_s$, the expression inside $P^{-1}(\cdot)$ vanishes at $p_*$, the cubic term $-\tau^{-1}(f A f^\top) f$ has zero first derivative at $f = 0$, and $(\tau^{-1} - 2) d f$ has zero first derivative at $(0, 0)$. Differentiating $B U - d U P = \tau^{-1} B^{-1} X A f^\top$ at $p_*$ yields $B_* \delta U = \tau^{-1} B_*^{-1} X_* A (\delta f)^\top$, hence $(\delta U)^\top X_* = \tau^{-1}(\delta f) A X_*^\top B_*^{-2} X_* = \tau^{-1}(\delta f) A \Pi_*$. Substituting into $\delta f_s$ gives (6.5) with all cross-derivatives vanishing. Since $A \Pi_* = \Pi_* A$, $L_*$ is symmetric; thus $\mathcal{L}_*(u_i v_j^\top) = \rho_i^{-1} \mu_j (u_i v_j^\top)$ where $\mu_j = 2\lambda_j > 0$ on $(\operatorname{im} \Pi_*)^\perp$ (dimension $n - r \ge n - k + 1 \ge 2$) and $\mu_j = (2 - \tau^{-1})\lambda_j < 0$ on $\operatorname{im} \Pi_*$ (dimension $r$). $\square$

### 6.3. Self-contained Trapped-Fiber Cone Lemma and measure-zero pullback

We use the following elementary local trapping lemma (formally verified in Lean 4 in [HebbianTrappedFibers.lean](HebbianTrappedFibers.lean); alternatively, Lee et al., Theorem 7 gives the same measure-zero conclusion via a $C^1$ local center-stable manifold).

**Lemma 6.2 (Trapped-Fiber Cone Lemma; [HebbianTrappedFibers.md](HebbianTrappedFibers.md)).**
Let $E = C \oplus U$ be a finite-dimensional real normed space with $\dim U \ge 1$ and norm $\|(z_C, z_U)\| := \max(\|z_C\|_C, \|z_U\|_U)$, let $\mathcal{U} \subset E$ be an open neighborhood of $0$, and let $T : \mathcal{U} \to E$ be $C^1$ with $T(0) = 0$ and derivative $L = DT(0)$. Suppose there exist $0 \le a < b$ with $b > 1$ such that whenever $\|z_C\|_C \le \|z_U\|_U$,
$$
\|(L z)_C\|_C \le a \|z_U\|_U, \qquad \|(L z)_U\|_U \ge b \|z_U\|_U. \tag{6.6}
$$
Then there exists an open ball $B \subset \mathcal{U}$ around $0$ such that the forward-trapped set $\Sigma := \{x \in B : T^j(x) \in B \text{ for all } j \in \mathbb{N}_0\}$ has Lebesgue measure zero in $E$.

*Proof.* Choose $\varepsilon \in (0, \min\{\frac{b - a}{2}, b - 1\})$. Since $T$ is $C^1$ on $\mathcal{U}$, pick an open ball $B \subset \mathcal{U}$ around $0$ on which $\|T(x) - T(y) - L(x - y)\| \le \varepsilon \|x - y\|$ for all $x, y \in B$. For any $x, y \in B$ whose difference $z = x - y$ lies in the cone $\mathcal{K} := \{\|z_C\|_C \le \|z_U\|_U\}$ (so $\|z\| = \|z_U\|_U$),
$$
\|(T(x) - T(y))_C\|_C \le (a + \varepsilon)\|z_U\|_U < (b - \varepsilon)\|z_U\|_U \le \|(T(x) - T(y))_U\|_U.
$$
Hence $T(x) - T(y) \in \mathcal{K}$ and its $U$-component expands by at least $b - \varepsilon > 1$. If two distinct points $x, y \in \Sigma$ had the same $C$-coordinate ($x_C = y_C$, $x_U \ne y_U$), then $x - y \in \mathcal{K} \setminus \{0\}$, so by induction $\|(T^j(x) - T^j(y))_U\|_U \ge (b - \varepsilon)^j \|x_U - y_U\|_U \to \infty$, contradicting $T^j(x), T^j(y) \in B$ (bounded). Therefore every vertical slice $\Sigma \cap (\{c\} \times U)$ contains at most one point (hence has $\dim U$-dimensional measure zero). Since $\Sigma$ is Borel, Fubini's theorem implies that $\Sigma$ has Lebesgue measure zero in $E$. $\square$

### 6.4. Proof of Theorem A (Almost-Sure Persistence for All $1 \le k < n$, $0 < \tau < 1/2$)

*Proof of Theorem A.* By Section 2, the set $\{W_0 = 0\}$ is null, and every other trajectory failing $\liminf_{t \to \infty} \lambda_{\min}(M(t)) \ge 2\tau\ell$ has asymptotic rank $r \in \{1, \dots, k - 1\}$ ($q = k - r \ge 1$) and enters at some integer physical time $N \in \mathbb{N}_0$ the separated collapsing set
$$
E_{r, q} := \left\{ (W_0, M_0) \in \mathcal{U}_{r, q} : \Phi^{\mathrm{phys}}_t(W_0, M_0) \in \mathcal{U}_{r, q} \;\forall t \ge 0, \; \liminf_{t \to \infty} \lambda_r(M(t)) > 0, \; \lim_{t \to \infty} \lambda_{r+1}(M(t)) = 0 \right\},
$$
where $\Phi^{\mathrm{phys}}_t : \mathcal{M} \to \mathcal{M}$ denotes the physical-time flow of (ODE).

1. **Borel measurability of $E_{r, q}$:** By continuity of $t \mapsto \lambda_i(M(t))$ and continuous dependence of $\Phi^{\mathrm{phys}}_t$ on initial data,
   - $\Phi^{\mathrm{phys}}_t \in \mathcal{U}_{r, q}$ for all $t \ge 0$ equals $\bigcap_{m=1}^\infty \bigcup_{p=1}^\infty \bigcap_{t \in \mathbb{Q} \cap [0, m]} \{\lambda_r(M(t)) - \lambda_{r+1}(M(t)) \ge 1/p\}$;
   - $\liminf \lambda_r(M(t)) > 0$ equals $\bigcup_{p=1}^\infty \bigcup_{T=1}^\infty \bigcap_{t \in \mathbb{Q} \cap [T, \infty)} \{\lambda_r(M(t)) \ge 1/p\}$;
   - $\lim \lambda_{r+1}(M(t)) = 0$ equals $\bigcap_{p=1}^\infty \bigcup_{T=1}^\infty \bigcap_{t \in \mathbb{Q} \cap [T, \infty)} \{\lambda_{r+1}(M(t)) \le 1/p\}$.
   Hence $E_{r, q}$ is Borel in $\mathcal{U}_{r, q}$, and its saturated lift $\widetilde{E}_{r, q} := \Pi_{\mathrm{phys}}^{-1}(E_{r, q})$ is Borel in $\widetilde{\mathcal{U}}_{r, q}$.

2. **Local fast-time trapping null sets and Lindelöf countable subcover:** For each endpoint $p_* \in \mathcal{B}_{r, q}$, fix a smooth local chart $\psi_{p_*} : W_{p_*} \to \mathbb{R}^D$ on $\widehat{\mathcal{U}}_{r, q}$ sending $p_* \mapsto 0$. Multiply the pushforward of $\mathcal{F}_s$ by a smooth compactly supported bump function equal to $1$ on a smaller open neighborhood $W'_{p_*} \Subset W_{p_*}$ of $p_*$ to obtain a globally complete $C^\infty$ vector field on $\mathbb{R}^D$ with flow $\Psi^{(p_*)}_s$. By Proposition 6.1, $L := D\Psi^{(p_*)}_1(0) = \exp(D\mathcal{F}_s(p_*))$ is block-diagonal on $C \oplus U$ where $C = E^c \oplus E^s$ (endowed with the max of a Euclidean norm on $E^c$ and the Frobenius norm on $E^s$) and $U$ is the $q(n-r)$-dimensional unstable eigenspace of $\mathcal{L}_*$ (with Frobenius norm). Because $L|_{E^c} = I$, $\|L|_{E^s}\|_F < 1$, and $\|L z_U\|_F \ge e^{\mu_{\min}^+} \|z_U\|_F$ with $\mu_{\min}^+ = 2\ell / \lambda_{\max}(P_*) > 0$, Lemma 6.2 applies with $a = 1 < b = e^{\mu_{\min}^+}$! This yields an open neighborhood $B_{p_*} \subset W'_{p_*}$ of $p_*$ in $\widehat{\mathcal{U}}_{r, q}$ whose forward-trapped set
   $$
   \Sigma_{p_*} := \left\{ z \in B_{p_*} : \Psi^{(p_*)}_m(z) \in B_{p_*} \text{ for all } m \in \mathbb{N}_0 \right\}
   $$
   has measure zero in $\widehat{\mathcal{U}}_{r, q}$. Because $\widehat{\mathcal{U}}_{r, q}$ is finite-dimensional and second countable (hence Lindelöf), the open cover $\{B_{p_*}\}_{p_* \in \mathcal{B}_{r, q}}$ of $\mathcal{B}_{r, q}$ has an at most **countable subcover** $\{B_m\}_{m=1}^\infty$ (no compactness of $\mathcal{B}_{r, q}$ and no uniform lower bound on $\lambda_{\min}(P_*)$ are required!).

3. **Physical-time-$j$ pullback to $\widetilde{E}_{r, q}$:** Take ANY $\tilde z \in \widetilde{E}_{r, q}$. Because the lifted dynamics are $G$-equivariant (6.3), the trajectory $\widetilde{\Phi}^{\mathrm{phys}}_t(\tilde z)$ stays in $\widetilde{\mathcal{U}}_{r, q}$ for all $t \ge 0$, its fast-time reparametrization $s(t) = \int_0^t \frac{du}{d(u)}$ is strictly increasing and unbounded, and by (5.8) (Sections 3–5), $\widetilde{\Phi}^{\mathrm{fast}}_s(\tilde z) \to p_* \in \mathcal{B}_{r, q}$ as $s \to \infty$. Pick $m \in \mathbb{N}$ with $p_* \in B_m$ and $S_0 \ge 0$ such that $\widetilde{\Phi}^{\mathrm{fast}}_s(\tilde z) \in B_m$ for all $s \ge S_0$. Since $s(t) \to \infty$, pick an integer physical time $j \in \mathbb{N}_0$ with $s(j) \ge S_0$, and set $\tilde w := \widetilde{\Phi}^{\mathrm{phys}}_j(\tilde z) = \widetilde{\Phi}^{\mathrm{fast}}_{s(j)}(\tilde z) \in B_m$. Since the entire forward fast-time orbit $\widetilde{\Phi}^{\mathrm{fast}}_s(\tilde w)$ ($s \ge 0$) stays in $B_m \subset W'_m$, where the cut-off vector field agrees with $\mathcal{F}_s$, ODE uniqueness gives $\Psi^{(m)}_\nu(\tilde w) = \widetilde{\Phi}^{\mathrm{fast}}_\nu(\tilde w) \in B_m$ for all $\nu \in \mathbb{N}_0$, i.e., $\tilde w \in \Sigma_m \cap \widetilde{\mathcal{U}}_{r, q}$. Consequently,
   $$
   \widetilde{E}_{r, q} \subset \bigcup_{m=1}^\infty \bigcup_{j=0}^\infty \left(\widetilde{\Phi}^{\mathrm{phys}}_j\right)^{-1}\!\big(\Sigma_m \cap \widetilde{\mathcal{U}}_{r, q}\big). \tag{6.7}
   $$
   For each fixed $j \in \mathbb{N}_0$, the lifted physical-time-$j$ map $\widetilde{\Phi}^{\mathrm{phys}}_j$ is a $C^\infty$ diffeomorphism from its open domain of definition in $\widetilde{\mathcal{U}}_{r, q}$ onto an open subset of $\widetilde{\mathcal{U}}_{r, q}$, so each preimage in (6.7) has measure zero. Thus $\widetilde{E}_{r, q}$ has measure zero in $\widetilde{\mathcal{U}}_{r, q}$.

4. **Fiber-saturated Fubini descent to $E_{r, q}$ and physical-time-$N$ pullback to $\mathcal{M}$:** Cover $\mathcal{U}_{r, q}$ by countably many local trivialization open sets $V_\alpha$ on which $\Pi_{\mathrm{phys}}^{-1}(V_\alpha) \cong V_\alpha \times O(r) \times O(q)$ smoothly. Because $\widetilde{E}_{r, q} = \Pi_{\mathrm{phys}}^{-1}(E_{r, q})$ is **fiber-saturated**, $\widetilde{E}_{r, q} \cap \Pi_{\mathrm{phys}}^{-1}(V_\alpha) \cong (E_{r, q} \cap V_\alpha) \times (O(r) \times O(q))$. Since $O(r) \times O(q)$ has strictly positive Haar volume and $\widetilde{E}_{r, q}$ has measure zero, Fubini's theorem implies that $E_{r, q} \cap V_\alpha$ has Lebesgue measure zero for every $\alpha$, hence $E_{r, q}$ has Lebesgue measure zero in $\mathcal{U}_{r, q}$.

   Finally, the set of initial states in $\mathcal{M} \setminus \{W_0 = 0\}$ with asymptotic rank $r$ is contained in $\bigcup_{N=0}^\infty (\Phi^{\mathrm{phys}}_N)^{-1}(E_{r, q})$. Since (ODE) is $C^\infty$ and forward-complete on $\mathcal{M}$, each $\Phi^{\mathrm{phys}}_N : \mathcal{M} \to \mathcal{M}$ is a $C^\infty$ diffeomorphism onto an open subset of $\mathcal{M}$ (injective with invertible Jacobian by Liouville's theorem), so every $(\Phi^{\mathrm{phys}}_N)^{-1}(E_{r, q})$ is null. Taking the countable union over $N \in \mathbb{N}_0$, the finite union over $r \in \{1, \dots, k - 1\}$, and adjoining $\{W_0 = 0\}$ completes the proof of Theorem A. $\square$

---

## Section 7. Complete Proof of Theorem B (Global Stability for All $1 \le k < n$, $0 < \tau \le 1/2$)

### 7.1. Strict subcritical range $0 < \tau < 1/2$ (powered by $V_\tau$ + Theorem A)

1. **Precompactness in $\mathcal{M}$:** By Theorem A, outside a Lebesgue-null set $\mathcal{N}_1 \subset \mathcal{M}$, every solution $(W(t), M(t))$ stays in a compact subset of $\mathcal{M}$ on $[0, \infty)$ (with $\liminf \lambda_{\min}(M(t)) \ge 2\tau\ell > 0$).
2. **Convergence to a single interior equilibrium (NO spectral peeling!):** Fix $(W_0, M_0) \in \mathcal{M} \setminus \mathcal{N}_1$. On the compact closure of its trajectory inside $\mathcal{M}$, $\dot W$ and $\dot M$ are uniformly bounded, so $\mathcal{D}_k(W(t), M(t))$ has bounded derivative (hence is uniformly continuous) and satisfies $\int_0^\infty \mathcal{D}_k \, dt < \infty$ by Proposition 1.2. Barbalat's Lemma gives $\mathcal{D}_k(W(t), M(t)) \to 0$. By Proposition 1.1(3) and connectedness of the $\omega$-limit set, $(W(t), M(t))$ approaches a single compact smooth equilibrium manifold $\mathcal{E}_{k, \alpha}$ (Proposition 4.2 with $r = k$). By Lemma 4.3 (with $r = k$) and Lemma 4.4 (Integrable-Phase Lemma with $e \equiv 0$), $(W(t), M(t))$ converges to a **single** equilibrium $p_* = (W_*, M_*) \in \mathcal{E}_{k, \alpha}$!
3. **Measure zero of every non-principal basin (via Lemma 6.2):** Suppose $\alpha$ is not the principal tuple (which selects the top $k$ eigenvalues of $A$, uniquely determined by the outer spectral gap $\lambda_k(A) > \lambda_{k+1}(A)$). Then some unselected eigenvalue $\gamma_j$ strictly exceeds some selected eigenvalue $\lambda_i$, so by Lemma 4.3, at every $p_* \in \mathcal{E}_{k, \alpha}$ the linearization $A_{p_*} = D V_k(p_*)$ has:
   - semisimple zero eigenspace $E^c = T_{p_*} \mathcal{E}_{k, \alpha}$,
   - stable subspace $E^s$ on which all eigenvalues have $\operatorname{Re} \mu < 0$, and
   - nonempty unstable subspace $U$ on which $A_{p_*}$ is diagonal with entries $2(\gamma_j / \lambda_i - 1) \ge \mu_{\min}^+ > 0$.
   Endow $E^s$ with the smooth Lyapunov norm $\|v_s\|_{\mathcal{P}_s} := \langle v_s, \mathcal{P}_s(p_*) v_s \rangle^{1/2}$ from Lemma 4.4 (so $\|e^{A_{p_*}}|_{E^s}\|_{\mathcal{P}_s} < 1$), $E^c$ with Euclidean norm (so $\|e^{A_{p_*}}|_{E^c}\| = 1$), $C := E^c \oplus E^s$ with the max norm, and $U$ with the Euclidean norm (so $\|e^{A_{p_*}} z_U\|_U \ge e^{\mu_{\min}^+} \|z_U\|_U$). Applying Lemma 6.2 to the smooth global time-$1$ map $T = \Phi^{\mathrm{phys}}_1$ at $p_*$ (with $a = 1 < b = e^{\mu_{\min}^+}$) gives an open neighborhood $B_{p_*} \ni p_*$ whose forward-trapped set $\Sigma_{p_*} = \bigcap_{j \ge 0} (\Phi^{\mathrm{phys}}_1)^{-j}(B_{p_*})$ is null. Cover the compact manifold $\mathcal{E}_{k, \alpha}$ by finitely many such balls $B_1, \dots, B_M$. Any trajectory converging to a point of $\mathcal{E}_{k, \alpha}$ enters some $B_m$ and stays there for all $t \ge N$ (for some $N \in \mathbb{N}_0$), hence belongs to $\bigcup_{m=1}^M \bigcup_{N=0}^\infty (\Phi^{\mathrm{phys}}_N)^{-1}(\Sigma_m)$, which is a countable union of diffeomorphic preimages of null sets, hence Lebesgue null! Taking the finite union over all non-principal tuples $\alpha$ yields a second null set $\mathcal{N}_2$.
4. **Exponential convergence to a single principal equilibrium:** For every $(W_0, M_0) \in \mathcal{M} \setminus (\mathcal{N}_1 \cup \mathcal{N}_2)$, Step 2 gives $(W(t), M(t)) \to (W_*, M_*) \in \mathcal{E}_{k, \mathrm{prin}}$ (and [HebbianPointLimit.md](HebbianPointLimit.md) further upgrades this convergence to an exponential rate $\|W(t) - W_*\|_F + \|M(t) - M_*\|_F \le C e^{-ct}$ on the tail).

### 7.2. Endpoint $\tau = 1/2$

At the critical endpoint $\tau = 1/2$, the quadratic penalty $-\frac{1}{4(1 - 2\tau)}\|W W^\top - M^2\|_F^2$ in $V_\tau$ degenerates, while $C(t) = e^{-4t} C(0)$ becomes an exact conserved quantity after rescaling $s = e^{2t}, R = s W, N = s M$. Note also that [HebbianIndependentReview.md](HebbianIndependentReview.md) exhibits an explicit positive-definite counterexample to the matrix trace inequality $\operatorname{tr}(G^{-1} M^{-1} S) \ge \ell \operatorname{tr}(G^{-1} M^{-1} G)$ used in Lipshutz–Lipshutz Appendix C Lemma 6. Fortunately, [HebbianEndpointPersistenceVolume.md](HebbianEndpointPersistenceVolume.md) supplies a completely independent proof of almost-sure persistence at $\tau = 1/2$ for all $1 \le k < n$ via the exact fixed-defect fiber divergence formula and Liouville volume growth; combining it with the interior convergence theorem ([HebbianSpectralPeeling.md](HebbianSpectralPeeling.md), valid at $\tau = 1/2$), non-principal exclusion (Step 3 above, since Lemma 4.3 holds for all $0 < \tau \le 1/2$), and exponential point convergence ([HebbianPointLimit.md](HebbianPointLimit.md)) establishes Theorem B at $\tau = 1/2$ as well.

---

## Section 8. Verification Status and Modular Proof Map

| Component | Mathematical Status | Formal Lean 4 Coverage | Numerical Check (`sub5_verify_collapse.py`) |
|---|---|---|---|
| Exact global quartic Lyapunov $V_\tau$, Form 2, $\dot V_\tau = \mathcal{D}_k \ge 0$, zero characterization (Prop. 1.1) | Complete proof | **Lean 4 certified** ([HebbianQuarticLyapunov.lean](HebbianQuarticLyapunov.lean)) | Test 1: Form err $4.5\times 10^{-16}$, deriv err $1.3\times 10^{-7}$ |
| Explicit global coercivity & boundedness (Prop. 1.2) | Complete proof | Cubic barrier in [HebbianGlobalBounds.lean](HebbianGlobalBounds.lean); quartic bound elementary from `V_tau_eq_cone_form` | Test 1: $0$ violations across $60$ random multi-scale trials |
| Courant–Fischer spectral dichotomy & $r = 0$ exclusion (§2) | Complete proof | Defect cone in [HebbianCone.lean](HebbianCone.lean); scalar dichotomy written | Verified in Test 2 |
| Kato parallel-transport block ODEs, Sylvester series, $L^1$ bounds (§3) | Complete proof | Written | Test 2 ($k=3, r=1, q=2$ & $k=4, r=2, q=2$): recon err $\le 3.6\times 10^{-10}$, $f_s$ err $\le 1.1\times 10^{-16}$ |
| Orthogonal block dissipation identity $\mathcal{D}_r \le \mathcal{D}_k$ & active convergence (§4) | Complete proof | Written (uses `V_tau_deriv_eq_zero_iff`) | Test 1: identity err $3.6\times 10^{-14}$; Test 2: $\mathcal{D}_r \le \mathcal{D}_k$ throughout |
| Constant-projector signed-energy superexponential decay & $e^{t/\tau} D \to D_\infty \succ 0$ (§5) | Complete proof | **Core scalar & trace lemmas Lean 4 certified** ([CodexCollapseFastTime.lean](CodexCollapseFastTime.lean)) | Test 2: $\|Y\| \to 10^{-55}, 10^{-48}$; $V_{1/2} \le 0$; $e^{t/\tau}D$ drift $\le 1.8\times 10^{-14}$, $D_\infty \succ 0$ |
| Fast-time blowup, boundary Jacobian with $q(n-r)$ unstable modes (§6.1–6.2) | Complete proof | Written | Test 3 ($k=2,3,4$ w/ repeated $A, B_*, P_*$): non-$(f,f)$ norm $\le 7\times 10^{-15}$, $J_{ff}$ err $\le 1.7\times 10^{-12}$, exact $q(n-r)$ count |
| Trapped-Fiber Cone Lemma (§6.3) | Complete proof | **Lean 4 certified** ([HebbianTrappedFibers.lean](HebbianTrappedFibers.lean)) | — |
| Principal $(O(r)\times O(q))$-bundle saturation, Fubini descent, non-principal exclusion (§6.4–§7) | Complete proof | Interior linearization blocks in [HebbianGlobalBounds.lean](HebbianGlobalBounds.lean); full bundle pullback written | Test 4: exact kernel dim, $\operatorname{rank}(J)=\operatorname{rank}(J^2)$, exact pos/neg counts w/ repeated $A$ |
| Endpoint $\tau = 1/2$ persistence & convergence (§7.2) | Complete proof ([HebbianEndpointPersistenceVolume.md](HebbianEndpointPersistenceVolume.md)) | Partial Lean support ([HebbianClosedPersistence.lean](HebbianClosedPersistence.lean)) | — |
