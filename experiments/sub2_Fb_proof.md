# Algebraic Analysis of $F_b(W, M)$, Unconditional PSD Elimination of $Z = W A^2 W^T$, and an Exact $\kappa$-Free Proof at $\tau = \frac{1}{2}$

Subagent 2 (Algebraic Proof Architect) — `aist-hebbian-antihebbian-global-stability`.  
All formulas and numerical claims below are verified by pure-Python script [sub2_check_Hb.py](file:///Users/yiyuanli/Documents/Document/Work/AI%20for%20Science/Math-to-Solve/experiments/sub2_check_Hb.py).

---

## Executive Summary

We study the Hebbian–Anti-Hebbian ODE ($A \in \mathbb{S}_{++}^n$, $\ell I \preceq A \preceq a I$, $\kappa = a/\ell$, $W \in \mathbb{R}^{k \times n}$, $M \in \mathbb{S}_{++}^k$, $0 < \tau \le \frac{1}{2}$):
$$\dot W = 2(M^{-1} W A - W), \qquad \tau \dot M = M^{-1} S M^{-1} - M,$$
with $S := W A W^T$, $T := S^{1/3}$, $C := M^{-1} S M^{-1}$, $G := M - C = -\tau \dot M$, $\Gamma := W W^T = B^2$, and $Z := W A^2 W^T$.

1. **Exact formula for $\dot F_b$ and its $Z$-coefficient $H_b$ (Section 1):** Using Daleckii–Krein for $\dot T = \mathcal{L}_T^{-1}(\dot S)$ (where $\mathcal{L}_T(Y) = T^2 Y + T Y T + Y T^2$) and Codex's noncommutative identity from [HebbianEnvelopeWindow.md](file:///Users/yiyuanli/Documents/Document/Work/AI%20for%20Science/Math-to-Solve/experiments/HebbianEnvelopeWindow.md),
   $$\dot F_b = \operatorname{tr}(H_b Z) - 4\operatorname{tr}(T^2) - 4\operatorname{tr}(M^{-1}S) + 4\operatorname{tr}(\Gamma) - \frac{4b}{3}\operatorname{tr}(MT - T^2) + \frac{b}{\tau}\Big(\|M - T\|_F^2 + \operatorname{tr}[P^T(M + T)P]\Big),$$
   where $P = (M^{-1} - T^{-1})S^{1/2}$ and
   $$H_b = 2(X_b M^{-1} + M^{-1} X_b), \qquad X_b := \left(1 - \frac{b}{3}\right)T^{-1} + b\mathcal{L}_T^{-1}(M).$$
2. **Exact Noncommutative Obstruction for $F_b$ and All Naive Penalties $h(M, T)$ (Section 2):** Although $X_b \succ 0$ for all $0 \le b \le 3$ (since $\mathcal{L}_T^{-1}$ is completely positive), the anticommutator $H_b = 2(X_b M^{-1} + M^{-1} X_b)$ is **not** PSD when $M$ and $T$ do not commute ($k \ge 2$). Even restricted to the spectral box $\ell I \preceq M, T \preceq a I$, $H_b$ acquires a negative eigenvalue as soon as $\kappa > \kappa_c(b)$, with $\kappa_c(0) = 3 + 2\sqrt{2} \approx 5.8284$ down to $\kappa_c(3) \approx 3.1737$. By an **explicit rank-1 spike construction**, any negative eigenvalue of $H_g$ at any box+cone state allows valid states $(W, M, A)$ inside $\ell I \preceq M, B, T \preceq a I$ and $\Gamma \succeq 2\tau M^2$ where $\dot F_b < -10^8 \to -\infty$ as $\kappa \to \infty$. All 8 tested naive matrix penalties $h(M, T)$ (Frobenius powers, von Neumann entropy, LogDet, $\log$-Frobenius, weighted quadratics, cubic Bregman) suffer the exact same obstruction.
3. **Exact Iff Characterization of Unconditionally PSD $H_g \succeq 0$ & Operator-Monotone Lift (Section 3):** Introducing the Lyapunov-solved dimensionless variable $V := 2\mathcal{S}_M^{-1}(C)$ solving $M V + V M = 2 M^{-1} S M^{-1} = 2 C$ (so $V = I$ at equilibrium and $M(I - V) + (I - V)M = 2 G$), every smooth $g(M, S) = \Psi(M, V)$ satisfies
   $$H_g = 2\mathcal{S}_{M^{-1}}(\nabla_S g) = 4 M^{-2}(\nabla_V \Psi)M^{-2} \succeq 0 \iff \nabla_V \Psi(M, V) \succeq 0.$$
   By Löwner's theorem, for every operator-monotone $f : (0, \infty) \to \mathbb{R}$ with $f'(1) = 1$, the functional
   $$F_f(W, M) := \operatorname{tr}\big(M^2 f(V)\big) + \frac{3 - 2 f(1)}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T)$$
   has **$H_{F_f} \succ 0$ unconditionally for all non-commuting $M, S \succ 0$ and all $k \ge 1$**. For $f(v) = v^\theta / \theta$ ($\theta \in (0, 1]$), $k = 1$ with $\theta = \frac{1}{3}$ recovers $F_3$ identically, while $\theta = 1$ recovers the original saddle function $L(W, M)$.
4. **EXACT, $\kappa$-FREE, DIMENSION-FREE PROOF AT THE CRITICAL ENDPOINT $\tau = \frac{1}{2}$ (Section 4):** Setting $\theta = 1$ (i.e., $L(W, M) = \operatorname{tr}(M^{-1} S) + \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T)$) and combining two exact identities—the Pythagorean decomposition of $\|\dot W\|_F^2$ and the Gram identity $\frac{d}{dt}(\Gamma - M^2) = -4(\Gamma - M^2)$ at $\tau = \frac{1}{2}$—yields on every compact invariant interior set $K \subset \{M \succ 0\}$ (where $\Gamma \equiv M^2$):
   $$\dot L(W, M) = 4\big\|M^{-1}(W A - S M^{-2} W)\big\|_F^2 + 2\big\|M - M^{-1} S M^{-1}\big\|_F^2 \ge 0,$$
   with equality **if and only if** $(W, M)$ is an equilibrium. This **completely resolves global convergence to equilibria at $\tau = \frac{1}{2}$ for all $k \ge 1$, all $n \ge k$, and all $A \succ 0$ ($\kappa(A)$ unrestricted)** on every compact invariant interior set (and globally for every initial condition with $\Gamma(0) \succeq M(0)^2$, including global existence and strict separation from the singular boundary $\lambda_{\min}(M) = 0$!).
5. **Exact Equilibrium Law and Non-Equilibrium Obstruction for $0 < \tau < \frac{1}{2}$ (Section 5):** For arbitrary $\Psi(M, V)$ with unconstrained $\Gamma$, we prove an exact universal equilibrium stability quadratic in $u(r) = -K_{12} \frac{m_1^4 m_2^4}{(m_1+m_2)^2}$ showing $F_\theta$ ($\theta \in (0, \sqrt{7}-2)$) is strictly positive at equilibrium for **all** eigenvalue ratios $r \in (0, \infty)$ and all $0 < \tau \le \frac{1}{2}$. However, far from equilibrium when $\tau < \frac{1}{2}$ and $\Gamma$ is decoupled from $M^2$, we exhibit an explicit box counterexample $M = \operatorname{diag}(1, K)$, $T = R(\phi)\operatorname{diag}(1, K)R(\phi)^T$ where the exact cross-coupling coefficient $3 - \frac{2(2m_1 + m_2)}{m_1 + m_2} = \frac{m_2 - m_1}{m_1 + m_2} > 0$ drives $-\frac{1}{\tau}\langle \nabla_M g, G \rangle < 0$ for large $K$. Thus a $\kappa$-free proof for $0 < \tau < \frac{1}{2}$ must exploit either dynamical coupling between $\Gamma(t)$ and $M(t)^2$ along orbits (as at $\tau = \frac{1}{2}$) or observables beyond $(M, S, \Gamma)$.

---

## 1. Exact Analytic Formula for $\dot F_b$ for General $k \ge 1$

Recall
$$F_b(W, M) = L_0(W) - \frac{b}{2}\|M - T\|_F^2 = \frac{3}{2}\operatorname{tr}(S^{2/3}) - \operatorname{tr}(W W^T) - \frac{b}{2}\operatorname{tr}((M - T)^2).$$

### 1.1 Fundamental ODE Derivatives
From $\dot W = 2(M^{-1} W A - W)$ and $\tau \dot M = C - M = -G$:
$$\dot S = \dot W A W^T + W A \dot W^T = 2(M^{-1} Z + Z M^{-1}) - 4 S, \qquad Z := W A^2 W^T \succeq 0,$$
$$\dot \Gamma = \dot W W^T + W \dot W^T = 2(M^{-1} S + S M^{-1}) - 4\Gamma.$$
Since $\nabla_S\big(\frac{3}{2}\operatorname{tr}(S^{2/3})\big) = S^{-1/3} = T^{-1}$, we obtain
$$\dot L_0 = \operatorname{tr}(T^{-1}\dot S) - \operatorname{tr}(\dot\Gamma) = 2\operatorname{tr}\big((T^{-1} M^{-1} + M^{-1} T^{-1}) Z\big) - 4\operatorname{tr}(T^2) - 4\operatorname{tr}(M^{-1}S) + 4\operatorname{tr}(\Gamma).$$

### 1.2 Daleckii–Krein Derivative of $T = S^{1/3}$
Differentiating $T^3 = S$ gives $\mathcal{L}_T(\dot T) = \dot S$, where the self-adjoint positive definite linear superoperator $\mathcal{L}_T : \mathbb{S}^k \to \mathbb{S}^k$ is
$$\mathcal{L}_T(Y) := T^2 Y + T Y T + Y T^2.$$
In an orthonormal eigenbasis of $T = \operatorname{diag}(t_1, \dots, t_k)$ ($t_i > 0$),
$$(\mathcal{L}_T^{-1}(Y))_{ij} = \frac{Y_{ij}}{t_i^2 + t_i t_j + t_j^2}, \qquad (\dot T)_{ij} = \frac{(\dot S)_{ij}}{t_i^2 + t_i t_j + t_j^2}.$$
By the Löwner integral representation of the operator-monotone function $x^{1/3}$,
$$\mathcal{L}_T^{-1}(Y) = \frac{\sqrt{3}}{2\pi} \int_0^\infty u^{1/3} (S + u I)^{-1} Y (S + u I)^{-1} \, du,$$
which proves that $\mathcal{L}_T^{-1}$ is **completely positive** (in particular, $M \succ 0 \implies R := \mathcal{L}_T^{-1}(M) \succ 0$). Moreover,
$$\mathcal{L}_T^{-1}(T) = \frac{1}{3} T^{-1}, \qquad \mathcal{L}_T^{-1}(T^3) = \frac{1}{3} T.$$

### 1.3 Assembling $\dot F_b$
Differentiating $F_b = L_0 - \frac{b}{2}\|M - T\|_F^2$ gives $\dot F_b = \dot L_0 - b\langle M - T, \dot M \rangle + b\langle M - T, \dot T \rangle$:
1. **The $\dot M$ term** uses Codex's exact noncommutative identity $\langle T - C, \Delta \rangle = \operatorname{tr}[P^T(M + T)P]$ with $\Delta = M - T$ and $P = (M^{-1} - T^{-1})S^{1/2}$:
   $$-b\langle M - T, \dot M \rangle = \frac{b}{\tau}\langle \Delta, G \rangle = \frac{b}{\tau}\Big(\|M - T\|_F^2 + \operatorname{tr}\big[P^T(M + T)P\big]\Big) \ge 0.$$
2. **The $\dot T$ term** uses self-adjointness of $\mathcal{L}_T^{-1}$. Setting $Q := \mathcal{L}_T^{-1}(M - T) = R - \frac{1}{3} T^{-1}$ where $R := \mathcal{L}_T^{-1}(M)$,
   $$b\langle M - T, \dot T \rangle = b\operatorname{tr}(Q \dot S) = 2b\operatorname{tr}\big((Q M^{-1} + M^{-1} Q) Z\big) - 4b\operatorname{tr}(Q S).$$
   Using $\operatorname{tr}(Q S) = \operatorname{tr}((M - T)\mathcal{L}_T^{-1}(T^3)) = \frac{1}{3}\operatorname{tr}((M - T)T) = \frac{1}{3}\operatorname{tr}(M T - T^2)$, we collect the $Z$-terms from $\dot L_0$ and $b\langle M - T, \dot T\rangle$:
   $$T^{-1} + b Q = \left(1 - \frac{b}{3}\right)T^{-1} + b\mathcal{L}_T^{-1}(M) =: X_b.$$
   Hence the **exact formula for all $k \ge 1$** is:
   $$\boxed{\dot F_b = \operatorname{tr}(H_b Z) - 4\operatorname{tr}(T^2) - 4\operatorname{tr}(M^{-1}S) + 4\operatorname{tr}(\Gamma) - \frac{4b}{3}\operatorname{tr}(MT - T^2) + \frac{b}{\tau}\Big(\|M - T\|_F^2 + \operatorname{tr}\big[P^T(M + T)P\big]\Big),}$$
   with
   $$\boxed{H_b := 2\big(X_b M^{-1} + M^{-1} X_b\big), \qquad X_b = \left(1 - \frac{b}{3}\right)T^{-1} + b\mathcal{L}_T^{-1}(M).}$$
   In the $T$-eigenbasis, $(X_b)_{ij} = \big(1 - \frac{b}{3}\big)t_i^{-1}\delta_{ij} + \frac{b M_{ij}}{t_i^2 + t_i t_j + t_j^2}$.

   *Verification (`PART 1` of `sub2_check_Hb.py`):* Matches central finite differences on random $(k=3, n=5)$ states to $|\text{diff}| \le 8.6 \times 10^{-8}$ across $b \in \{0, 0.5, 1.5, 3\}$.

### 1.4 Matrix Cauchy–Schwarz Bound on $Z = W A^2 W^T$
For any full-row-rank $W \in \mathbb{R}^{k \times n}$ ($\Gamma = W W^T \succ 0$) and any symmetric $A$, define $E := W A - S\Gamma^{-1}W$. Notice $E W^T = W A W^T - S\Gamma^{-1}W W^T = 0$, and
$$E E^T = W A^2 W^T - S\Gamma^{-1}S = Z - S\Gamma^{-1}S \succeq 0.$$
Thus **if** $H_b \succeq 0$, then $\operatorname{tr}(H_b Z) \ge \operatorname{tr}(H_b S\Gamma^{-1}S)$, eliminating $A$, $n$, and $\kappa(A)$ completely.

---

## 2. Noncommutative Obstruction: Why $H_b \not\succeq 0$ and Why $\dot F_b \to -\infty$ for $k \ge 2$

By congruence with $M \succ 0$,
$$H_b = 2 M^{-1}(M X_b + X_b M) M^{-1} \succeq 0 \iff P_b := M X_b + X_b M \succeq 0.$$
When $M$ and $T$ commute (in particular $k = 1$), $M X_b + X_b M = 2 M X_b \succ 0$ for all $0 \le b \le 3$. When $M$ and $T$ do **not** commute ($k \ge 2$), $P_b$ fails to be PSD even for moderate condition numbers:

### 2.1 Exact Analytic Failures of $H_b \succeq 0$
- **At $b = 0$ ($L_0$ alone):** Take $T = \operatorname{diag}(\ell, a)$ and $M = R(\frac{\pi}{4})\operatorname{diag}(\ell, a)R(\frac{\pi}{4})^T = \frac{1}{2}\begin{pmatrix} a+\ell & a-\ell \\ a-\ell & a+\ell \end{pmatrix}$ inside the spectral box $\ell I \preceq M, T \preceq a I$. Then
  $$\det(M T^{-1} + T^{-1} M) = \frac{(a+\ell)^2}{4 a^2 \ell^2}(6 a\ell - a^2 - \ell^2) = \frac{(a+\ell)^2}{4 a^2}(6\kappa - \kappa^2 - 1) < 0 \iff \kappa > 3 + 2\sqrt{2} \approx 5.828427.$$
- **At $b = 3$ ($X_3 = 3 R = 3\mathcal{L}_T^{-1}(M)$):** Let $T = \operatorname{diag}(1, 2)$, so $k_{11} = \frac{1}{3}$, $k_{12} = \frac{1}{7}$, $k_{22} = \frac{1}{12}$, and $M = \begin{pmatrix} 1 & c \\ c & d \end{pmatrix}$ with $d \ll 1$, $c = \sqrt{d}(1 - \delta)$. Then
  $$\frac{1}{4 d}\det(M R + R M) \longrightarrow k_{11} k_{12} - \frac{1}{4}(k_{11} + k_{12})^2 = \frac{1}{21} - \frac{25}{441} = -\frac{4}{441} < 0.$$
  Thus $H_3$ already fails PSD at $t_2/t_1 = 2$ for unrestricted $M$, and on the spectral box $\ell I \preceq M, T \preceq a I$ fails immediately above $\kappa_c(3) \approx 3.1737$.

### 2.2 Spectral-Box Threshold Table (`PART 2` of `sub2_check_Hb.py`)
On $\ell I \preceq M, T \preceq a I$ ($k = 2$), $H_b \succeq 0$ fails above $\kappa_c(b)$:

| $b$ | $0.0$ | $0.5$ | $1.0$ | $1.5$ | $2.0$ | $2.5$ | $3.0$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\kappa_c(b)$ | $5.82843$ | $4.87953$ | $4.33397$ | $3.95276$ | $3.65081$ | $3.39603$ | $3.17370$ |

### 2.3 Theorem (Exact Necessity of $H_g \succeq 0$ via Rank-1 Spike)
**Theorem 1.** *Let $F(W, M) = g(M, S, \Gamma)$ be any smooth function of $(M, S, \Gamma)$, so $\dot F = \operatorname{tr}(H_g Z) + R(M, S, \Gamma)$ with $H_g = 2\mathcal{S}_{M^{-1}}(\nabla_S g)$. Suppose there exist $M, T, \Gamma \in \mathbb{S}_{++}^k$ with $\Gamma \succeq 2\tau M^2$ such that $H_g(M, T^3, \Gamma)$ has a negative eigenvalue $v^T H_g v < 0$ ($\|v\| = 1$). Then for arbitrarily small $\epsilon > 0$ and fixed $0 < \delta < \lambda_{\min}(T^3)$, setting $n = k + 1$, $\Gamma_0 = \Gamma - \epsilon^2 v v^T$, $S_0 = T^3 - \delta v v^T$, $W_0 = \Gamma_0^{1/2}$, $A_0 = \Gamma_0^{-1/2} S_0 \Gamma_0^{-1/2}$, and*
$$W = [W_0, \;\epsilon v] \in \mathbb{R}^{k \times (k+1)}, \qquad A = \operatorname{diag}\!\left(A_0, \;\frac{\delta}{\epsilon^2}\right) \in \mathbb{S}_{++}^{k+1},$$
*realizes the exact same $(M, S, \Gamma)$ (and, once scaled so $\lambda_{\min}(A_0) \le \lambda_{\min}(M, B, T)$, satisfies both the spectral box $\ell I \preceq M, B, T \preceq a I$ and the invariant cone $\Gamma \succeq 2\tau M^2$), while*
$$Z = W A^2 W^T = W_0 A_0^2 W_0^T + \frac{\delta^2}{\epsilon^2} v v^T \implies \dot F(W, M) = O(1) + \frac{\delta^2}{\epsilon^2}(v^T H_g v) \longrightarrow -\infty \quad (\epsilon \to 0).$$

*Verification (`PART 3` of `sub2_check_Hb.py`):* With $M = R(\frac{\pi}{4})\operatorname{diag}(20, 140)R(\frac{\pi}{4})^T$, $T = \operatorname{diag}(20, 140)$, $\Gamma = M^2$ (strictly inside the spectral box $[\ell_A, a_A] \approx [0.79, 10^9]$ and cone $\Gamma \succeq 2\tau M^2$), we obtain $\dot F_b \in [-2.69 \times 10^9, -1.90 \times 10^8] < 0$ for all $b \in \{0, 1, 2, 3\}$ and both $\tau = 0.5$ and $\tau = 0.25$.

### 2.4 Failure of All 8 Alternative Naive Matrix Penalties $h(M, T)$ (`PART 4`)
Every naive penalty $F_h = L_0 - h(M, T)$ produces a non-commuting $\nabla_S g$ whose anticommutator $H_h = 2\mathcal{S}_{M^{-1}}(\nabla_S g)$ has strictly negative eigenvalues:
- $\frac{1}{4}\|M^2 - T^2\|_F^2$: $\lambda_{\min}(H) = -2.59 \times 10^2$
- $\|M^{1/2} - T^{1/2}\|_F^2$: $\lambda_{\min}(H) = -1.98 \times 10^1$
- von Neumann entropy $\operatorname{tr}(M\log M - M\log T - M + T)$: $\lambda_{\min}(H) = -1.47 \times 10^2$
- LogDet $\operatorname{tr}(M T^{-1} - I) - \log\det(M T^{-1})$: $\lambda_{\min}(H) = -4.67 \times 10^2$
- $\frac{1}{2}\|\log M - \log T\|_F^2$: $\lambda_{\min}(H) = -3.59 \times 10^1$
- $\frac{1}{2}\operatorname{tr}(T^{-1}(M-T)T(M-T))$: $\lambda_{\min}(H) = -9.02 \times 10^3$
- $\frac{1}{2}\operatorname{tr}(M^{-1}(M-T)M(M-T))$: $\lambda_{\min}(H) = -3.02 \times 10^2$
- Cubic Bregman $\frac{1}{2}\operatorname{tr}(M^3/3 - T^3/3 - T^2(M-T))$: $\lambda_{\min}(H) = -1.75 \times 10^1$

---

## 3. Exact Characterization of Unconditionally PSD $H_g \succeq 0$ and the Operator-Monotone Family

For any smooth $F(W, M) = g(M, S, \Gamma)$, define the Lyapunov superoperator $\mathcal{S}_M(Y) := M Y + Y M$ (self-adjoint and SPD on $\mathbb{S}^k$) and introduce the dimensionless SPD matrix $V = V(M, S) \succ 0$ solving
$$\boxed{M V + V M = 2 C = 2 M^{-1} S M^{-1}, \qquad \text{i.e., } V = 2\mathcal{S}_M^{-1}(M^{-1} S M^{-1}) = 2\int_0^\infty e^{-s M} C e^{-s M} \, ds.}$$
Notice its remarkable algebraic properties:
1. $V = I \iff C = M \iff S = M^3$ (equilibrium manifold).
2. $M(I - V) + (I - V)M = 2(M - C) = 2 G = -2\tau \dot M$, so $I - V = 2\mathcal{S}_M^{-1}(G)$.
3. For fixed $M$, $S \mapsto V$ is a linear bijection with $\delta_S V = 2\mathcal{S}_M^{-1}(M^{-1}(\delta S)M^{-1})$.

**Theorem 2 (Exact Iff Characterization of $H_g \succeq 0$).** *Write $g(M, S, \Gamma) = \Psi(M, V, \Gamma)$. Then*
$$\nabla_S g = 2 M^{-1}\mathcal{S}_M^{-1}(\nabla_V \Psi) M^{-1}, \qquad H_g = 2\mathcal{S}_{M^{-1}}(\nabla_S g) = 4 M^{-2}\big(\nabla_V \Psi(M, V, \Gamma)\big) M^{-2}.$$
*Consequently, $H_g \succeq 0$ for all $(M, S, \Gamma)$ if and only if $\nabla_V \Psi(M, V, \Gamma) \succeq 0$ for all $(M, V, \Gamma)$.*

*Proof.* $\langle \nabla_S g, \delta S \rangle = \langle \nabla_V \Psi, 2\mathcal{S}_M^{-1}(M^{-1}(\delta S)M^{-1})\rangle = \langle 2 M^{-1}\mathcal{S}_M^{-1}(\nabla_V \Psi)M^{-1}, \delta S\rangle$. Applying $2\mathcal{S}_{M^{-1}}$ gives
$$2\big(M^{-1}\nabla_S g + (\nabla_S g)M^{-1}\big) = 4 M^{-2}\big(M\mathcal{S}_M^{-1}(\nabla_V \Psi) + \mathcal{S}_M^{-1}(\nabla_V \Psi)M\big)M^{-2} = 4 M^{-2}(\nabla_V \Psi)M^{-2}. \qquad \square$$

### Operator-Monotone Construction
By Löwner's theorem, every operator-monotone function $f : (0, \infty) \to \mathbb{R}$ admits the integral representation
$$f(V) = \alpha + \beta V + \int_0^\infty \left(\frac{1}{t + 1} - \frac{1}{t + V}\right) d\mu(t), \qquad \beta \ge 0, \; d\mu \ge 0.$$
Therefore, for any $M \succ 0$ and $V \succ 0$,
$$\nabla_V \operatorname{tr}\big(M^2 f(V)\big) = \beta M^2 + \int_0^\infty (V + t I)^{-1} M^2 (V + t I)^{-1} \, d\mu(t) \succ 0 \quad \text{UNCONDITIONALLY!}$$
Normalizing $f'(1) = 1$ (so $H_g|_{V=I} = 4 M^{-2}$) and matching equilibrium stationarity $\nabla_M g|_{V=I} = 0$ produces the family
$$\boxed{F_f(W, M) := \operatorname{tr}\big(M^2 f(V)\big) + \frac{3 - 2 f(1)}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T), \qquad M V + V M = 2 M^{-1} S M^{-1}.}$$
Specializing to $f(v) = v^\theta / \theta$ ($\theta \in (0, 1]$),
$$F_\theta(W, M) = \frac{1}{\theta}\operatorname{tr}\big(M^2 V^\theta\big) + \frac{3 - 2/\theta}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T):$$
- **$\theta = \frac{1}{3}$** is the exact noncommutative operator-monotone lift of $F_3$ (in $k = 1$, $3 m^2 (s/m^3)^{1/3} - \frac{3}{2} m^2 = \frac{3}{2} t^2 - \frac{3}{2}(m - t)^2$!).
- **$\theta = \frac{1}{2}$** gives $2\operatorname{tr}(M^2 V^{1/2}) - \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T)$, which in $k = 1$ has $\dot F_{1/2} \ge 0$ for all $0 < \tau \le 2$ and all $m, s, B > 0$.
- **$\theta = 1$** gives $\operatorname{tr}(M^2 V) + \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T) = \operatorname{tr}(M^{-1} S) + \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T) = L(W, M)$ (since $\operatorname{tr}(M^2 V) = \frac{1}{2}\operatorname{tr}(M(MV + VM)) = \operatorname{tr}(M C) = \operatorname{tr}(M^{-1} S)$)!

Exact gradient $\nabla_M g_\theta$ (verified to $6.25 \times 10^{-8}$ against FD): setting $P = \nabla_V\big(\frac{1}{\theta}\operatorname{tr}(M^2 V^\theta)\big) \succ 0$ and $Y = \mathcal{S}_M^{-1}(P) \succ 0$,
$$\nabla_M g_\theta = \frac{1}{\theta}(M V^\theta + V^\theta M) + \left(3 - \frac{2}{\theta}\right)M - (V Y + Y V) - 2(C Y M^{-1} + M^{-1} Y C).$$

---

## 4. Exact, $\kappa$-Free, Dimension-Free Proof at $\tau = \frac{1}{2}$ (via $\theta = 1$, i.e. $L(W, M)$)

Taking $\theta = 1$ yields the original saddle function
$$L(W, M) = \operatorname{tr}(M^{-1} S) + \frac{1}{2}\operatorname{tr}(M^2) - \operatorname{tr}(W W^T),$$
for which $\dot L = \|\dot W\|_F^2 - \frac{1}{\tau}\|G\|_F^2$ with $G = M - C = M - M^{-1} S M^{-1}$.

### Lemma 1 (Exact Pythagorean Identity for $\|\dot W\|_F^2$)
*For every $W \in \mathbb{R}^{k \times n}$ with $\Gamma = W W^T \succ 0$, every $M \in \mathbb{S}_{++}^k$, and every symmetric $A \in \mathbb{S}^n$, define $E := W A - S\Gamma^{-1}W$. Then*
$$\boxed{\|\dot W\|_F^2 = 4\big\|M^{-1}(W A - S\Gamma^{-1}W)\big\|_F^2 + 4\big\|M^{-1} S \Gamma^{-1/2} - \Gamma^{1/2}\big\|_F^2.}$$
*Furthermore, letting $D := \Gamma - M^2$, we have the exact identity $M^{-1} S \Gamma^{-1/2} - \Gamma^{1/2} = -(G M + D)\Gamma^{-1/2}$.*

*Proof.* Decompose $\dot W = 2 M^{-1}(W A - M W) = 2 M^{-1} E + 2 M^{-1}(S\Gamma^{-1} - M) W$. Because
$$E W^T = W A W^T - S\Gamma^{-1} W W^T = S - S = 0,$$
the two summands are Frobenius-orthogonal:
$$\langle M^{-1} E, \; M^{-1}(S\Gamma^{-1} - M)W \rangle = \operatorname{tr}\big(M^{-1} E W^T (\Gamma^{-1} S - M) M^{-1}\big) = 0.$$
Hence $\|\dot W\|_F^2 = 4\|M^{-1} E\|_F^2 + 4\operatorname{tr}\big(M^{-1}(S\Gamma^{-1} - M)\Gamma(\Gamma^{-1}S - M)M^{-1}\big) = 4\|M^{-1}E\|_F^2 + 4\|M^{-1}S\Gamma^{-1/2} - \Gamma^{1/2}\|_F^2$. Finally,
$$-(G M + D)\Gamma^{-1/2} = \big((M^{-1} S M^{-1} - M) M - (\Gamma - M^2)\big)\Gamma^{-1/2} = M^{-1} S \Gamma^{-1/2} - \Gamma^{1/2}. \qquad \square$$

### Theorem 3 (Exact $\kappa$-Free Global Convergence to Equilibria at $\tau = \frac{1}{2}$)
*Let $\tau = \frac{1}{2}$, let $k \ge 1$, $n \ge k$, and let $A \in \mathbb{S}_{++}^n$ be arbitrary (no condition number bound on $\kappa(A)$!).*
1. *(Exact attracting manifold & complete orbits)* Along every solution of the ODE,
   $$\frac{d}{dt}(\Gamma - M^2) = -4(\Gamma - M^2), \qquad \text{so } \Gamma(t) - M(t)^2 = e^{-4 t}\big(\Gamma(0) - M(0)^2\big).$$
   In particular, $\{\Gamma = M^2\}$ is an invariant manifold, and on every compact invariant interior set $K \subset \{M \succ 0\}$ (including the $\omega$-limit set of every relatively compact forward orbit staying in $\{M \succ 0\}$), **$\Gamma \equiv M^2$ identically**.
2. *(Exact sum-of-squares Lyapunov identity)* At every point of $\{M \succ 0, \Gamma = M^2\}$ (in particular everywhere on $K$),
   $$\boxed{\dot L(W, M) = 4\big\|M^{-1}(W A - S M^{-2} W)\big\|_F^2 + 2\big\|M - M^{-1} S M^{-1}\big\|_F^2 \ge 0.}$$
   Moreover, $\dot L(W, M) = 0$ on $\{M \succ 0, \Gamma = M^2\}$ **if and only if** $(W, M)$ is an equilibrium ($M = M^{-1} S M^{-1} \implies S = M^3$, and $W A = S M^{-2} W = M W$).
3. *(Consequence for compact invariant sets)* Since $L = \frac{1}{2}\operatorname{tr}(M^2)$ takes only finitely many values on equilibria (half-sums of $k$ squared eigenvalues of $A$), the exact internal chain-transitivity argument of [HebbianEnvelopeWindow.md](file:///Users/yiyuanli/Documents/Document/Work/AI%20for%20Science/Math-to-Solve/experiments/HebbianEnvelopeWindow.md) shows that **every compact invariant interior set $K \subset \{M \succ 0\}$ consists solely of equilibria** (excluding all compact interior periodic orbits and chaotic attractors for ALL $k, n, \kappa(A)$).
4. *(Global well-posedness and absence of boundary collapse for $\Gamma(0) \succeq M(0)^2$)* If $\Gamma(0) \succeq M(0)^2$ (in particular on $\{\Gamma = M^2\}$), then $\Gamma(t) \succeq M(t)^2$ for all $t \ge 0$ in the maximal interval of existence. For a minimizing unit eigenvector $v$ of $M(t)$ with eigenvalue $m_{\min}(t)$,
   $$\frac{1}{2}\dot m_{\min} = \frac{v^T S v}{m_{\min}^2} - m_{\min} \ge \frac{\ell v^T \Gamma v}{m_{\min}^2} - m_{\min} \ge \frac{\ell v^T M^2 v}{m_{\min}^2} - m_{\min} = \ell - m_{\min},$$
   so $M(t) \succeq \min(\lambda_{\min}(M(0)), \ell) I \succ 0$ for all $t \ge 0$. Similarly, $\Gamma(t) = M(t)^2 + e^{-4t} D(0)$ yields $\frac{1}{2}\dot m_{\max} \le a(1 + e^{-4t}\|D(0)\|/m_{\max}^2) - m_{\max}$, giving uniform upper bounds on $\|M(t)\|$ and $\|W(t)\|_F^2 = \operatorname{tr}(\Gamma(t))$. Thus **every forward orbit with $\Gamma(0) \succeq M(0)^2$ exists globally, stays uniformly bounded away from the singular boundary and infinity, and has an $\omega$-limit set consisting purely of equilibria**.
5. *(Open neighborhood Lyapunov function)* On any compact neighborhood of $\{\Gamma = M^2\}$ in $\{M \succ 0\}$ with $\|D\|_F = \|\Gamma - M^2\|_F \le \delta$ sufficiently small, $L_c := L - c\|D\|_F^2$ satisfies $\dot L_c = 4\|M^{-1}E\|_F^2 + 4\|(G M + D)\Gamma^{-1/2}\|_F^2 - 2\|G\|_F^2 + 8 c\|D\|_F^2 > 0$ at every non-equilibrium point for $c$ sufficiently large.

*Proof of (2).* On $\{\Gamma = M^2\}$, $D = 0$, so by Lemma 1, $\|\dot W\|_F^2 = 4\|M^{-1}E\|_F^2 + 4\|G\|_F^2$. Substituting $\tau = \frac{1}{2}$ into $\dot L = \|\dot W\|_F^2 - \frac{1}{\tau}\|G\|_F^2$ gives $\dot L = 4\|M^{-1}E\|_F^2 + (4 - 2)\|G\|_F^2$. $\square$

*Verification (`PART 6` of `sub2_check_Hb.py`):* Across 50 random $(k=3, n=5, \kappa(A)=10^6)$ states on $\{\Gamma = M^2\}$, both Lemma 1 and the sum-of-squares formula hold to relative error $\le 2 \times 10^{-14}$. Full RK4 trajectories at $\tau = \frac{1}{2}$, $k = 2$, $\kappa(A) = 10^4$ confirm strict monotonicity of $L(t)$ on $\{\Gamma = M^2\}$ and exact $e^{-4t}$ decay of $\|D(t)\|_F$ off-manifold (`ratio = 1.000000`).

---

## 5. Analysis of the Reduced $(M, S, \Gamma)$ Problem for $0 < \tau < \frac{1}{2}$

When $0 < \tau < \frac{1}{2}$, $\Gamma(t) = 2\tau M(t)^2 + (1 - 2\tau)\int_0^\infty 4 e^{-4s} M(t - s)^2\,ds$ does **not** collapse to $M(t)^2$, and $L(W, M)$ itself cannot be a pointwise Lyapunov function for $\tau < \frac{1}{4}$ (since $4 - \frac{1}{\tau} < 0$ even in $k = 1$). Therefore, any $\kappa$-free Lyapunov function $F(W, M) = \Psi(M, V) - \operatorname{tr}(\Gamma)$ with $H_g = 4 M^{-2}(\nabla_V \Psi)M^{-2} \succeq 0$ must have $-\frac{1}{\tau}\langle \nabla_M g, G \rangle \ge 0$ (concave in $M$ / $V$).

### 5.1 Exact Universal Equilibrium Criterion for ALL Smooth $\Psi(M, V)$
Eliminating $Z \succeq S\Gamma^{-1}S$ (valid because $H_g \succeq 0$) and minimizing over all $\Gamma \succ 0$ via the exact matrix completing-the-square identity
$$\operatorname{tr}(H_g S\Gamma^{-1}S) + 4\operatorname{tr}(\Gamma) = 4\Big\|\Gamma^{1/2} - \Big(\tfrac{1}{4} S H_g S\Big)^{1/2}\Gamma^{-1/2}\Big\|_F^2 + 4\operatorname{tr}\big((S H_g S)^{1/2}\big),$$
yields the pure $(M, S)$-only lower bound
$$\dot F_{\min}(M, S) := 4\operatorname{tr}\big((S H_g S)^{1/2}\big) - 4\operatorname{tr}((\nabla_S g) S) - 4\operatorname{tr}(M^{-1} S) - \frac{1}{\tau}\langle \nabla_M g, G \rangle.$$
Linearizing around an equilibrium $M = \operatorname{diag}(m_1, m_2)$ ($r = m_2/m_1$), $S = M^3$ along an off-diagonal perturbation $\delta S_{12} = \epsilon$ (the unique transverse mode modulo rotations!) gives an **exact universal formula** depending only on the dimensionless second-derivative parameter
$$u(r) := -K_{12}^{(U)}\frac{m_1^4 m_2^4}{(m_1 + m_2)^2} = -4 K_{12}^{(V)}\frac{1}{(m_1 + m_2)^2} \quad \text{at } M = \operatorname{diag}(1, r), \; V = I:$$
$$\frac{\dot F_{\min}(\delta S_{\text{off}})}{\epsilon^2}\Bigg|_{\tau = 1/2} = \frac{1}{r^2(1 + r^2)}\Big[-(1 + r)^2 u^2 + 8(1 + r + r^2) u - 8 r\Big],$$
(and for general $0 < \tau \le \frac{1}{2}$, `term_M` adds $+\big(\frac{2}{\tau} - 4\big)\frac{1}{r^2}\big(u\frac{1 + r + r^2}{r} - 1\big) > 0$ whenever $u > \frac{r}{1 + r + r^2}$).
- Strict positivity for all $r \in (0, \infty)$ at $\tau = \frac{1}{2}$ holds for any $u(r) \in (3 - \sqrt{7}, \, 3 + \sqrt{7}) \approx (0.3542, \, 5.6458)$, and as $r \to \infty$ requires $u(r) > \frac{1}{r}$, i.e., **$-K_{12}^{(V)} \gtrsim \frac{1}{4} r$**.
- Our operator-monotone family $F_\theta(W, M) = \frac{1}{\theta}\operatorname{tr}(M^2 V^\theta) + \frac{3 - 2/\theta}{2}\operatorname{tr}(M^2) - \operatorname{tr}(\Gamma)$ achieves
  $$u(r) = 2(1 - \theta)\frac{1 + r^2}{(1 + r)^2} \in \big[1 - \theta, \; 2(1 - \theta)\big),$$
  which lies strictly inside the stability interval for **all $r \in (0, \infty)$ and all $0 < \tau \le \frac{1}{2}$** whenever $0 < \theta < \sqrt{7} - 2 \approx 0.6458$! (`PART 5a` matches the analytic formula to $< 8 \times 10^{-7}$ for $r \in [1, 100]$.)
- By contrast, unweighted Lyapunov-solved functions $\operatorname{tr}(f(M^\alpha U M^\alpha))$ with $\alpha > -1$ have $u(r) \sim 4 r^{-2} \ll r^{-1}$, failing even at equilibrium once $r \gtrsim 3$.

### 5.2 Exact Non-Equilibrium Obstruction for Pointwise $(M, S)$-Only Bounds when $\tau < \frac{1}{2}$
Despite having $H_g \succ 0$ unconditionally and strictly positive equilibrium Hessian for all $r \in (0, \infty)$, the operator-monotone family $F_\theta$ ($\theta < \frac{2}{3}$) fails **pointwise** positivity of $\dot F_{\min}(M, S)$ (and even with box-constrained $\ell^2 I \preceq \Gamma \preceq a^2 I$) at large $\kappa$ when $\Gamma$ is decoupled from $M^2$.

**Algebraic Mechanism:** In the eigenbasis of $M = \operatorname{diag}(m_1, m_2)$ with $m_2 > m_1$, expanding $(\nabla_M g)_{11}$ from Theorem 2 gives:
$$(\nabla_M g)_{11} = (\nabla_M \Psi)_{11} - \frac{1}{m_1}\left(3 v_{11} P_{11} + \frac{2(2 m_1 + m_2)}{m_1 + m_2} v_{12} P_{12}\right), \qquad P = \nabla_V \Psi \succeq 0.$$
Because $\Psi$ is concave in $V$ (required for $-\langle\nabla_M g, G\rangle > 0$) and weighted by $M^2$ (required by the equilibrium bound $-K_{12}^{(V)} \gtrsim \frac{1}{4} r$), at a non-commuting state with $v_{11} \gg v_{22} \sim 1$ and $v_{12} \ne 0$, $P$ is dominated by the smaller-eigenvalue eigendirection of $V$: $P_{12} \approx -\frac{v_{12}}{v_{11}} P_{22}$, $P_{11} \approx \frac{v_{12}^2}{v_{11}^2} P_{22}$, where $P_{22} \sim m_2^2 v_2^{\theta - 1}$. Substituting into the parenthesis yields
$$3 v_{11} P_{11} + \frac{2(2 m_1 + m_2)}{m_1 + m_2} v_{12} P_{12} \approx \underbrace{\left(3 - \frac{2(2 m_1 + m_2)}{m_1 + m_2}\right)}_{=\,\frac{m_2 - m_1}{m_1 + m_2} > 0} \frac{v_{12}^2}{v_{11}} P_{22} > 0!$$
Taking the explicit spectral-box state $M = \operatorname{diag}(1, K)$ and $T = R(\phi)\operatorname{diag}(1, K)R(\phi)^T$ with $\phi \sim K^{-3/2}$ (so $V_{11} = O(1) > 1$, $G_{11} < 0$, $V_{22} \approx 1$, $V_{12}^2 / V_{11} \approx 4/K$), the negative pollution term scales as $-\frac{4}{K} K^2 = -4 K \to -\infty$ while $(\nabla_M \Psi)_{11} = O(1)$, forcing $-\frac{1}{\tau}\langle \nabla_M g, G \rangle \to -\infty$ (`PART 5c`: at $K = 10, 30, 100$ with $\tau = 0.25$, $\dot F_{0.5,\min} = -6.94\times 10^3, -5.42\times 10^5, -3.08\times 10^7$).

Notice the **sharp contrast** at the exact same states when $\Gamma = M^2$ and $\tau = \frac{1}{2}$ (`PART 5c`): BOTH $F_{0.5}$ (`+1.57e4`, `+1.17e6`, `+6.80e7`) and $L$ (`+1.13e5`, `+3.39e7`, `+7.52e9`) are **massively positive**, because enforcing $\Gamma = M^2$ forces $\operatorname{tr}(H_g S M^{-2} S)$ to dominate the off-diagonal pollution!

---

## 6. Roadmap: Genuine Proof Path vs. Remaining Gap

| Regime | Status | Mechanism |
| :--- | :--- | :--- |
| **$k = 1$, all $0 < \tau \le \frac{1}{2}$, all $\kappa$** | **PROVED** | $F_3$ (or $F_{1/2}$): $H > 0$ trivially, exact SOS identity. |
| **All $k, n$, $\tau\kappa \le 2$** | **PROVED** (Codex) | $\Phi = 2 L_0 - L$ + noncommutative identity $\operatorname{tr}[P^T(M+T)P] + \|\Delta - G/2\|_F^2 = \|G\|_F^2/4$. |
| **All $k, n$, $\tau = \frac{1}{2}$, ALL $\kappa < \infty$** | **PROVED HERE (Theorem 3)** | Exact collapse $\Gamma = M^2$ on $K$ + Pythagorean identity gives $\dot L = 4\|M^{-1}(WA - SM^{-2}W)\|_F^2 + 2\|M - C\|_F^2 \ge 0$. Also global existence & interior confinement for $\Gamma(0) \succeq M(0)^2$! |
| **All $k, n$, $0 < \tau < \frac{1}{2}$, large $\kappa$** | **OPEN (obstruction pinpointed)** | Any pointwise $(M, S, \Gamma)$-only Lyapunov function $F = g(M, S, \Gamma)$ must satisfy $H_g \succeq 0 \iff g = \Psi(M, V, \Gamma)$ with $\nabla_V \Psi \succeq 0$ (Theorem 1 & 2). Inside this class, $F_\theta$ ($\theta \in (0, 0.645)$) works unconditionally at equilibrium for all $r$, and up to $\kappa \sim 10$ on typical random states, but fails pointwise at large $\kappa$ via the $\frac{m_2 - m_1}{m_1 + m_2}$ off-diagonal coupling when $\Gamma$ is treated as independent of $M^2$. |

**Concrete Next Directions for $0 < \tau < \frac{1}{2}$:**
1. **Dynamical / Nonlocal $\Gamma$–$M^2$ Coupling (extending Theorem 3 below $\tau = \frac{1}{2}$):** Since $\dot L = 4\|M^{-1}E\|_F^2 + 4\|(G M + D)\Gamma^{-1/2}\|_F^2 - \frac{1}{\tau}\|G\|_F^2$ works completely $\kappa$-free when $D = \Gamma - M^2 = 0$ and $\tau > \frac{1}{4}$, investigate whether a *trajectory-level* (time-averaged / invariant-measure / integral-functional using $\Gamma(t) = 2\tau M(t)^2 + (1-2\tau)\int_0^\infty 4 e^{-4s} M(t-s)^2 ds$) estimate on $L$ or $F_\theta$ closes the window $\tau \in (\tau_*, \frac{1}{2}]$ or all $(0, \frac{1}{2}]$.
2. **State-Space Extension Beyond $(M, S, \Gamma)$:** Since $F_b$ and $F_\theta$ fail pointwise only when $W$ injects a huge rank-1 spike along $A^2$ or when $M$ and $S$ are simultaneously wildly misaligned and far from $\Gamma = M^2$, a Lyapunov functional that explicitly tracks $W$ (e.g., via $M^{-1/2} W A^{1/2}$ or an auxiliary matrix variable interpolating between $M^2$ and $\Gamma$) could bypass the pointwise $(M, S, \Gamma)$-only obstruction.
