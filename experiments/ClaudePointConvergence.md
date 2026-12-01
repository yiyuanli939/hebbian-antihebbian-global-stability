# Point limits near families of equilibria: an elementary proof

**Claude · 2026-12-01.** Paper proof, not formalized. Numerical support: check C8 of `claude_audit_checks.py`.

## Why this note exists

`HebbianGlobalStability.md` uses the following fact twice (II.4 for the shadow orbit, Part III for the final limit), each time by citing the stable fibration of Hirsch–Pugh–Shub:

> an orbit whose omega-limit set lies in a compact normally hyperbolic manifold of equilibria converges to one equilibrium.

Below is a direct proof from the ODE, about a page long, with no invariant-manifold theory. It uses one signed quadratic form in the velocity, the same device as the manuscript's II.3.

This is not the first direct proof in the project. `HebbianIntegrablePhase.md` (13:24), restated as Lemma 4.4 of `HebbianCollapseGeneralK.md`, proves the same limit in tubular coordinates and also allows a forcing that is integrable in time, which is what the boundary reduction needs. I found it after writing this note and checked its proof. The argument here is independent of it, needs no tubular neighbourhood, and gives the exponential rate; it does not treat forcing.

With it, the proof needs an invariant-manifold-type statement in only one form: the set of points whose forward orbit stays in a small ball around **one** fixed point with an expanding direction is null. That is the statement `HebbianTrappedFibers.lean` treats by cones and Fubini. The stable manifold of a whole family and its fibration are no longer needed.

## Statement

Let $\Omega\subset\mathbb R^d$ be open, $f\in C^2(\Omega;\mathbb R^d)$, and $N\subset\Omega$ a compact embedded $C^1$ submanifold with $f=0$ on $N$. Write $J_p=Df(p)$ and assume for every $p\in N$:

- **(H1)** $\ker J_p=T_pN$;
- **(H2)** zero is a semisimple eigenvalue, $\mathbb R^d=\ker J_p\oplus\operatorname{range}J_p$;
- **(H3)** $J_p$ has no nonzero eigenvalue on the imaginary axis.

Let $z:[0,\infty)\to\Omega$ solve $\dot z=f(z)$ with $\operatorname{dist}(z(t),N)\to0$. Then there are $C,\kappa>0$ with $|\dot z(t)|\le Ce^{-\kappa t}$. In particular $\int_0^\infty|\dot z|\,dt<\infty$ and $z(t)$ converges to a point of $N$.

(H1) and (H2) together say that the algebraic multiplicity of the eigenvalue $0$ equals $\dim N$.

## Proof

**Step 0. Spectral data near $N$.** On each component of $N$ the zero eigenvalue of $J_p$ has constant multiplicity $m=\dim N$, so by continuity of the spectrum, (H3) and compactness there is $\kappa_0>0$ such that every nonzero eigenvalue of every $J_p$ has $|\operatorname{Re}\lambda|\ge2\kappa_0$. Choose a neighbourhood $\mathcal N$ of $N$ with compact closure in $\Omega$ on which the spectrum of $Df(z)$ splits into three groups: $m$ eigenvalues with $|\lambda|<\kappa_0/2$, the rest with $\operatorname{Re}\lambda\le-\kappa_0$ or $\operatorname{Re}\lambda\ge\kappa_0$. Let $\Pi^c(z),\Pi^s(z),\Pi^u(z)$ be the corresponding Riesz projectors. They are real and $C^1$ in $z$, because $Df$ is $C^1$ and Riesz projectors depend analytically on the matrix. Put, with $J=Df(z)$,

$$
S(z)=\int_0^\infty\big(e^{tJ}\Pi^s\big)^{\!\top}\big(e^{tJ}\Pi^s\big)\,dt,\qquad
U(z)=\int_0^\infty\big(e^{-tJ}\Pi^u\big)^{\!\top}\big(e^{-tJ}\Pi^u\big)\,dt .
$$

Both are $C^1$, symmetric, positive semidefinite, and differentiating the integrands gives the exact identities

$$
SJ+J^\top S=-(\Pi^s)^\top\Pi^s,\qquad UJ+J^\top U=(\Pi^u)^\top\Pi^u .
$$

After shrinking $\mathcal N$ there are uniform constants $0<c_1\le c_2$ with

$$
c_1|\Pi^s v|^2\le v^\top S v\le c_2|\Pi^s v|^2,\qquad c_1|\Pi^u v|^2\le v^\top U v\le c_2|\Pi^u v|^2 .
$$

The upper bounds come from the uniform exponential decay of $e^{tJ}$ on the stable group and of $e^{-tJ}$ on the unstable group; the lower bounds from $|e^{\pm tJ}w|\ge e^{-t\|J\|}|w|$.

**Step 1. The centre part of the velocity is quadratically small.** After shrinking $\mathcal N$ there is $C_0$ with

$$
|\Pi^c(z)f(z)|\le C_0|f(z)|^2\qquad(z\in\mathcal N).
$$

Take $p\in N$ nearest to $z$ and $\rho=|z-p|$. Since $N$ is a $C^1$ manifold, minimality gives $z-p\perp T_pN=\ker J_p$. By (H1), continuity and compactness there is $c_3>0$ with $|J_pw|\ge c_3|w|$ for all $p\in N$ and $w\perp\ker J_p$. Taylor's formula at $p$ gives $f(z)=J_p(z-p)+r$ with $|r|\le C\rho^2$, so $|f(z)|\ge c_3\rho/2$ once $\rho$ is small. By (H2), $\Pi^c(p)$ is the projector onto $\ker J_p$ along $\operatorname{range}J_p$, hence $\Pi^c(p)J_p=0$. Since $\Pi^c(z)=\Pi^c(p)+O(\rho)$,

$$
\Pi^c(z)f(z)=\Pi^c(p)\,r+O(\rho)\cdot O(\rho)=O(\rho^2)=O(|f(z)|^2).
$$

**Step 2. Two differential inequalities.** The velocity $v(t)=\dot z(t)=f(z(t))$ is $C^1$ and satisfies the linear equation $\dot v=Df(z)v$. It tends to zero, because $f$ is uniformly continuous on $\overline{\mathcal N}$ and vanishes on $N$. If $v$ vanishes at one time the orbit is constant and there is nothing to prove, so assume $v\ne0$. For $t$ large put

$$
\sigma=v^\top S(z)v,\quad\mu=v^\top U(z)v,\quad a=|\Pi^u(z)v|^2,\quad b=|\Pi^s(z)v|^2 .
$$

The identities of Step 0 give

$$
\dot\sigma=-b+v^\top\big(DS(z)[v]\big)v,\qquad\dot\mu=a+v^\top\big(DU(z)[v]\big)v ,
$$

and the last terms are at most $C_4|v|^3$. By Step 1, $|\Pi^cv|\le C_0|v|^2\le|v|/2$ eventually, so $|v|\le2(|\Pi^sv|+|\Pi^uv|)$ and $|v|^2\le8(a+b)$. Given $\varepsilon>0$, for all large $t$ we therefore have

$$
\dot\sigma\le-b+\varepsilon(a+b),\qquad\dot\mu\ge a-\varepsilon(a+b).
$$

**Step 3. Dichotomy.** Let $\Psi=\mu-\sigma$. Then $\dot\Psi\ge(1-2\varepsilon)(a+b)>0$, and $\Psi\le\mu\le c_2a\le c_2(a+b)$. If $\Psi(t_1)>0$ at some late time, then $\Psi$ stays positive and $\dot\Psi\ge\gamma\Psi$ with $\gamma=(1-2\varepsilon)/c_2$, so $\Psi$ grows exponentially. This contradicts $\Psi\le c_2\|\Pi^u\|^2|v|^2\to0$. Hence $\Psi\le0$ on a whole tail, that is $\mu\le\sigma$ and $a\le(c_2/c_1)b$. Choosing $\varepsilon$ with $\varepsilon(1+c_2/c_1)\le1/2$,

$$
\dot\sigma\le-\tfrac12b\le-\frac{\sigma}{2c_2},\qquad
|v|^2\le8(a+b)\le8\Big(1+\frac{c_2}{c_1}\Big)\frac{\sigma}{c_1}.
$$

So $\sigma$, and with it $|v|=|\dot z|$, decays exponentially. Then $z$ has finite length, is Cauchy, and converges; the limit lies in $N$ because $\operatorname{dist}(z(t),N)\to0$. $\qquad\blacksquare$

## The hypotheses hold for every Hebbian equilibrium family

Phase space is $(W,M)\in\mathbb R^{k\times n}\times\mathrm{Sym}_k$ with $\Omega=\{M\succ0\}$, and the vector field is real-analytic there. Let $d_\mu$ be the multiplicity of the eigenvalue $\mu$ of $A$. The compact group $G=O(k)\times\prod_\mu O(d_\mu)$ acts linearly and orthogonally by $(O,R)\cdot(W,M)=(OWR^\top,OMO^\top)$, where $R$ rotates inside the eigenspaces of $A$ and so commutes with $A$. The vector field is $G$-equivariant and each equilibrium family $N_m$ (choose $m_\mu\le d_\mu$ directions in each eigenspace, $\sum m_\mu=k$) is one $G$-orbit, hence a compact embedded analytic submanifold of dimension $k(k-1)/2+\sum_\mu m_\mu(d_\mu-m_\mu)$. By equivariance it suffices to check (H1)–(H3) at the representative $W=[\Lambda,0]$, $M=\Lambda$, where the Appendix of the manuscript gives the linearization in block-triangular form:

- for each index pair $i\le j$ a $2\times2$ block with trace $-4-\tau^{-1}-(\tau^{-1}-2)r<0$ and determinant $4\tau^{-1}+2(\tau^{-1}-2)(r-2)>0$, $r=\lambda_i/\lambda_j+\lambda_j/\lambda_i\ge2$; both eigenvalues lie in the open left half-plane for $0<\tau\le1/2$;
- for each selected $i$ and unselected $j$ the real eigenvalue $2(\gamma_j/\lambda_i-1)$, which is zero exactly when $\gamma_j=\lambda_i$;
- the $k(k-1)/2$ skew coordinates, with zero diagonal block, driven only by the stable pairs.

The matrix is block triangular, so the algebraic multiplicity of $0$ is $k(k-1)/2+\#\{(i,j):\gamma_j=\lambda_i\}=\dim N_m$. Since $T_pN_m\subset\ker J_p$ always (differentiate $f=0$ along $N_m$), the kernel has exactly this dimension. That gives (H1) and (H2); (H3) is visible from the list. Check C5 of `claude_audit_checks.py` confirms this numerically at 153 equilibria across all families of eight spectra, including repeated eigenvalues: the number of eigenvalues at zero, the kernel dimension from the singular values, and $\dim N_m$ agree, and the nonzero spectrum matches the list to $10^{-13}$.

## Consequences for the manuscript

1. **Interior orbits converge.** For $0<\tau\le1/2$, a solution whose forward orbit is precompact in $\{M\succ0\}$ has, by Part I, a connected omega-limit set made of equilibria, hence inside one family $N_m$. By the lemma it converges to a single equilibrium, at an exponential rate. This is the hypothesis `InteriorConvergence` of `ClaudeHebbianEndgame.lean`.
2. **II.4.** The shadow orbit of the active block converges to one equilibrium of the $r$-output system, saddle or not, without the stable fibration.
3. **Part III.** Every interior orbit converges to a point, so an orbit approaching a non-principal family has its tail inside one small ball around a saddle point. Cover each non-principal family by countably many trapping balls, exactly as II.5 covers the boundary endpoints. The stable manifold of the whole family is not needed.

## Relation to the energy proof

`HebbianInteriorFiniteLength.md` (Codex, written in the same hour) proves the same single-point limit from the quartic energy $H_a$: a strong dissipation bound, then either the Łojasiewicz gradient inequality or an explicit correction of a slow state to an exact equilibrium. The two proofs are independent. The energy proof needs no spectral information about the linearization and is closer to what is already formalized. The proof above needs no Lyapunov function: it applies to any vector field satisfying (H1)–(H3), and it identifies the convergence rate with the slowest contracting eigenvalue, which C8 observes.

## Numerical illustration

Check C8 integrates orbits that approach saddle families (the top input columns are switched off, which is an exactly invariant condition) for $(k,n)=(2,4),(1,3),(2,5)$, with repeated eigenvalues in the last two. The measured decay rate of the speed matches the slowest contracting eigenvalue of the linearization at the limit (for example $-1.001$ against $-1.000$, and $-1.479$ against $-1.479$), and $|z(T)-z(T/2)|<10^{-10}$. The same check confirms Step 1: $|\Pi^cf|/|f|^2$ stays bounded (at most $0.04$ in the sampled cases) as the distance to the family shrinks from $10^{-2}$ to $10^{-4}$.
