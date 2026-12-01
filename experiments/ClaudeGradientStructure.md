# The strict-range flow is a gradient flow of the quartic energy

**Claude · 2026-12-01.** Paper proof plus numerical check C10 of `claude_audit_checks.py`. The abstract linear-algebra step is kernel-checked in `ClaudeFormEigenbasis.lean`. The matrix identities below are not formalized.

## Statement

Fix $0<\tau<1/2$ and a state $z=(W,M)$ with $M\succ0$. Tangent vectors are pairs $h=(P,Q)$ with $P\in\mathbb R^{k\times n}$ and $Q\in\mathrm{Sym}_k$. Put

$$
\mathcal D_z(P,Q)=\tfrac14\big[2\tau(QM+MQ)-(PW^\top+WP^\top)\big]\in\mathrm{Sym}_k ,
$$

$$
B_z(h_1,h_2)=\tfrac12\operatorname{tr}(M^2P_1P_2^\top)+\tfrac\tau2\operatorname{tr}(MQ_1MQ_2)+\frac{2}{1-2\tau}\operatorname{tr}\big(\mathcal D_z(h_1)\,\mathcal D_z(h_2)\big).
$$

$B_z$ is a symmetric bilinear form, and it is positive definite because $B_z(h,h)\ge\tfrac12\|MP\|_F^2+\tfrac\tau2\|M^{1/2}QM^{1/2}\|_F^2$.

**Theorem.** Let $f(z)=(\dot W,\dot M)$ be the Hebbian vector field and $\mathcal V_\tau$ the quartic energy. For every tangent vector $h$,

$$
D\mathcal V_\tau(z)[h]=B_z\big(f(z),h\big).
$$

So $f=\operatorname{grad}_B\mathcal V_\tau$: the flow is the gradient flow of $\mathcal V_\tau$ for the Riemannian metric $B$ on $\{M\succ0\}$. Taking $h=f(z)$ recovers the dissipation identity $\dot{\mathcal V}_\tau=B_z(f,f)$.

**Corollary 1 (self-adjoint Jacobian).** At an equilibrium $p$ with $M\succ0$, the Jacobian $J=Df(p)$ satisfies

$$
B_p(Jk,h)=D^2\mathcal V_\tau(p)[k,h]=B_p(k,Jh)\qquad\text{for all }k,h .
$$

Hence $J$ has a $B_p$-orthonormal basis of eigenvectors, all its eigenvalues are real, the eigenvalue $0$ is semisimple, and the number of positive eigenvalues of $J$ equals the number of positive directions of the Hessian of $\mathcal V_\tau$ at $p$.

**Corollary 2 (equilibrium values).** On the family that selects eigenvalues $\lambda_{i_1},\dots,\lambda_{i_k}$ of $A$, $\mathcal V_\tau=\tfrac18\sum_j\lambda_{i_j}^4$. The principal family is where this is largest, and it is the only family at which the Hessian has no positive direction.

## Proof

Write $E=M^{-1}WA-W$, $R=M^{-1}SM^{-1}-M$ with $S=WAW^\top$, and $D=WW^\top-M^2$. Then $f(z)=(P,Q)$ with $P=2E$ and $Q=R/\tau$.

*Step 1, the gradient.* Differentiating the polynomial $\mathcal V_\tau$ in the direction $(\delta W,\delta M)$ and using $WA=ME+MW$ and $S=MRM+M^3$ gives

$$
\nabla_W\mathcal V_\tau=\tfrac12M^2P-\frac{1}{1-2\tau}DW,\qquad
\nabla_M\mathcal V_\tau=\tfrac\tau2MQM+\frac{\tau}{1-2\tau}(MD+DM).
$$

*Step 2, the defect is linear in the velocity.* $PW^\top+WP^\top=2(M^{-1}S+SM^{-1})-4WW^\top$ and $2\tau(QM+MQ)=2(M^{-1}S+SM^{-1})-4M^2$, so $\mathcal D_z(f(z))=D$.

*Step 3.* For $h=(\delta W,\delta M)$, since $D$ is symmetric,

$$
\operatorname{tr}\big(D\,\mathcal D_z(h)\big)=\tfrac\tau2\operatorname{tr}\big(\delta M(MD+DM)\big)-\tfrac12\operatorname{tr}(\delta W^\top DW).
$$

Multiplying by $2/(1-2\tau)$ gives exactly the $D$-terms of $\langle\nabla\mathcal V_\tau,h\rangle$ from Step 1. The remaining two terms of $B_z(f,h)$ are $\tfrac12\operatorname{tr}(M^2P\,\delta W^\top)$ and $\tfrac\tau2\operatorname{tr}(MQM\,\delta M)$, the other two terms of Step 1. $\qquad\blacksquare$

*Corollary 1.* Differentiate the identity of the Theorem at $p$ in the direction $k$. On the right, $z\mapsto B_z(\cdot,h)$ is smooth and $f(p)=0$, so only $B_p(Jk,h)$ survives. On the left one gets $D^2\mathcal V_\tau(p)[k,h]$, which is symmetric in $(k,h)$. A map that is self-adjoint for a positive definite form is diagonalizable with real eigenvalues, and $B_pJ$ is the Hessian. $\qquad\blacksquare$

## What this changes

1. **Lemma 4.3 of `HebbianCollapseGeneralK.md` and the Appendix of the manuscript.** For $0<\tau<1/2$, real spectrum and semisimplicity of the zero eigenvalue hold at every equilibrium for a structural reason, with no block computation. What still needs the explicit computation is the count: the kernel has exactly the dimension of the family, and a non-principal equilibrium has a positive eigenvalue.
2. **Saddle basins in Lean (superseded at 15:00).** `HebbianUnstableNull.trapped_ball_null` now proves a null trapped set from a single positive real eigenvalue, with no eigenbasis, and `HebbianSaddleAvoidance.saddle_avoidance` is complete. The route below is therefore not needed for the formal proof; it is kept because it explains why the spectrum is real. `HebbianDiagonalSaddle.local_trap_of_real_eigenbasis` asks for a basis $(b_i)$ of the state space with $J(b_i)=r_ib_i$ and some $r_i>0$. `ClaudeFormEigenbasis.exists_real_eigenbasis_with_pos` produces exactly that from three inputs: a symmetric positive definite bilinear form $B$, the identity $B(Jx,y)=B(x,Jy)$, and one eigenvector with positive eigenvalue. The last is `HebbianNonprincipalSaddle.nonprincipal_packed_jacobian`. So for $0<\tau<1/2$ the explicit eigenbasis of the full Jacobian can be replaced by the self-adjointness of $J$ for $B_p$.
3. **What would remain to formalize on this route.** (a) $B_p$ as a bilinear map on the official coordinates, with symmetry and positivity (positivity only uses $M\succ0$). (b) $B_p(Jk,h)=B_p(k,Jh)$. Either differentiate the identity of the Theorem, which needs the Fréchet derivative of the polynomial $\mathcal V_\tau$ in an arbitrary direction and symmetry of its second derivative, or verify the identity algebraically from the equilibrium relations $FA=MF$, $FF^\top=I$, $WW^\top=M^2$.
4. **The endpoint.** At $\tau=1/2$ the energy is not defined and this argument gives nothing. There the linearization is simpler for a different reason: the coupling coefficient $\tau^{-1}-2$ vanishes, so the skew coordinates decouple and every $2\times2$ block is triangular with eigenvalues $-4$ and $-2$.
5. **Other consequences.** $\nabla\mathcal V_\tau=0$ exactly at equilibria; $\|\nabla\mathcal V_\tau\|\le C\|f\|$ on compact subsets of $\{M\succ0\}$, which is estimate (1) of `HebbianInteriorFiniteLength.md`; and the Łojasiewicz argument there is the standard one for a gradient flow of a polynomial.

## Numerical check

C10 builds the matrix $G$ of $B_z$ in the official coordinates (upper-triangular entries of $M$).

- At 60 random states: $\nabla\mathcal V_\tau=Gf$ to relative error $10^{-9}$; $G$ is symmetric to $10^{-12}$ and positive definite.
- At 87 equilibria (all families of four spectra, $\tau\in\{0.08,0.25,0.45\}$, repeated eigenvalues included): $GJ$ is symmetric to $9\times10^{-16}$, the spectrum of $J$ is real to $3\times10^{-15}$, and the number of positive eigenvalues of $J$ equals the number of positive eigenvalues of $GJ$.

## Lean

`ClaudeFormEigenbasis.lean` imports only Mathlib and compiles with `-DautoImplicit=false -DwarningAsError=true`; axioms `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Content |
|---|---|
| `exists_real_eigenbasis` | a linear map on a finite-dimensional real space that is self-adjoint for a symmetric positive definite bilinear form has a basis of eigenvectors |
| `exists_pos_eigenvalue` | if a map is diagonal in a basis and has an eigenvector with positive eigenvalue, some diagonal entry is positive |
| `exists_real_eigenbasis_with_pos` | both together, in the shape `local_trap_of_real_eigenbasis` consumes |

The space needs no norm or inner product of its own, so the lemma applies to the official coordinate product with its sup norm.
