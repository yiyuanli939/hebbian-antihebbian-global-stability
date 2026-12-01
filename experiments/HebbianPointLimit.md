# From a principal-subspace equilibrium set to a single equilibrium

## Proposition

Let $A$ be a real symmetric positive definite $n\times n$ matrix. Order its eigenvalues so that
$\lambda_1\ge\cdots\ge\lambda_k>\lambda_{k+1}\ge\cdots\ge\lambda_n>0$, with $1\le k<n$. For $0<\tau\le 1/2$, consider a forward solution with $M=M^\top\succ0$ of

$$
F=M^{-1}W,\qquad
\dot W=2(FA-W),\qquad
\dot M=\tau^{-1}(FAF^\top-M).
$$

Write $E_0$ for the equilibria at which the rows of $F$ are orthonormal and span the principal $k$-dimensional eigenspace of $A$. If the distance from $(W(t),M(t))$ to $E_0$ tends to zero, then there is a single $(W_*,M_*)\in E_0$ and there are $C,c>0$ such that for all sufficiently large $t$,

$$
\|W(t)-W_*\|_F+\|M(t)-M_*\|_F\le C e^{-ct}.
$$

In particular, for $\tau=1/2$ the published almost-everywhere set-convergence result supplies the hypothesis. For $0<\tau<1/2$, proving that almost every trajectory approaches $E_0$ remains the global problem. This note gives a finite-dimensional mathematical proof of the conditional proposition. The reference for the endpoint hypothesis is [Lipshutz and Lipshutz, Theorem 1](https://arxiv.org/html/2601.13170v1).

## Principal equilibria and symmetry

Choose an orthonormal eigenbasis of $A$, and write $A=\operatorname{diag}(\Lambda,\Gamma)$, where $\Lambda$ contains the top $k$ eigenvalues. At a principal equilibrium, the row-space and orthonormality conditions give $F=[R,0]$ with $R\in O(k)$. The equilibrium equations give $M=FAF^\top$ and $W=MF$. Conversely, every such $R$ gives an equilibrium. Thus

$$
E_0=\{([R\Lambda,0], R\Lambda R^\top):R\in O(k)\}.
$$

The ODE commutes with $(W,M)\mapsto (RW,RMR^\top)$. The principal equilibrium set is compact, and it suffices to compute the derivative of the vector field at the representative $([\Lambda,0],\Lambda)$.

## Linearization transverse to the equilibrium set

Write $\delta W=[X,Z]$ and $\delta M=Y=Y^\top$. Then $\delta F=[B,\Lambda^{-1} Z]$, where $B=\Lambda^{-1}(X-Y)$. Introduce

$$
S=B+B^\top,\qquad K=Y-B\Lambda-\Lambda B^\top,\qquad
a=\tau^{-1}-2\ge0.
$$

The derivative of the original vector field gives

$$
X'=2(B\Lambda-X),\qquad
Y'=-K/\tau,\qquad
Z'=2(\Lambda^{-1}Z\Gamma-Z).
$$

Substituting $X=Y+\Lambda B$ and $Y=K+B\Lambda+\Lambda B^\top$ yields $X'=-2K-2\Lambda S$. Therefore

$$
\begin{aligned}
B'&=-2S+a\Lambda^{-1}K,\\
S'&=-4S+a(\Lambda^{-1}K+K\Lambda^{-1}),\\
K'&=-K/\tau+2(S\Lambda+\Lambda S)
       -a(\Lambda^{-1}K\Lambda+\Lambda K\Lambda^{-1}).
\end{aligned}
$$

For each $i\le j\le k$ the pair $(S_{ij},K_{ij})$ evolves under the matrix

$$
L_{ij}=
\begin{pmatrix}
-4 & a(\lambda_i^{-1}+\lambda_j^{-1})\\
2(\lambda_i+\lambda_j) & -\tau^{-1}-a r_{ij}
\end{pmatrix},
\qquad r_{ij}=\lambda_i/\lambda_j+\lambda_j/\lambda_i\ge2.
$$

Its trace is negative. Since $(\lambda_i+\lambda_j)(\lambda_i^{-1}+\lambda_j^{-1})=2+r_{ij}$, its determinant is $4/\tau+2a(r_{ij}-2)>0$. Both eigenvalues have strictly negative real parts, including when $\lambda_i=\lambda_j$. Each $Z_{ij}$ has exponent $2(\Gamma_{jj}/\lambda_i-1)<0$ by the gap across $k$.

The variables $(S,K,Z)$ give coordinates on the tangent space modulo the tangent space of $E_0$. Indeed, they may be assigned arbitrarily with $S,K$ symmetric, by choosing $B=S/2$, $Y=K+B\Lambda+\Lambda B^\top$, and $X=Y+\Lambda B$. Their common kernel consists of $B^\top=-B$, $Y=B\Lambda-\Lambda B$, $X=B\Lambda$, $Z=0$. These are exactly the derivatives of the displayed orbit for $R(t)=\exp(tB)$. The induced linearization on the quotient therefore has strictly negative spectral abscissa.

## Nonlinear convergence and the limiting basis

Write $W=[W_1,W_2]$. Near $E_0$, $H=W_1\Lambda^{-1}$ is invertible, so its polar factorization $H=RP$, $R\in O(k)$, $P\succ0$, is smooth. Use $R$ and the following transverse variables as coordinates

$$
y=(P-I,\ R^\top W_2,\ R^\top MR-\Lambda).
$$

These coordinates have the smooth inverse $W_1=RP\Lambda$, $W_2=R y_2$, $M=R(\Lambda+y_3)R^\top$. Left multiplication by an orthogonal matrix acts only on $R$. Equivariance therefore puts the equations in the form $y'=g(y)$, $R'=R\Omega(y)$, with $g(0)=0$, $\Omega(0)=0$, and $\Omega(y)$ skew-symmetric. The derivative of the coordinate map to $y$ induces an isomorphism on the quotient computed above, so $L=Dg(0)$ has all eigenvalues strictly in the left half-plane.

Use real Euclidean coordinates for $y$. The matrix $J=\int_0^\infty e^{sL^\top}e^{sL}\,ds$ is positive definite and satisfies $L^\top J+JL=-I$. Since $g(y)=Ly+o(\|y\|)$, the derivative of $V(y)=y^\top J y$ is at most $-\|y\|^2/2$ in a sufficiently small neighborhood of zero. Sufficiently small sublevel sets of $V$ are consequently forward invariant and $y$ decays exponentially there.

By compactness of $E_0$, convergence in distance to $E_0$ ensures that eventually these coordinates are defined with $y$ arbitrarily small. Smoothness and $\Omega(0)=0$ now give $\|R'(t)\|_F\le C_1\|y(t)\|\le C_2 e^{-ct}$. Integration shows that $R(t)$ has a limit $R_*\in O(k)$ with exponentially decaying error. Substitution in the inverse coordinates gives the claimed point limit $([R_*\Lambda,0],R_*\Lambda R_*^\top)$.
