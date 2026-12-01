# Interior limit sets and almost-everywhere PCA convergence for two outputs

## Statements

Let $A\in\mathbb R^{n\times n}$ be symmetric positive definite and $0<\tau\le 1/2$. On the open phase space $\mathbb R^{k\times n}\times\mathrm{Sym}^{++}_k$ consider
$$
F=M^{-1}W,\qquad
\dot W=2(FA-W),\qquad \tau\dot M=FAF^\top-M.
$$

1. **Interior theorem.** Every compact invariant, internally chain-transitive set in this phase space consists entirely of equilibria. This holds for arbitrary $1\le k\le n$, with any multiplicities in the input spectrum. In particular, every trajectory having a precompact tail in the positive-definite phase space approaches the set of equilibria.
2. **Two-output theorem.** Suppose $k=2<n$ and $\lambda_2(A)>\lambda_3(A)$ in descending order. For Lebesgue-almost every initial state, the weights converge to one equilibrium $(W_*,M_*)$ with $M_*\succ0$, and the rows of $M_*^{-1}W_*$ form an orthonormal basis of the principal two-dimensional eigenspace. This covers the entire interval $0<\tau\le1/2$.

Lebesgue measure uses all entries of $W$ and the independent entries of $M$. The additional input for the second conclusion in the open interval is the [two-output boundary-persistence proof](HebbianCollapseTwoOutputs.md). The endpoint also follows from the set-convergence theorem of [Lipshutz and Lipshutz, Theorem 1](https://arxiv.org/html/2601.13170v1), together with point convergence near the principal equilibrium family.

## 1. An exact spectral box for complete interior orbits

Put $G=WW^\top$ and $S=WAW^\top$. Differentiation gives
$$
C=G-2\tau M^2,\qquad C'+4C=4(1-2\tau)M^2 .
$$
Let $D$ be a nonempty compact invariant subset of the positive-definite phase space. Write $m_-$ and $m_+$ for the minimum and maximum eigenvalues attained by $M$ over $D$, and $\ell$ and $h$ for the smallest and largest input eigenvalues. Every orbit in $D$ is complete in both time directions. Solving the linear equation for $C$ from the infinite past gives
$$
G(t)=2\tau M(t)^2+(1-2\tau)\int_0^\infty 4 e^{-4s}M(t-s)^2\,ds .
$$
Boundedness on the entire orbit eliminates the homogeneous term. The integral lies between $m_-^2 I$ and $m_+^2 I$.

At a state attaining $m_-$ choose a unit eigenvector $v$ of that matrix with eigenvalue $m_-$. The fixed-vector function $v^\top M(t)v$ attains a minimum along the complete orbit there, so $v^\top\dot M v=0$. In this direction the formula for $G$ gives $v^\top Gv\ge m_-^2$. As $S\succeq\ell G$, the recurrent equation gives
$$
m_-=\frac{v^\top Sv}{m_-^2}\ge\ell .
$$
At a state attaining $m_+$ the corresponding maximum argument gives $v^\top Gv\le m_+^2$ and $m_+=v^\top Sv/m_+^2\le h$. Substitution back into the integral proves the uniform bounds
$$
\ell I\preceq M\preceq h I,\qquad \ell^2 I\preceq G\preceq h^2 I\qquad\text{on }D.
$$
In particular $W$ has full row rank on $D$. The same argument applies to an isolated subsystem on the closure of any of its precompact complete orbits.

## 2. Remove the smallest input eigenvalue

Let $E$ be the eigenspace of $A$ with smallest eigenvalue $\ell$, $\Pi$ its orthogonal projection, and $B=W\Pi$, viewed as a map from input to output. Then on $D$
$$
\dot B=2(\ell M^{-1}-I)B,\qquad
V=\|B\|_F^2,\qquad
\dot V=4\operatorname{tr}\big[B^\top(\ell M^{-1}-I)B\big]\le0.
$$
We characterize equality, including states where $B=0$. If $\dot V=0$, positivity of $I-\ell M^{-1}$ implies that $U=\operatorname{im}B$ lies in $\ker(M-\ell I)$. For each $v\in U$, the fixed-vector function $v^\top(M(t)-\ell I)v$ is nonnegative along the entire orbit and vanishes at the state in question. Its derivative vanishes there. Testing the recurrent equation yields
$$
v^\top S v=\ell^3\|v\|^2 .
$$
The bounds $S\succeq\ell G\succeq\ell^3 I$ force $Gv=\ell^2v$ and $(W^\top v)^\top(A-\ell I)(W^\top v)=0$. Thus $W^\top v\in E$ and
$$
BB^\top v=W\Pi W^\top v=Gv=\ell^2v .
$$
On $U^\perp$, $BB^\top$ vanishes by definition of $U$. Hence $BB^\top=\ell^2 P_U$, where $P_U$ is the orthogonal projection onto $U$, and $V=\ell^2\dim U$. The equality set has only finitely many $V$-values even though the spaces $U$ may vary.

At such a state the fixed orthogonal splittings $U\oplus U^\perp$ and $E\oplus E^\perp$ give
$$
W=\begin{pmatrix}B_0&0\\0&W_c\end{pmatrix},\qquad
M=\begin{pmatrix}\ell I_U&0\\0&M_c\end{pmatrix},\qquad
B_0B_0^\top=\ell^2 I_U .
$$
Indeed $W(E)\subset U$ and $W^\top(U)\subset E$. Direct substitution in the ODE shows that $B_0$ and $\ell I_U$ are constant solutions and that the remaining blocks solve the same ODE for $A|_{E^\perp}$. Uniqueness gives this decomposition on the entire orbit, including backward time on $D$. For $U=0$, this conclusion simply states that the absent input columns stay zero. Thus the equality set is a compact invariant subset of $D$.

## 3. The induction on an internally chain-transitive set

Now take $D=K$, a compact invariant internally chain-transitive set. Internal chain transitivity means that any two points can be joined within $K$ by successively following orbit segments for any prescribed minimum time and making arbitrarily small jumps. We use the following Lyapunov principle. If a continuous function on a compact flow space is constant along trajectories in a compact invariant subset and strictly decreases off that subset, and its values on the subset have empty interior in $\mathbb R$, then every internally chain-transitive set lies in the subset. In the present argument its values there form a finite set. This is [Benaïm, *Dynamics of stochastic approximation algorithms*, Proposition 6.4](https://www.numdam.org/item/SPS_1999__33__1_0.pdf#page=28). If the equality set were empty on $K$, compactness and strict negativity of the derivative would already contradict boundedness of $V$ on a complete orbit.

Apply the principle to $V$ on $K$. Section 2 shows that every point of $K$ has the fixed-block decomposition for the first eigenspace. The blocks may differ between points of $K$; each is fixed in time on its own complete orbit.

Order the distinct input eigenvalues $\lambda_1<\cdots<\lambda_d$, with projections $\Pi_j$. Suppose that the first $j-1$ eigenspaces have been removed in the preceding sense for every point of $K$. The single function
$$
V_j(W,M)=\|W\Pi_j\|_F^2
$$
is smooth on the original phase space. Fix any point of $K$. Along its complete orbit restrict to the remaining output complement, which is constant along that orbit, and to the fixed input complement of the first $j-1$ eigenspaces. The reduced orbit has compact closure in its positive-definite phase space. Indeed its blocks are fixed orthogonal restrictions of states in $K$, which is bounded with a uniform positive lower bound on $M$. Its closure is invariant by completeness, compactness, and continuous dependence. If the remaining output dimension is positive, Section 1 applied to this closure gives $M_c\succeq\lambda_j I$ and $W_cW_c^\top\succeq\lambda_j^2 I$. Applying Section 2 *on this orbit* gives
$$
\dot V_j\le0,\qquad
\dot V_j=0\ \Longrightarrow\ 
V_j=\lambda_j^2 r,\quad 0\le r\le k,
$$
and equality fixes the next block on the entire orbit. If the output complement is zero then $V_j$ is already zero. Thus, over all of $K$, the equality set of this same function is closed, invariant, and has finitely many values. Applying the principle on $K$ again makes the next block constant on every orbit. No chain-transitivity assumption on a reduced orbit or on a fixed choice of output spaces enters the induction.

After the final input is removed, any residual output with zero input would solve $\tau\dot M_c=-M_c$. A nonzero positive-definite block of that kind cannot remain bounded for all negative times. Thus all output blocks have been accounted for, and every orbit in $K$ is constant. This proves the interior theorem. A trajectory with a precompact tail has a compact invariant internally chain-transitive omega-limit set by the standard limit-set property of flows (also [Benaïm, Theorem 5.7](https://www.numdam.org/item/SPS_1999__33__1_0.pdf)); its distance to that set tends to zero.

## 4. Which equilibrium is selected

At an interior equilibrium $FA=MF$ and $FAF^\top=M$. Thus $FF^\top=I$, and $\operatorname{row}(F)$ is $A$-invariant. Conversely, for any orthonormal row frame of an invariant $k$-space, setting $M=FAF^\top$, $W=MF$ gives an equilibrium. If the distinct input eigenvalues have multiplicities $d_j$, the choices $m_j$ of how many directions are selected from each eigenspace yield finitely many compact disjoint equilibrium families. Each family is a smooth orbit of the compact group $O(k)\times\prod_j O(d_j)$ acting by output rotations and input rotations inside the eigenspaces. A connected omega-limit set consisting of equilibria lies within one such family.

Here are the stability and measure facts needed to select the principal family. At a representative with selected diagonal eigenvalue matrix $\Lambda$ and unselected matrix $\Gamma$, the $W,M$ coordinates are $[\Lambda,0],\Lambda$. The [transverse calculation](HebbianPointLimit.md) gives stable $2\times2$ blocks built from symmetric perturbations of the weights. Their traces are $-4-\tau^{-1}-(\tau^{-1}-2)r<0$ and determinants are $4/\tau+2(\tau^{-1}-2)(r-2)>0$, where $r=\lambda_i/\lambda_j+\lambda_j/\lambda_i\ge2$ for two selected eigenvalues. This calculation allows any choice of selected directions. The perturbations $Z$ toward unselected inputs satisfy $Z'_{ij}=2(\Gamma_{jj}/\Lambda_{ii}-1)Z_{ij}$. Equal-eigenvalue entries of $Z$ are tangent to rotations within the same input eigenspace. The other zero modes rotate the output frame. They are semisimple: the skew frame coordinates are driven only by the stable symmetric modes, and the $Z$ block is diagonal and uncoupled. These zero modes exhaust the tangent space, of dimension $k(k-1)/2+\sum_j m_j(d_j-m_j)$. Orthogonal symmetry gives the same splitting at every point of the family.

The families are therefore compact normally hyperbolic manifolds of equilibria. For a nonprincipal family some unselected eigenvalue exceeds a selected eigenvalue, so its unstable dimension is positive. The local stable manifold of **the whole family** has positive codimension and contains all points whose subsequent time-one iterates stay in a sufficiently small tube. Consequently the basin of trajectories approaching that family is contained in a countable union of finite-time inverse images of a null manifold. Those preimages are null since each finite-time map is a smooth local diffeomorphism on its domain. This reasoning takes a finite union over equilibrium families and allows uncountably many individual equilibria. The stable-manifold result and tube characterization are [Hasselblatt and Pesin, Theorems 4.2 and 4.3(3)](https://doi.org/10.1016/S1874-575X(06)80026-3), following [Hirsch, Pugh and Shub](https://doi.org/10.1007/BFb0092042). One may work in a compact neighborhood of each family using a cutoff for the vector field.

For $k=2$, $0<\tau<1/2$, the [persistence theorem](HebbianCollapseTwoOutputs.md) gives bounded weights and $\liminf\lambda_{\min}(M(t))\ge2\tau\lambda_{\min}(A)>0$ for almost every initial state. By Sections 1–3 its omega-limit set consists of equilibria. After excluding the null basins just described, the trajectory approaches the principal family. The [point-limit theorem](HebbianPointLimit.md) then gives exponential convergence to a single pair of weights. At $\tau=1/2$ the published set-convergence theorem supplies the same hypothesis directly. This proves the two-output theorem.

**Verification scope.** The complete argument here is a written mathematical proof. The companion [matrix-identity file](HebbianCone.lean) and [bounds and transverse-block file](HebbianGlobalBounds.lean) supply Lean lemmas used in parts of this analysis. The chain-transitive induction, two-output boundary proof, and full two-output conclusion have no complete Lean certificate in these files. For $k>2$ the interior theorem still requires control of possible boundary collapse before an almost-everywhere global conclusion follows.
