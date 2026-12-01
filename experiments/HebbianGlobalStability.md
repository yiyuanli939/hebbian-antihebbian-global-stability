# Global convergence of the Hebbian/anti-Hebbian principal-subspace flow

**Research manuscript · December 1, 2026.** This is a mathematical proof manuscript for the conjecture in Section 7 of D. Lipshutz and R. J. Lipshutz, *Global stability of a Hebbian/anti-Hebbian network for principal subspace learning*. The original conjecture is now formally proved. The pinned upstream checker accepted the [single-file Lean proof](../open-math-agents/proofs/aist-hebbian-antihebbian-global-stability.lean) on December 1, 2026. The certified proof uses a shorter fixed-initial-feedback volume argument for persistence. This manuscript retains the earlier moving-frame argument. [Verification receipt](HebbianOfficialAcceptance.json) and [short persistence proof](HebbianConditionalVolume.md). [Original paper](https://arxiv.org/html/2601.13170v1)

**Theorem.** Let \(1\le k<n\), and let \(A\) be real symmetric positive definite with descending eigenvalues satisfying \(\lambda_k>\lambda_{k+1}\). Fix \(0<\tau\le1/2\). For Lebesgue-almost every \(W_0\in\mathbb R^{k\times n}\), \(M_0\in\mathrm{Sym}^{++}_k\), the solution of
\[
 F=M^{-1}W,\qquad \dot W=2(FA-W),\qquad \tau\dot M=FAF^\top-M
\]
converges to a single equilibrium \((W_*,M_*)\), with \(M_*\succ0\). The rows of \(M_*^{-1}W_*\) are an orthonormal basis of the principal \(k\)-dimensional subspace of \(A\). The null set may depend on \(A,k,n,\tau\). All multiplicities consistent with the outer eigengap are allowed. Lebesgue measure uses independent entries of the symmetric matrix. For global existence in the positive-definite domain we use the original paper’s Appendix A, Theorem 3. Section II.6 derives endpoint persistence directly from the flow.

**Proof structure.** On compact interior limit sets, the squared response to the smallest input eigenvalue decreases. Its stationary values are indexed by integer ranks. Where it is stationary, the corresponding input and output blocks separate permanently. Iteration through the spectrum forces the limit set to consist of equilibria. For $0<\tau<1/2$, a trajectory approaching a singular feedback matrix splits into surviving and disappearing rows. A signed quadratic form shows that the disappearing rows decay superexponentially and their feedback eigenvalues have the same time scale. In a smooth extension each boundary limit has expanding directions. The center-stable theorem and integration over choices of spectral frames give a zero-measure basin in the original coordinates. At $\tau=1/2$, weighting the full space of scaled weights by the determinant of the scaled feedback matrix gives a divergence estimate. A bounded scaled eigenvalue forces exponential Jacobian growth, whereas the images of compact sets have polynomial weighted volume. Finally, the nonprincipal equilibrium families have stable sets of positive codimension, and convergence to a family implies convergence to one point by its stable foliation.

## Part I. Interior limit sets

### I.1. An exact spectral box for complete interior orbits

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

### I.2. Remove the smallest input eigenvalue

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

### I.3. The induction on an internally chain-transitive set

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

## Part II. The basin of the singular boundary

Sections II.1–II.5 treat $0<\tau<1/2$. Section II.6 treats $\tau=1/2$.

### II.1. The spectral splitting

Solutions exist globally in the positive-definite domain. We use three estimates, recalled here to specify their hypotheses. Let \(h=\lambda_{\max}(A)\) and \(H=\operatorname{tr}(WW^\top-2\tau M^2+2\tau M^3/(3h))\). From \((\operatorname{tr}(WW^\top-2\tau M^2))'=-4\operatorname{tr}(WW^\top)+4\operatorname{tr}M^2\), \(\tau(\operatorname{tr}M^3)'/3=\operatorname{tr}(WAW^\top)-\operatorname{tr}M^3\), and \(A\preceq hI\), we get
\[
H'+2H\le(4-4\tau)\operatorname{tr}M^2-(2-4\tau/3)\operatorname{tr}M^3/h .
\]
The right side is a sum of bounded-above scalar cubics in the positive eigenvalues of \(M\). Integration bounds \(H\) above. Each polynomial \(-2\tau x^2+2\tau x^3/(3h)\) is bounded below for \(x\ge0\) and tends to infinity with \(x\). Hence \(W\) and \(M\) are bounded. Also
\[
C=WW^\top-2\tau M^2,\qquad
C'+4C=4(1-2\tau)M^2,\qquad
M(t+h)\succeq e^{-h/\tau}M(t)\quad(h\ge0).
\]
In particular \(C(t)\succeq-Ke^{-4t}I\), \(K=\max(0,-\lambda_{\min}C(0))\).

For each ordered eigenvalue \(u\) of \(M\) and \(\ell=\lambda_{\min}(A)\), testing the recurrent equation on unit eigenvectors gives \(\tau u'\ge\ell(2\tau-Ke^{-4t}/u^2)-u\) almost everywhere. The inequality holds for the compression of \(\tau\dot M\) to the entire eigenspace as a quadratic form, so multiplicities cause no ambiguity for one-sided derivatives. For \(K>0\), late contact with \(b(t)=\sqrt{K/\tau}\,e^{-2t}\) has positive right derivative of \(u-b\). Once at least \(b\) on that tail, \(u\) stays above \(b\); integration gives \(\liminf u\ge\tau\ell\) and the original inequality then improves this to \(2\tau\ell\). Otherwise \(u=O(e^{-2t})\). When \(K=0\), integrating gives the positive lower bound directly.

It suffices to exclude a mixed asymptotic rank \(0<r<k\) up to a null set. Indeed, if \(W_0\ne0\), at least one input eigencolumn \(w\) is nonzero for all finite time, and \((\log\|w\|)'\ge2(\lambda/\lambda_{\max}(M)-1)\) for its eigenvalue \(\lambda>0\). Complete collapse would contradict boundedness of \(W\). The set \(W_0=0\) is null. Fix a trajectory with \(r\) large and \(q=k-r\) small eigenvalues. Eventually the large ones are uniformly positive and all the small ones are \(O(e^{-2t})\). All subsequent constants may depend on this trajectory.

Let \(P_r(t),P_q(t)\) be the corresponding orthoprojectors. For \(0\le h\le1\), any unit \(v\in\operatorname{im}P_q(t+h)\) has
\[
c\|P_r(t)v\|^2\le v^\top M(t)v
\le e^{h/\tau}v^\top M(t+h)v=O(e^{-2t}).
\]
Equal-dimensional orthoprojectors have gap equal to the largest sine of their principal angles. Thus \(\|P_r(t+h)-P_r(t)\|=O(e^{-t})\), uniformly on unit time windows.

### II.2. Parallel frames, with no assumptions on small eigenvalue ratios

Use continuous orthonormal frames in the two spectral subspaces. Transport them in parallel by requiring the diagonal blocks of \(Q^\top\dot Q\) to vanish, where \(Q\in O(k)\) contains both frames. This is possible on the whole separated tail since its projectors are smooth. Write
\[
Q^\top M Q=\operatorname{diag}(B,D),\qquad
Q^\top W=\binom X Y,\qquad f=D^{-1}Y,\qquad
Q^\top\dot Q=\begin{pmatrix}0&-U\\ U^\top&0\end{pmatrix}.
\]
Here \(B\) is \(r\times r\), uniformly positive definite, and \(D\) is \(q\times q\), positive definite with \(\|D\|=O(e^{-2t})\). The exact equations are
\[
\begin{aligned}
 BU-UD&=B^{-1}XA f^\top/\tau,\\
 \dot X&=2B^{-1}XA-2X+UY,&
 \dot Y&=2fA-2Y-U^\top X,\\
 \tau\dot B&=B^{-1}XAX^\top B^{-1}-B,&
 \tau\dot D&=fAf^\top-D.
\end{aligned}
\]
The Sylvester inverse is uniformly bounded. More precisely, taking transposes and expanding on a sufficiently late tail gives the uniformly geometrically convergent coefficient series
\[
U^\top=\frac1\tau\sum_{j\ge0}D^j f A X^\top B^{-j-2}.
\]
Indeed \(\|D\|\|B^{-1}\|<1/2\) eventually. For \(j\ge1\), \(D^j f=D^{j-1}Y\). Isolating \(j=0\) therefore gives the important estimate
\[
\dot Y=D^{-1}Y L+R,\quad
L=2A-AX^\top B^{-2}X/\tau,\qquad \|R\|_F\le C\|Y\|_F.
\]
The constant requires no uniform bound on \(\|D\|\|D^{-1}\|\).

The trace of the \(D\) equation gives
\[
\int_t^\infty\|f(s)\|_F^2ds\le
\ell^{-1}\left[-\tau\operatorname{tr}D(t)+\int_t^\infty\operatorname{tr}D(s)\,ds\right]
\le C e^{-2t}.
\]
Consequently \(\int_t^\infty\|f\|_F=O(e^{-t})\) by summing Cauchy–Schwarz on consecutive unit intervals; \(\int_t^\infty\|U\|_F=O(e^{-t})\) as well. Hence \(Q\) converges. Since \(Y=Df\), the additive forcing \(UY\) in the active equation has tail \(L^1\)-norm \(O(e^{-4t})\). At this stage it need not be bounded pointwise.

### II.3. A uniformly separated input spectrum for the disappearing rows

The upper-left compression of \(C\) equals \(XX^\top-2\tau B^2\). For a unit vector in the large spectral subspace at time \(t\), its projection to that subspace at each \(s\in[t-1,t]\) has norm \(1-o(1)\) by Step 1. Thus its quadratic form on \(M(s)^2\) is bounded below by a common positive number throughout this interval. Integrating the equation for \(C\), retaining this last unit interval and its exponentially decaying initial term, yields
\[
XX^\top-2\tau B^2\succeq c_0 I,\qquad
B^{-1}XX^\top B^{-1}\succeq(2\tau+c_1)I
\]
on the late tail. This is where strict \(\tau<1/2\) enters.

Put \(Z=YA^{1/2}\) and
\[
S=A^{-1/2}LA^{1/2}
 =A^{1/2}(2I-X^\top B^{-2}X/\tau)A^{1/2}.
\]
Then \(\dot Z=D^{-1}ZS+R_1,\quad\|R_1\|_F\le C\|Z\|_F\). The nonzero eigenvalues of \(X^\top B^{-2}X\) are the \(r\) eigenvalues of \(B^{-1}XX^\top B^{-1}\). The symmetric \(S\) therefore has \(r\) negative and \(n-r\) positive eigenvalues, all uniformly separated from zero. Congruence preserves inertia; the uniform separation follows by bounding the norm of the inverse. The norm of \(S\) is also uniformly bounded.

It is useful to choose spaces of positive and negative directions with bounded velocities. The \(B\) equation has bounded right side. The \(X\) equation is a bounded field plus a forcing with vanishing tail \(L^1\)-norm. Hence \(\|S(t+v)-S(t)\|\le C v+o(1)\) uniformly for \(0\le v\le1\). Take the moving average \(S_0(t)=h^{-1}\int_t^{t+h}S(v)\,dv\) with a sufficiently small **fixed** \(h>0\). On a late tail \(S_0\) is uniformly close to \(S\), has the same uniform spectral gap, and has bounded derivative. Its positive and negative orthoprojectors \(P_+(t),P_-(t)\) have bounded derivatives, for example by the resolvent contour formula. For \(\kappa=1/2,1\), set \(J_\kappa=P_+-\kappa P_-\). Choosing the accuracy above small compared to the gap gives
\[
S J_\kappa+J_\kappa S\succeq c_2 I
\]
for both values of \(\kappa\). This follows first for \(S_0\), which commutes with \(J_\kappa\), then by comparison in operator norm.

For \(V_\kappa=\operatorname{tr}(ZJ_\kappa Z^\top)\), differentiation and cyclicity of trace give
\[
\dot V_\kappa\ge
c_2\operatorname{tr}(D^{-1}ZZ^\top)-C\|Z\|_F^2
\ge c_3\|Z\|_F^2/\|D\|
\]
eventually. The leading trace contains \(Z(SJ_\kappa+J_\kappa S)Z^\top\); positivity survives arbitrary condition numbers of the left weight \(D^{-1}\).

If \(Z\) vanishes at one time it stays zero by the homogeneous linear equation along the given coefficient path. Otherwise \(V_{1/2}\) must be negative on the entire late tail. If positive, it grows at least as fast as \(\dot V_{1/2}\ge(c_3/\|D\|)V_{1/2}\), contradicting boundedness of \(Z\). Equality at one time gives a strict upward crossing. Now \(\|ZP_+\|_F^2<\frac12\|ZP_-\|_F^2\), so \(-V_1\) is between \(\|Z\|_F^2/3\) and \(\|Z\|_F^2\). The same differential inequality implies
\[
\|Y(t)\|_F\le C\exp(-c e^{2t}).
\]
Since \(M(t)\succeq e^{-t/\tau}M(0)\), multiplication by \(D^{-1}\) costs at most \(Ce^{t/\tau}\). Reducing \(c\) if necessary, the same superexponential bound holds for \(f\), \(U\), and \(UY\).

### II.4. One scale for all collapsing eigenvalues and one limit for the active weights

In the parallel small frame, \((e^{t/\tau}D)'=e^{t/\tau}fAf^\top/\tau\) is positive semidefinite and integrable by Step 3. Thus \(e^{t/\tau}D(t)\to D_\infty\succ0\); positive definiteness follows from its positive initial value on this tail. In particular, for \(d=\operatorname{tr}D\), \(P=D/d\) tends to a trace-one positive definite matrix. This conclusion was derived after the fast estimate and is not an assumption on the collapsing rates.

The active state \(z=(X,B)\) follows the exact \(r\)-output ODE with additive error at most \(C\exp(-c e^{2t})\) in the first component. Its tail is in a compact subset of the domain \(B\succ0\). Multiply the active vector field by a cutoff equal to one on a neighborhood of that compact set and extend by zero in Euclidean coordinates. Denote its complete, globally Lipschitz smooth flow by \(\phi_t\), with \(\|D\phi_{\pm t}\|\le e^{Lt}\) for \(t\ge0\). For \(b(t)=\phi_{-t}(z(t))\), differentiation cancels the exact vector field and gives \(\|b'(t)\|\le e^{Lt}C\exp(-c e^{2t})\). Hence \(b(t)\to b_\infty\) and
\[
\|\phi_t(b_\infty)-z(t)\|
\le e^{Lt}\int_t^\infty e^{Ls} C\exp(-c e^{2s})\,ds\longrightarrow0.
\]
This exact shadow orbit eventually lies where the cutoff equals one and is precompact in the original interior domain.

The interior result of Part I and the equilibrium-family analysis in Part III then apply to this exact orbit. Its connected omega-limit set lies in one of finitely many compact, normally hyperbolic manifolds of **fixed points**. The local stable foliation of such a manifold gives a single limiting equilibrium, including for a trajectory in the stable manifold of a saddle family: it asymptotically tracks one constant orbit in the manifold. This is the usual stable-fiber conclusion for a compact normally hyperbolic invariant manifold. [Hirsch, Pugh and Shub](https://doi.org/10.1007/BFb0092042)

Thus \(X\to X_*,\ B\to B_*\), with \(F_*=B_*^{-1}X_*\) an orthonormal frame of an \(A\)-invariant \(r\)-space. In particular \(X_*^\top B_*^{-2}X_*=\Pi:=F_*^\top F_*\) is an orthoprojector commuting with \(A\). The proof invokes only interior behavior for the shadow. It does not assume that general \(r\)-output trajectories avoid the boundary.

### II.5. The extended saddle and the measure of its basin

Use \(ds=dt/d\) and the variables \((Q,X,B,P,d,f)\). Every collapsing orbit has \(s\to\infty\). With \(D=dP\), the equations extend smoothly across \(d=0\) near each limit where \(B,P\succ0\):
\[
\begin{aligned}
Q_s&=dQ\begin{pmatrix}0&-U\\U^\top&0\end{pmatrix},\\
X_s&=d(2B^{-1}XA-2X+U dP f),&
B_s&=d(B^{-1}XAX^\top B^{-1}-B)/\tau,\\
d_s&=d(\operatorname{tr}(fAf^\top)-d)/\tau,&
P_s&=(fAf^\top-P\operatorname{tr}(fAf^\top))/\tau,\\
f_s&=P^{-1}\{2 f A-U^\top X-(fAf^\top) f/\tau\}
        +(1/\tau-2)d f .
\end{aligned}
\]
The off-diagonal \(U\) still solves the same Sylvester equation, with \(D=dP\); its inverse is smooth for \(d\) near zero. These formulas preserve \(\operatorname{tr}P=1\). At the limit \(d=0,f=0\), the \(f\)-block of the linearized vector field is
\[
\delta f\ \longmapsto\ P_*^{-1}\delta f\,(2A-A\Pi/\tau).
\]
The other linearized blocks vanish, using the active equilibrium in the \(X_s,B_s\) equations. The right factor is symmetric with \(n-r\) positive and \(r\) negative eigenvalues because \(A\Pi=\Pi A\) and \(\tau<1/2\). The left factor is positive definite. Diagonalizing both real symmetric factors gives exactly \(q(n-r)>0\) unstable eigenvalues for this linearization. The remaining zero directions are allowed in the center-stable theorem.

For each possible endpoint, take a sufficiently small open neighborhood and apply the local center-stable theorem to the fast time-one map of a smooth extension in that chart. Points whose entire tail stays in this neighborhood lie on a \(C^1\) submanifold of positive codimension. [Local theorem with trapping characterization, Lee et al., Theorem 7](https://proceedings.mlr.press/v49/lee16.pdf)

The endpoint charts have an at most countable subcover, since the finite-dimensional lifted space is second countable; no uniform lower bound over all possible \(P_*\) is required. Convergence to a **point** shown in Step 4 for \(X,B\), in Step 2 for \(Q\), and in Steps 3–4 for \(f,P,d\) guarantees the entire tail is in one member of the cover.

There is a frame redundancy which matters for the null-set argument. Above a physical state with separated rank-\(r\) and rank-\(q\) clusters, the choices of orthonormal frames form a compact fiber \(O(r)\times O(q)\). Locally the total space is a smooth product with this fiber; \((Q,X,B,P,d,f)\) with \(d>0\) are smooth lifted coordinates, with \(W=Q(X;dP f)\), \(M=Q\operatorname{diag}(B,dP)Q^\top\). The notation \((X;dP f)\) denotes stacking the row blocks. Every change of the two initial parallel frames by constant orthogonal matrices simply conjugates/transforms all variables, so the collapse and point-limit argument holds for **every** lift.

For each integer physical time \(N\), let \(E_N\) consist of collapsing physical states at that time whose future retains the spectral gap. In the separated open set these are measurable flow conditions (they can be expressed with countably many compact time intervals and rational times). Lift the whole set. Every lifted trajectory from it eventually stays in one of the trapping neighborhoods just constructed; at some integer physical elapsed time \(j\) it belongs to the corresponding local null submanifold. The lifted physical-time flow from time \(N\) to \(N+j\) is a smooth local diffeomorphism on its open domain of separation, by the physical equations and local backward uniqueness for both weights and frame transport. Fast-time trapping can be invoked starting at that physical time because the speed change is positive and its future fast-time duration is infinite. Taking the countable union over \(j\) and neighborhoods shows the **whole lifted** \(E_N\) is null.

In each smooth local trivialization, this lift is \(E_N\times O(r)\times O(q)\) restricted to the base patch. Fubini with any smooth positive fiber volume shows \(E_N\) is null on the base. One must use saturation of the fiber here: the projection of an arbitrary null subset of the lifted space could have positive base measure. Finally every collapsing initial state has a separated tail beginning at some integer \(N\). Its physical time-\(N\) image is in \(E_N\). The usual physical finite-time map on the original domain is a local diffeomorphism, so its inverse images of these null sets are null. A countable union over \(N\) and a finite union over \(r\) prove the theorem.

### II.6. Endpoint persistence by weighted volume

Fix $\tau=1/2$. Put $s=e^{2t}$, $R=sW$, $N=sM$ and $F=N^{-1}R$. Primes in this section denote derivatives in $s$, so $ds/dt=2s$ and the original initial time corresponds to $s=1$. The full rectangular and symmetric matrix coordinates satisfy
$$
R'=FA,\qquad N'=Q:=FAF^\top\succeq0,\qquad C:=RR^\top-N^2\ \text{constant}.
$$
Indeed $(RR^\top)'=QN+NQ=(N^2)'$. Hence $N\succeq N(1)$ and $FF^\top=I+N^{-1}CN^{-1}$. On a compact initial set $K$ in the open domain $N\succ0$, there are uniform bounds on $\|C\|$ and $\|N(1)^{-1}\|$. Thus $F,Q,R'$ stay bounded uniformly for these initial conditions. Both $R$ and $N$ grow at most linearly in $s$, and the lower bound on $N$ gives forward completeness of this coordinate flow.

**Weighted divergence.** Use the measure $d\mu=(\det N)\,dR\,dN$, where $dN$ denotes Lebesgue measure on the $k(k+1)/2$ independent symmetric entries. Write $H=\operatorname{tr}N^{-1}$. Varying $R$ at fixed $N$ gives $\delta R\mapsto N^{-1}\delta R A$, of trace $H\operatorname{tr}A$. At fixed $R$, variation of $N$ gives
$$
Y\longmapsto -N^{-1}YQ-QYN^{-1}\qquad(Y=Y^\top).
$$
Choose an orthogonal basis diagonalizing $N^{-1}$ with entries $p_i$ and denote the diagonal entries of $Q$ in that basis by $q_i$. The trace of this linear transformation is unchanged by that constant change of basis. For an independent diagonal coordinate $Y_{ii}$ its own coefficient in the output is $-2p_iq_i$. For each independent $Y_{ij}=Y_{ji}$ with $i<j$ the coefficient is $-p_iq_j-p_jq_i$. Summation gives $-H\operatorname{tr}Q-\operatorname{tr}(N^{-1}Q)$. Finally $(\log\det N)'=\operatorname{tr}(N^{-1}Q)$. Thus the positive Jacobian $J_s$ of the time-$1$ to time-$s$ map with respect to $\mu$ satisfies the weighted Liouville identity
$$
(\log J_s)'=H(\operatorname{tr}A-\operatorname{tr}Q),\qquad J_1=1.
$$

**A lower bound on integrated divergence.** On one trajectory fix $a\ge\|C\|$, and write
$$
B=aN^{-2},\qquad G=FF^\top,\qquad P=I_k+B-G,\qquad T=F^\top(I_k-B)F.
$$
The defect identity gives $P=N^{-1}(aI_k-C)N^{-1}\succeq0$. Expansion in the displayed order, using $G=FF^\top$, gives
$$
\begin{aligned}
I_n-T&=(I_n-F^\top F)^2+F^\top P F\succeq0,\\
k-\operatorname{tr}T&=\operatorname{tr}\big((I_k-G)^2\big)+\operatorname{tr}(GP)\ge0.
\end{aligned}
$$
The square of a symmetric matrix is positive semidefinite. The trace of a product of two symmetric positive semidefinite matrices is nonnegative, as seen by diagonalizing one factor and taking the diagonal entries of the other. With $\ell=\lambda_{\min}A$, cyclicity gives
$$
\begin{aligned}
\operatorname{tr}A-\operatorname{tr}Q+\operatorname{tr}(BQ)
 &=\operatorname{tr}\big(A(I_n-T)\big)\\
 &\ge\ell\operatorname{tr}(I_n-T)\ge d:=(n-k)\ell>0.
\end{aligned}
$$
Differentiating $N^{-1}$ gives $H'=-\operatorname{tr}(N^{-2}Q)$ and hence $\operatorname{tr}(BQ)=-aH'$. Substitution in the weighted divergence identity and integration yield
$$
\log J_s\ \ge\ d\int_1^s H(r)\,dr
      +\tfrac a2\big(H(s)^2-H(1)^2\big).
$$
The smallest eigenvalue of $N(s)$ is nondecreasing. If it stays bounded, then $H(s)\ge 1/\lambda_{\min}N(s)$ has a positive lower bound on that trajectory. Thus $J_s$ grows at least exponentially, with trajectory-dependent constants.

**Volume bound and persistence.** Let $m=k(k+1)/2$. For compact initial $K$, its image has $\|R\|,\|N\|=O_K(s)$ and $\det N=O_K(s^k)$. Since the flow is smooth and injective, weighted change of variables gives
$$
\int_K J_s\,d\mu=\mu(\Phi_{1,s}(K))=O_K(s^{kn+m+k}).
$$
Apply Fatou's lemma to $J_s/s^{kn+m+k}$ along positive integers $s$. Its liminf is infinite wherever $\lambda_{\min}N(s)$ stays bounded, so those points form a null subset of $K$. This condition is measurable by monotonicity and continuous dependence at integer times. A countable compact exhaustion covers the open domain. At $s=1$, $(R,N)=(W_0,M_0)$, and the density $\det M_0$ is continuous and positive. The same exceptional set therefore has Lebesgue measure zero in the original independent entries.

Almost everywhere $\lambda_{\min}N(s)\to\infty$, so $FF^\top\to I$ by the defect identity. For every $0<\epsilon<1$, eventually $N'=FAF^\top\succeq\ell FF^\top\succeq\ell(1-\epsilon)I$. Integrating and dividing by $s$ gives $\liminf_{t\to\infty}\lambda_{\min}M(t)\ge\ell$. The linear upper bounds on $R,N$ bound $W=R/s$ and $M=N/s$. Hence almost every endpoint trajectory is precompact in the positive-definite phase space.

## Part III. Convergence to a principal equilibrium


At an interior equilibrium $FA=MF$ and $FAF^\top=M$. Thus $FF^\top=I$, and $\operatorname{row}(F)$ is $A$-invariant. Conversely, for any orthonormal row frame of an invariant $k$-space, setting $M=FAF^\top$, $W=MF$ gives an equilibrium. If the distinct input eigenvalues have multiplicities $d_j$, the choices $m_j$ of how many directions are selected from each eigenspace yield finitely many compact disjoint equilibrium families. Each family is a smooth orbit of the compact group $O(k)\times\prod_j O(d_j)$ acting by output rotations and input rotations inside the eigenspaces. A connected omega-limit set consisting of equilibria lies within one such family.

Here are the stability and measure facts needed to select the principal family. At a representative with selected diagonal eigenvalue matrix $\Lambda$ and unselected matrix $\Gamma$, the $W,M$ coordinates are $[\Lambda,0],\Lambda$. The linearization in the Appendix gives stable $2\times2$ blocks built from symmetric perturbations of the weights. Their traces are $-4-\tau^{-1}-(\tau^{-1}-2)r<0$ and determinants are $4/\tau+2(\tau^{-1}-2)(r-2)>0$, where $r=\lambda_i/\lambda_j+\lambda_j/\lambda_i\ge2$ for two selected eigenvalues. This calculation allows any choice of selected directions. The perturbations $Z$ toward unselected inputs satisfy $Z'_{ij}=2(\Gamma_{jj}/\Lambda_{ii}-1)Z_{ij}$. Equal-eigenvalue entries of $Z$ are tangent to rotations within the same input eigenspace. The other zero modes rotate the output frame. They are semisimple: the skew frame coordinates are driven only by the stable symmetric modes, and the $Z$ block is diagonal and uncoupled. These zero modes exhaust the tangent space, of dimension $k(k-1)/2+\sum_j m_j(d_j-m_j)$. Orthogonal symmetry gives the same splitting at every point of the family.

The families are therefore compact normally hyperbolic manifolds of equilibria. For a nonprincipal family some unselected eigenvalue exceeds a selected eigenvalue, so its unstable dimension is positive. The local stable manifold of **the whole family** has positive codimension and contains all points whose subsequent time-one iterates stay in a sufficiently small tube. Consequently the basin of trajectories approaching that family is contained in a countable union of finite-time inverse images of a null manifold. Those preimages are null since each finite-time map is a smooth local diffeomorphism on its domain. This reasoning takes a finite union over equilibrium families and allows uncountably many individual equilibria. The stable-manifold result and tube characterization are [Hasselblatt and Pesin, Theorems 4.2 and 4.3(3)](https://doi.org/10.1016/S1874-575X(06)80026-3), following [Hirsch, Pugh and Shub](https://doi.org/10.1007/BFb0092042). One may work in a compact neighborhood of each family using a cutoff for the vector field.

For each fixed $0<\tau\le1/2$, Part II gives precompactness inside the positive-definite domain outside a null set, using Sections II.1–II.5 in the strict range and Section II.6 at the endpoint. Part I places the limit set of each such trajectory in the equilibria. Part III removes the nonprincipal families up to a second null set. The stable foliation of the compact principal family identifies one asymptotic point since the flow on the family is the identity. This proves the stated assertion.

## Appendix. The transverse linearization

Choose orthogonal bases at an equilibrium so that \(W=[\Lambda,0]\), \(M=\Lambda\), and \(A=\mathrm{diag}(\Lambda,\Gamma)\). For perturbations \(\delta W=[X,Z]\), \(\delta M=Y\), set \(V=\Lambda^{-1}(X-Y)\), \(T=V+V^\top\), \(N=Y-V\Lambda-\Lambda V^\top\), and \(h=\tau^{-1}-2\). Direct differentiation gives
\[
 X'=2(V\Lambda-X),\quad Y'=-N/\tau,\quad V'=-2T+h\Lambda^{-1}N,\quad
 Z_{ij}'=2(\gamma_j/\lambda_i-1)Z_{ij}.
\]
For each symmetric index pair the variables \(T_{ij},N_{ij}\) obey a two-dimensional linear ODE with matrix
\[
\begin{pmatrix}
-4 & h(\lambda_i^{-1}+\lambda_j^{-1})\\
2(\lambda_i+\lambda_j)&-1/\tau-h(\lambda_i/\lambda_j+\lambda_j/\lambda_i)
\end{pmatrix}.
\]
This gives the trace and determinant used in Part III. The skew coordinates of \(V\) are driven by the stable symmetric pair. The independent skew coordinates of the kernel parametrize output rotations, and the other center directions rotate within repeated input eigenspaces.

**Formal status and credits.** The project contains checked Lean lemmas for defect identities, scalar estimates, and responses to input eigenvectors. The spectral induction, multiple-eigenvalue collapse, measure argument and assembly of the official target are mathematical arguments and have not been fully formalized. The project credits the prior defect identity to @pix3l-p33p3r. Gemini's desk note 906503 supplied a sufficient finite-time cone-entry criterion and formal bounds. The official statement has since passed its checker using the alternative conditional-volume argument. The audit concerns that single-file proof; the moving-frame route above is a separate mathematical derivation.

**Version note.** The accompanying Markdown and PDF include the full-space weighted-volume endpoint proof in Section II.6. The previously archived verification bundle contains the earlier manuscript version.
