# Almost-sure persistence in every output dimension

**Theorem.** Fix \(1\le k<n\), a symmetric positive definite input covariance \(A\), and \(0<\tau<1/2\). For the Hebbian/anti-Hebbian ODE
\[
\dot W=2(M^{-1}WA-W),\qquad
\tau\dot M=M^{-1}WAW^\top M^{-1}-M,
\]
Lebesgue-almost every \((W_0,M_0)\in\mathbb R^{k\times n}\times\mathrm{Sym}^{++}_k\) satisfies
\[
\liminf_{t\to\infty}\lambda_{\min}(M(t))\ge 2\tau\lambda_{\min}(A).
\]
All eigenvalue multiplicities are allowed. The proof uses the interior limit-set and normal-hyperbolicity results of [the spectral peeling argument](HebbianSpectralPeeling.md), applied to a smaller interior subsystem. Those results concern a precompact tail and are independent of the present persistence theorem. The endpoint \(\tau=1/2\) has a separate published almost-everywhere set-convergence theorem. [Lipshutz and Lipshutz, Theorem 1](https://arxiv.org/html/2601.13170v1)

## 1. The spectral splitting

Solutions exist globally in the positive-definite domain. We use three estimates, recalled here to specify their hypotheses. The trace barrier in [the two-output proof, first section](HebbianCollapseTwoOutputs.md) works for every \(k\): with \(h=\lambda_{\max}(A)\), the derivative of \(\operatorname{tr}(WW^\top-2\tau M^2+2\tau M^3/(3h))\) plus twice the same expression is bounded above by a sum of bounded-above scalar cubics in the eigenvalues of \(M\). Thus both \(W\) and \(M\) are bounded. Also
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

## 2. Parallel frames, with no assumptions on small eigenvalue ratios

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

## 3. A uniformly separated input spectrum for the disappearing rows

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

## 4. One scale for all collapsing eigenvalues and one limit for the active weights

In the parallel small frame, \((e^{t/\tau}D)'=e^{t/\tau}fAf^\top/\tau\) is positive semidefinite and integrable by Step 3. Thus \(e^{t/\tau}D(t)\to D_\infty\succ0\); positive definiteness follows from its positive initial value on this tail. In particular, for \(d=\operatorname{tr}D\), \(P=D/d\) tends to a trace-one positive definite matrix. This conclusion was derived after the fast estimate and is not an assumption on the collapsing rates.

The active state \(z=(X,B)\) follows the exact \(r\)-output ODE with additive error at most \(C\exp(-c e^{2t})\) in the first component. Its tail is in a compact subset of the domain \(B\succ0\). Multiply the active vector field by a cutoff equal to one on a neighborhood of that compact set and extend by zero in Euclidean coordinates. Denote its complete, globally Lipschitz smooth flow by \(\phi_t\), with \(\|D\phi_{\pm t}\|\le e^{Lt}\) for \(t\ge0\). For \(b(t)=\phi_{-t}(z(t))\), differentiation cancels the exact vector field and gives \(\|b'(t)\|\le e^{Lt}C\exp(-c e^{2t})\). Hence \(b(t)\to b_\infty\) and
\[
\|\phi_t(b_\infty)-z(t)\|
\le e^{Lt}\int_t^\infty e^{Ls} C\exp(-c e^{2s})\,ds\longrightarrow0.
\]
This exact shadow orbit eventually lies where the cutoff equals one and is precompact in the original interior domain.

The [interior theorem and equilibrium-family analysis](HebbianSpectralPeeling.md) then apply to this exact orbit. Its connected omega-limit set lies in one of finitely many compact, normally hyperbolic manifolds of **fixed points**. The local stable foliation of such a manifold gives a single limiting equilibrium, including for a trajectory in the stable manifold of a saddle family: it asymptotically tracks one constant orbit in the manifold. This is the usual stable-fiber conclusion for a compact normally hyperbolic invariant manifold. [Hirsch, Pugh and Shub](https://doi.org/10.1007/BFb0092042)

Thus \(X\to X_*,\ B\to B_*\), with \(F_*=B_*^{-1}X_*\) an orthonormal frame of an \(A\)-invariant \(r\)-space. In particular \(X_*^\top B_*^{-2}X_*=\Pi:=F_*^\top F_*\) is an orthoprojector commuting with \(A\). The proof invokes only interior behavior for the shadow. It does not assume that general \(r\)-output trajectories avoid the boundary.

## 5. The extended saddle and the measure of its basin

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

## Consequence and verification scope

For \(0<\tau<1/2\), almost all trajectories are now precompact in the interior. Under the input eigengap at \(k\), applying the [interior and equilibrium-selection arguments](HebbianSpectralPeeling.md) excludes the stable sets of the nonprincipal families and gives convergence to a single principal equilibrium. At \(\tau=1/2\) use the published set-convergence theorem and the [local point-limit proof](HebbianPointLimit.md). This gives a written route through the full mathematical statement. The higher-rank estimates and stable-manifold argument in this document have no complete Lean certificate.
