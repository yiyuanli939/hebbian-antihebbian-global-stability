# The endpoint by volume growth on fixed-defect fibers

**Theorem.** Let $1\le k<n$, $A=A^\top\succ0$ and $\tau=1/2$. Outside a Lebesgue-null set of admissible initial conditions,
$$\liminf_{t\to\infty}\lambda_{\min}M(t)\ge\lambda_{\min}A.$$
With an outer eigengap $\lambda_k(A)>\lambda_{k+1}(A)$, the weights then converge almost everywhere to a **single** principal equilibrium. All input multiplicities are allowed. This written proof derives persistence directly from the endpoint equations and obtains equilibrium selection from the project's interior spectral-peeling and local stability results.

## 1. Coordinates on a fixed symmetric fiber

Set $s=e^{2t}$, $R=sW$, $N=sM$ and $F=N^{-1}R$. Primes below denote differentiation with respect to $s$, starting at $s=1$. Direct differentiation gives
$$R'=FA,\qquad N'=Q:=FAF^\top\succeq0,\qquad C=RR^\top-N^2\ \text{constant}.$$
Indeed $(RR^\top)'=QN+NQ=(N^2)'$. For an arbitrary symmetric $C$, its fiber has the single coordinate $R$ in the open domain
$$D_C=\{R:RR^\top-C\succ0\},\qquad N=(RR^\top-C)^{1/2}.$$
The square root is smooth on the positive definite cone. The reduced field $V_C(R)=N^{-1}RA$ is smooth and still satisfies $N'=Q$, by uniqueness in the Sylvester equation for $N'$. It is forward complete: $N\succeq N(1)$, and
$$FF^\top=I+N^{-1}CN^{-1}$$
bounds $F$ and $R'$ on the whole forward interval by initial-condition-dependent constants. Thus on each finite interval $R$ is bounded and the defining positive square root stays uniformly away from singularity. These bounds are uniform on each compact set of initial conditions in a fixed fiber.

## 2. Divergence at fixed C

At a fixed point choose an orthonormal output basis diagonalizing $N=\operatorname{diag}(\nu_1,\ldots,\nu_k)$, and write $q_j=F_jAF_j^\top$ in terms of the rows $F_j$. The coordinate change is constant for this derivative, and rotates $C$ by the same change of basis. For a variation $H$ of $R$ at fixed $C$, differentiating the square gives
$$ (dN)_{ij}=\frac{\nu_j H_iF_j^\top+\nu_i F_iH_j^\top}{\nu_i+\nu_j}.$$
In $DV_C[H]=N^{-1}HA-N^{-1}(dN)FA$, take the sum of the traces of the maps from row $H_i$ to output row $i$. The first summand contributes $(\operatorname{tr}A)/\nu_i$. The term containing $H_iF_j^\top$ contributes $-\nu_j q_j/[\nu_i(\nu_i+\nu_j)]$; the term containing $F_i H_j^\top$ contributes only when $j=i$, giving $-q_i/(2\nu_i)$. Therefore
$$
\begin{aligned}
\operatorname{div}V_C
 &=\sum_i\left[\frac{\operatorname{tr}A}{\nu_i}
   -\sum_j\frac{\nu_jq_j}{\nu_i(\nu_i+\nu_j)}
   -\frac{q_i}{2\nu_i}\right] \\
 &=\operatorname{tr}(N^{-1})(\operatorname{tr}A-\operatorname{tr}Q)
     +\sum_{i<j}\frac{q_i+q_j}{\nu_i+\nu_j}.
\end{aligned}
$$
This identity holds in every diagonalizing basis, including at a repeated eigenvalue. Every term of the final sum is nonnegative. In particular the lower bound for divergence needs no differentiated frame or differentiated eigenvalues.

There is also an independent check of the signs and the off-diagonal factor. In independent coordinates $(R,N)$ the joint field $(FA,Q)$ has ordinary divergence
$$\operatorname{tr}(N^{-1})(\operatorname{tr}A-\operatorname{tr}Q)-\operatorname{tr}(N^{-1}Q).$$
Here $D_NQ[Y]=-N^{-1}YQ-QYN^{-1}$ on symmetric matrices; summing the coefficients of their independent entries gives the two negative terms. The density $\det N$ cancels the last one. At fixed $R$, the absolute determinant of $dN\mapsto dC=-N\,dN-dN\,N$ on symmetric matrices is $2^k\det N\prod_{i<j}(\nu_i+\nu_j)$. Since $C'=0$, the induced fixed-fiber density proportional to $1/\prod_{i<j}(\nu_i+\nu_j)$ correspondingly cancels the positive sum in the ordinary fixed-fiber divergence.

## 3. A bounded scaled eigenvalue forces exponential volume growth

Follow one reduced trajectory with $\nu_{\min}(s)$ bounded on $[1,\infty)$. Order the eigenvalues of $N$ nondecreasingly. Every $\nu_i$ is nondecreasing because $N'\succeq0$. Each either stays bounded or tends to infinity. Let $I_b,I_u$ be these two index sets. Write $H=\operatorname{tr}N^{-1}$; there are trajectory-wise constants $0<b\le H\le B<\infty$ since $I_b$ is nonempty and $N(1)\succ0$.

Once the two groups separate, write $P_b,P_u$ for their spectral projections ($P_b=I$ if all are bounded). The function $\sum_{I_b}\nu_i=\operatorname{tr}(P_bN)$ has derivative $\operatorname{tr}(P_bQ)$: differentiating $P_b^2=P_b$ shows $P_b'$ has zero diagonal blocks in the splitting and hence $\operatorname{tr}(P_b'N)=0$. The projection is smooth locally across internal multiplicities because the groups are separated from one another. Thus $\operatorname{tr}(P_bQ)\ge0$ is integrable on the tail.

In a diagonalizing frame let $F_u$ consist of the remaining rows. If $I_u$ is nonempty, the Gram identity in Section 1 gives $\|F_u F_u^\top-I\|\le\|C\|/(\min_{i\in I_u}\nu_i)^2=o(1)$. For sufficiently large $s$ factor $F_u=(F_uF_u^\top)^{1/2}U$ with $UU^\top=I$. Since $UAU^\top\succeq0$, the trace bound and the Ky Fan maximum principle give
$$\operatorname{tr}(P_uQ)=\operatorname{tr}(F_u AF_u^\top)
\le(1+o(1))\sum_{j=1}^k\lambda_j(A),$$
where the input eigenvalues are in decreasing order. For $I_u=\varnothing$ the left side is zero. With $d=\operatorname{tr}A-\sum_{j=1}^k\lambda_j(A)>0$, the fiber divergence bound eventually reads
$$ \operatorname{div}V_C\ \ge\ bd/2-B\operatorname{tr}(P_bQ).$$
Its integral grows at least linearly in $s$. Liouville's formula yields the positive Jacobian $J_s$ of the flow from time $1$ to time $s$ with respect to ordinary Lebesgue measure in $R$. On every trajectory under consideration $J_s\ge c\exp(bds/2)$ eventually, where $c>0$ may depend on the trajectory.

## 4. Fiber volume and return to the physical initial coordinates

For compact $K\subset D_C$, the common bound on $R'$ from Section 1 places its time-$s$ image inside a ball of radius $O_K(s)$ in dimension $kn$. The solution map is injective and smooth with positive Jacobian, so $\int_K J_s\,dR=O_K(s^{kn})$. Apply Fatou's lemma to $J_s/s^{kn}$ along positive integers. Its liminf is infinite on every trajectory with bounded $\nu_{\min}$. These initial points must have measure zero. Compact exhaustion gives the same result throughout each fixed fiber.

The initial change $(W,M)\mapsto(R,C)=(W,WW^\top-M^2)$ has smooth inverse $(R,C)\mapsto(R,(RR^\top-C)^{1/2})$ on its open range. Boundedness of $\nu_{\min}$ is Borel there, being a union over integer upper bounds of intersections over integer times, by monotonicity and continuous dependence. Fubini and the smooth inverse show that this exceptional set also has measure zero in the physical initial entries, including the independent entries of symmetric $M$.

Almost everywhere $\nu_{\min}\to\infty$, hence $FF^\top\to I$ by the Gram identity. For $\ell=\lambda_{\min}A$ and arbitrary $\epsilon>0$, one has $N'=Q\succeq\ell FF^\top\succeq\ell(1-\epsilon)I$ eventually. Integrating and dividing by $s$ gives $\liminf\lambda_{\min}M\ge\ell$. Also $F$ and $Q$ are bounded on the whole orbit, so $M=N/s$ and $W=R/s$ are bounded. This establishes precompactness in the interior for almost all physical initial conditions.

## 5. Single-point principal convergence

A precompact trajectory has a compact connected internally chain-transitive omega-limit set. Sections 1–3 of [the interior spectral-peeling proof](HebbianSpectralPeeling.md) apply at $\tau=1/2$ in every rank: each such interior limit set consists of equilibria. Their finitely many compact, disjoint families correspond to selected multiplicities in the distinct input eigenspaces, so the omega-limit set lies in a single family. The local calculation in Section 4 of that proof gives normal hyperbolicity. In particular each unselected eigenvalue $\gamma$ and selected eigenvalue $\lambda$ contribute exponent $2(\gamma/\lambda-1)$; equality contributes a tangent direction. Under the outer gap a nonprincipal family has a positive exponent, so its stable manifold has positive codimension. Its full basin lies in the countable union of integer-time inverse images of its local stable manifold, hence is null. There are finitely many families. For the principal family the local stable-fiber result in [the point-limit proof](HebbianPointLimit.md) yields convergence to one pair $(W_*,M_*)$, at exponential rate on the tail. The rows of $M_*^{-1}W_*$ are orthonormal and span the principal $k$-space, as required.

**Verification scope.** These are written arguments. The fiber divergence formula, volume exclusion, and the complete endpoint theorem in this note have not been certified together by the Lean kernel.
