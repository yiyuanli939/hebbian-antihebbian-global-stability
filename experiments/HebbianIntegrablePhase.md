# Point convergence with an integrable perturbation

This lemma applies to the retained output rows in a boundary reduction. It allows repeated input eigenvalues, saddle equilibrium families, and forcing that is integrable in physical time but need not have bounded pointwise size.

## Lemma

Let \(V\) be a smooth vector field on a finite-dimensional Euclidean open set. Let \(N\) be a compact smooth manifold of equilibria. Suppose that, at every \(p\in N\), the kernel of \(A_p=DV(p)\) is \(T_pN\), zero is semisimple, and all transverse eigenvalues have real parts bounded away from zero. Let \(y\) be an absolutely continuous solution of \(\dot y=V(y)+e(t)\) on a forward half-line, with \(\int\|e(t)\|\,dt<\infty\) and \(\operatorname{dist}(y(t),N)\to0\). Then \(y(t)\) converges to a point of \(N\).

**Proof.** The stable and unstable spectral projections of the smooth family \(A_p\) define smooth real bundles \(E^s,E^u\). This follows locally by the contour integral for the resolvent, with a separating contour valid in a neighborhood of each point. Both bundles are invariant under \(A_p\) and give a complementary bundle to \(TN\). Transverse tubular coordinates on a uniform neighborhood identify each point as \(p+v\), where \(p\in N\) and \(v\in E^s_p\oplus E^u_p\). Write \(\pi(p+v)=p\). At \(p\), \(D\pi_p\) annihilates the complementary bundle. Taylor expansion, including invariance of the complement under \(A_p\), therefore gives
\[
\|D\pi_{p+v}V(p+v)\|\le C\|v\|^2.
\]

Fix smooth fiber metrics. On each stable fiber define
\[
P_s(p)[w,w]=\int_0^\infty\|e^{u A_p}w\|^2\,du.
\]
On each unstable fiber use \(P_u(p)[w,w]=\int_0^\infty\|e^{-u A_p}w\|^2\,du\). The forms are positive definite and smooth in \(p\). Equivalently, in each smooth local frame they solve smoothly invertible linear Lyapunov equations. Define the signed smooth function \(Q(p+v)=P_s(p)[v_s,v_s]-P_u(p)[v_u,v_u]\). Its quadratic derivative along \(V\) at the zero section is \(-\|v_s\|^2-\|v_u\|^2\) by the Lyapunov equations. Compactness, smoothness, and uniform transversality give constants \(c,C>0\) such that throughout a smaller tube
\[
DQ\cdot V\le -c\|v\|^2,\qquad \|DQ\|\le C\|v\|.
\]
These inequalities remain valid if one summand has rank zero. Integrating along the forced trajectory from its final entrance into the tube shows \(\int\|v\|^2dt<\infty\), since \(Q\) is bounded there and \(\|v\|\|e\|\) is integrable. Consequently \(\|\dot p\|\le C(\|v\|^2+\|e\|)\) is integrable. The base point has a limit in \(N\) and \(v\to0\), which proves the claim.

## Application to the surviving rows of the Hebbian ODE

Suppose a block-parallel output frame separates an \(r\)-dimensional uniformly positive block \(B\) from a collapsing block \(D\), where \(0\prec D(t)\preceq C e^{-2t}I\). Let \(X\) be the retained weights, write the small weights as \(Df\), and suppose the retained variables remain bounded. Orthogonality of the frame and the positive inter-block gap bound its cross-block angular velocity by \(C\|f\|\). Tracing the equation of the small block gives
\[
\tau(\operatorname{tr}D)'=\operatorname{tr}(fAf^\top)-\operatorname{tr}D,
\qquad
\int_t^\infty\|f\|_F^2\,du\le C' e^{-2t}.
\]
Here the last integral follows by integrating the trace identity and using positivity of \(A\). On each unit interval, Cauchy–Schwarz gives an \(L^1\) bound \(C'e^{-t}\) on the angular speed. Hence the frame converges. The additional term in the retained weight equation is bounded by \(C\|D\|\|f\|^2\), so its tail integral is \(O(e^{-4t})\). There is no added term in the retained matrix equation in this frame.

In a compact interior region the drift is smooth. On every fixed forward time window starting at \(t\), Grönwall's inequality bounds the error from the exact flow by a constant times the tail integral of the forcing. Thus the retained trajectory is an asymptotic pseudotrajectory. Its omega-limit set is compact, connected, invariant, and internally chain-transitive. If the interior spectral-peeling theorem applies, the limit set consists of equilibria. For fixed input eigenvalue multiplicities there are finitely many disjoint compact families, so the retained trajectory approaches one family. The checked transverse spectrum in the project notes supplies the hypotheses of the lemma on that family (including the rotations of selected subspaces inside repeated eigenspaces as tangent directions). Hence the retained pair \((X,B)\) converges to a specific equilibrium. This establishes the point-limit input to the subsequent boundary analysis; a positive-codimension stable-set theorem for the discarded blocks remains a separate step.
