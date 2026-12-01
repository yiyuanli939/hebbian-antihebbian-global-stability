# Spectral peeling by raising the smallest eigenvalue

The input and output dimensions, the base flow and its limit set can all be held fixed during the induction. Only the input covariance and the matrix-valued observables change. This gives a written alternative to choosing a different output complement on each orbit.

## Assumptions

Let `φ` be a continuous real flow and let $K$ be the compact omega-limit of an orbit with a precompact positive tail. Take $0<\tau\le1/2$, an SPD matrix $A$, and continuous observables $W,M$ on $K$, with $M(x)\succ0$ there. On the forward orbit of **every** $x\in K$ these observables solve the Hebbian equations for $A,\tau$. Since $K$ is invariant under positive and negative times, each such orbit gives a complete bounded solution. For a formulation asking for observables on the ambient space, assume $W,M$ have continuous extensions there; the update below is polynomial in their entries. No ODE for their extensions outside $K$ is required.

Let $\mu$ be the smallest eigenvalue of the current $A$ and $P$ the orthogonal projector onto its **entire** eigenspace. The usual spectral box gives $M\succeq\mu I$ and $WW^T\succeq\mu^2 I$ on $K$. With these floors the first-sector theorem gives, for $B=WP$, that along each orbit $B$ is constant and $MB=\mu B$. It gives $BB^T v=\mu^2v$ for $v\in U=\operatorname{im}B$. Forward constancy gives constancy for all real times by applying it to negative-time predecessors.

## The off-diagonal identity needed for the update

Put $Q=\mu^{-2}BB^T$. The pinning identity makes $Q$ the orthogonal projector onto $U$, including when $B=0$. Although the first-sector theorem fixes $B$, the claim $QW=B$ also needs to exclude leakage from the remaining input columns. For $v\in U$, $Mv=\mu v$. At the current state the complete-orbit scalar function $s\mapsto v^T(M(\phi_s x)-\mu I)v$ achieves a minimum. Its derivative vanishes, so $v^T W A W^T v=\mu^3\|v\|^2$. The chain
$$v^T W A W^T v\ge\mu v^T WW^T v\ge\mu^3\|v\|^2$$
forces $(A-\mu I)W^T v=0$. Thus $W^T U\subset\operatorname{im}P$, or $QW(I-P)=0$; also $QWP=B$. This argument is the positive-time contact used by `HebbianFloorContact.pinning_of_solution_contact` when applied at time 1 to the predecessor $\phi_{-1}x$.

Consequently $QW=B$ and $MQ=QM=\mu Q$. For $F=M^{-1}W$ this yields
$$FP=QF=B/\mu,\qquad FPF^T=Q.$$
These identities use orthogonality and the two spectral floors. The equation $MB=\mu B$ alone does not establish $QF=FP$.

## One induction step

If a second distinct eigenvalue exists, call it $\nu>\mu$, set $\delta=\nu-\mu$, and define on the same base space
$$
\widehat A=A+\delta P,\qquad
\widehat W=W+(\delta/\mu)B,\qquad
\widehat M=M+\delta Q.
$$
On $K$, $\widehat M\succ0$ and $\widehat MF=W+\delta QF=\widehat W$, so the filter is unchanged. The shifts in the weights are constant along each orbit. Direct substitution gives both original derivatives without an error term:
$$
 F\widehat A-\widehat W=FA-W,\qquad
 F\widehat A F^T-\widehat M=FAF^T-M.
$$
Hence the transformed observables solve the required ODE on every forward orbit in $K$. $B,Q$ may differ across points of $K$; both depend continuously on the original observables. No basis of $U$ and no smooth choice of output complements enter these formulas.

The smallest eigenvalue of $\widehat A$ is $\nu$, and its projector is $P+\Pi_\nu$, where $\Pi_\nu$ is the projector for the original $\nu$ eigenspace at this step. The new spectral floors follow on the same $K$ as follows. Let $d=\min_{z\in K}\lambda_{\min}(\widehat M(z))>0$. Along each complete orbit, set $\widehat G=\widehat W\widehat W^T$. The bounded solution of the defect equation gives
$$
\widehat G(t)=2\tau\widehat M(t)^2+
 (1-2\tau)\int_0^\infty4e^{-4s}\widehat M(t-s)^2\,ds
 \succeq d^2 I .
$$
At a minimizer and a unit vector attaining $d$, the derivative of the corresponding quadratic form of $\widehat M$ is zero. The feedback equation implies $d^3=v^T\widehat W\widehat A\widehat W^T v\ge\nu d^2$. Thus $d\ge\nu$, giving both new floors $\widehat M\succeq\nu I$, $\widehat G\succeq\nu^2 I$. All minima and complete trajectories here belong to the original base $K$. No assertion that the image of $K$ is itself an omega-limit is needed.

## Finite iteration and termination

Reapply the first-sector theorem to the same $\phi,x_0,K$ and the new observables, with the enlarged projector. The hypotheses about the compact absorbing tail concern only the original base orbit. Each update decreases the number of distinct input eigenvalues by one. Once the input is scalar, $P=I$ and the frozen response is the whole current $W$. Its Gram floor implies full row rank, and $MW=\mu W$ then gives $M=\mu I$. Both final observables are constant along every base orbit in $K$. At each earlier step the difference between consecutive pairs of observables was constant along each one of those same orbits. Subtracting the finitely many shifts shows the original $W,M$ are constant along each orbit in $K$. This proves the interior equilibrium-set conclusion. Selection of the principal family, single-point convergence, and exclusion of approach to singular feedback remain separate ingredients of the manuscript.

This note gives the finite induction on paper. Lean checks the first-sector theorem in HebbianFirstSector.lean, the pointwise raising identities in HebbianRaiseSector.lean, and the transfer of the solution equations in HebbianShiftedSolution.lean. The complete-orbit comparison and the fixed-vector extrema are treated separately in HebbianCompleteHistory.lean and HebbianBoxExtrema.lean. The theorem implementing the entire finite induction from the original initial data is still open.
