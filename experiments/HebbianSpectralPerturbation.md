# Point convergence under a small splitting of the leading eigenvalues

**Analytical result, 1 December 2026.** Fix a dimension pair \(1\le k<n\) and a timescale \(\tau>0\). Suppose the largest \(k\) eigenvalues of a reference covariance \(A_0\) coincide and are separated from the rest. For each compact family of initial conditions whose feedforward weights have full rank on that leading subspace, there is a neighborhood of \(A_0\) in which every initial condition in the family converges to a single top-subspace equilibrium. All \(k\) leading eigenvalues may be distinct after perturbation. The size of the neighborhood can depend on the chosen compact family.

The equations and original global conjecture are due to Lipshutz and Lipshutz. The flat-spectrum energy and the matrix defect identity appear in the project's earlier notes. Below they are used to prove the perturbation result and a separate finite-time estimate. The arguments in this file are mathematical proofs in prose. [Original equations and conjecture](https://arxiv.org/html/2601.13170v1)

## Dynamics and quantifiers

Write \(F=M^{-1}W\). The equations on \(\mathbb R^{k\times n}\times\operatorname{Sym}^{++}_k\) are

\[
\dot W=2(M^{-1}WA-W),\qquad \tau\dot M=FAF^\top-M.
\]

Work in an orthonormal input basis with \(A_0=\operatorname{diag}(I_k,B)\), where \(0\prec B\prec I\). A common leading eigenvalue \(\lambda>0\) reduces to this normalization by dividing \(A,W,M\) by \(\lambda\). Write \(W=[W_L,W_R]\) in this fixed basis and let \(\mathcal G=\{(W,M):M\succ0,\ \det W_L\ne0\}\).

**Theorem.** For every compact \(K\subset\mathcal G\), there exists \(\varepsilon_K>0\) such that every symmetric \(A\) with \(\|A-A_0\|_{\rm op}<\varepsilon_K\) is positive definite, has a gap between eigenvalues \(k\) and \(k+1\), and has the following property. Every solution starting in \(K\) exists globally and tends to a point \((W_*,M_*)\) with \(M_*\succ0\), \(F_*F_*^\top=I\), and \(\operatorname{row}(F_*)\) the leading \(k\)-dimensional eigenspace of \(A\).

Consequently, for any fixed absolutely continuous probability law on the initial-state domain and any \(\eta>0\), all sufficiently small perturbations have success probability at least \(1-\eta\). Indeed \(\det W_L=0\) is the zero set of a nonzero polynomial. By inner regularity choose a compact \(K\subset\mathcal G\) of probability greater than \(1-\eta\) and apply the theorem. The bound supplies no fixed positive splitting that works simultaneously for all \(\eta\).

## 1. Attraction at the reference covariance

Since \(\dot W_L=2(M^{-1}-I)W_L\), the top block stays nonsingular along any solution from \(\mathcal G\). Use the energy

\[
E=\operatorname{tr}(WA_0W^\top)-\log\det(W_LW_L^\top)
 +4\tau\operatorname{tr}(M^3/3-M^2/2+I/6).
\]

The \(W_L\) contribution equals \(\sum_i(s_i^2-\log s_i^2)\), where \(s_i\) are its singular values. Each summand has lower bound 1 and tends to infinity at either endpoint \(s_i\to0,\infty\). The \(W_R\) contribution is at least \(\lambda_{\min}(B)\|W_R\|_F^2\). The scalar polynomial in the \(M\) contribution equals \((m-1)^2(2m+1)/6\) on \(m>0\).

Differentiation gives

\[
\dot E/4
=\operatorname{tr}\!\big(M^{-1}W_R(B^2-B)W_R^\top\big)
-\operatorname{tr}\!\big(M^3-M^2+M^{-1}-I\big)\le0.
\]

Here \(\frac{d}{dt}\log\det(W_LW_L^\top)=4\operatorname{tr}(M^{-1}-I)\). Multiplying the \(M\) equation by \(M^2-M\) under the trace cancels the remaining terms linear in \(WA_0W^\top\). The second trace has eigenvalue summands \((m-1)^2(m^2+m+1)/m\). Equality requires \(W_R=0,\ M=I\).

The energy sublevel bounds \(W,M\) from above and gives \(\sigma_{\min}(W_L)\ge a>0\). For \(m(t)=\lambda_{\min}(M(t))\),
\[
\tau m'\ge a^2/m^2-m
\]
at almost every time. Indeed, for each unit minimal eigenvector \(v\), \(v^\top FAF^\top v\ge\|W_L^\top v\|^2/m^2\ge a^2/m^2\). The minimum eigenvalue is locally Lipschitz and its one-sided derivative uses the restriction of \(\dot M\) to the minimal eigenspace. Integrating \(\tau (m^3)'\ge3(a^2-m^3)\) bounds \(m^3\) below by \(\min(m(0)^3,a^2)\). The trajectory stays in a compact subset of the smooth ODE domain and therefore exists globally.

On an invariant trajectory with \(\dot E=0\), the \(M\) equation forces \(W_LW_L^\top=I\). The largest invariant set in \(\{\dot E=0\}\) thus consists of the compact equilibrium orbit \(\mathcal E_0=\{([Q,0],I):Q\in O(k)\}\). By LaSalle's invariance principle the trajectory tends in distance to \(\mathcal E_0\). The next argument gives point convergence and the uniform neighborhood needed for perturbations.

## 2. A uniform attracting neighborhood from polar coordinates

The orthogonal action is \((W,M)\mapsto(QW,QMQ^\top)\); the vector field is equivariant. Wherever \(W_L\) is nonsingular write its polar decomposition \(W_L=QS\), with \(S\) symmetric positive definite, and use coordinates
\[
Q,\qquad z=(S,\ H=Q^\top W_R,\ N=Q^\top M Q).
\]
These are smooth coordinates with smooth inverse. Equivariance gives \(\dot z=g_A(z)\), \(\dot Q=Q\Omega_A(z)\), where \(\Omega_A\) is skew-symmetric. The reference orbit is represented by the single quotient point \(z_0=(I,0,I)\).

To compute \(L=Dg_{A_0}(z_0)\), write \(\delta W=[X,Y]\) and \(\delta M=D\) at \(Q=I\). The unreduced linearization is
\[
\dot X=-2D,\qquad \dot Y=2Y(B-I),\qquad
\tau\dot D=X+X^\top-3D.
\]
In the quotient, \(\delta S=\operatorname{sym}X,\ \delta H=Y,\ \delta N=D\). The discarded \(\operatorname{skew}X\) directions are precisely the tangents to the equilibrium orbit. Each pair of symmetric coordinates has characteristic polynomial \(\tau r^2+3r+4\), and the \(Y\) rates are \(2(\lambda_j(B)-1)<0\). Thus \(L\) is Hurwitz for every fixed \(\tau>0\).

For \(A\) near \(A_0\), its top spectral projector \(P_A\) depends smoothly on \(A\) by the resolvent contour formula across the spectral gap. If \(V_0=(I_k,0)^\top\) denotes the reference frame (the first \(k\) coordinate columns), an orthonormal frame is
\[
V_A=P_AV_0(V_0^\top P_AV_0)^{-1/2}.
\]
Define \(M_A=V_A^\top A V_A\) and \(W_A=M_A V_A^\top\). Direct substitution using \(AV_A=V_AM_A\) gives an equilibrium with filters \(V_A^\top\). Its top block is near \(I\), so its orbit has smooth quotient representative \(z_A\to z_0\). Both \(g_A(z_A)\) and \(\Omega_A(z_A)\) vanish.

Equip the finite-dimensional quotient coordinates with a Euclidean norm. Put \(P=\int_0^\infty e^{L^\top s}e^{Ls}\,ds\); then \(P\succ0\) and \(L^\top P+PL=-I\). Smoothness gives a common parameter neighborhood and radius on which
\[
g_A(z_A+e)=Le+R_A(e),\qquad \|R_A(e)\|\le \|e\|/(4\|P\|).
\]
This follows by making \(Dg_A(z)\) uniformly close to \(L\) throughout the ball. Consequently \(d(e^\top P e)/dt\le-\|e\|^2/2\). A sufficiently small fixed-radius ellipsoid \(e^\top Pe<r^2\) is forward invariant for every parameter in that neighborhood and gives uniform exponential convergence to \(z_A\). Also \(\|\Omega_A(z)\|\le C\|z-z_A\|\) there, so \(\dot Q\) is integrable and \(Q\) tends to a single orthogonal matrix. The inverse coordinate map yields convergence of the actual weights to one point of the specified orbit.

For each initial state \(x\in K\), Step 1 supplies a finite time \(T_x\) when the reference trajectory lies strictly inside the ellipsoid about \(z_0\). Continuous dependence on the initial data and parameter on \([0,T_x]\) gives a neighborhood \(U_x\) of \(x\) and a positive radius \(\varepsilon_x\) such that trajectories from \(U_x\) reach the ellipsoid about \(z_A\) at time \(T_x\) whenever \(\|A-A_0\|_{\rm op}<\varepsilon_x\). This holds even if the trajectory leaves the polar chart before \(T_x\), because continuous dependence is applied in the original smooth ODE domain. A finite subcover of \(K\) and the minimum of its parameter radii finish the proof.

## 3. Arbitrary gapped covariance, with timescale near one half

**Endpoint perturbation theorem.** Fix any \(A_*\succ0\) with \(\lambda_k(A_*)>\lambda_{k+1}(A_*)\). Its leading eigenvalues may have arbitrary multiplicities. Let \(\mathcal B_*\) be the initial states whose trajectories for \((A_*,\tau_*)\), \(\tau_*=1/2\), tend in distance to the leading equilibrium orbit. For each compact \(K\subset\mathcal B_*\), a neighborhood of \((A_*,1/2)\) exists in which every trajectory starting in \(K\) converges to an individual leading equilibrium. In particular, for each absolutely continuous initialization law \(\mu\) on the initial-state domain,

\[
\lim_{\tau\uparrow 1/2}\mu\{\text{initial states converging to an individual leading equilibrium for }(A_*,\tau)\}=1.
\]

The input from [Lipshutz and Lipshutz, Theorem 1](https://arxiv.org/html/2601.13170v1) is exactly the following endpoint result: for fixed gapped \(A_*\) at \(\tau=1/2\), outside a Lebesgue-null set the trajectories tend to the *set* of equilibrium pairs with orthonormal principal-subspace filters. At such equilibria \(M=FA_*F^\top\) and \(W=MF\); the specified set is a single compact output-orthogonal orbit. The local argument below upgrades set convergence to point convergence at this endpoint. The probability limit allows the exceptional probability and the parameter neighborhood to depend on each other.

**Proof.** Rotate input coordinates so \(A_*=\operatorname{diag}(\Lambda,B)\) is diagonal with its top \(k\) entries first. At the representative \(F_*=[I,0],\ M_*=\Lambda\), use polar coordinates on the top block of \(F\) instead of that of \(W\). This gives a smooth chart as \(W=MF\) and \(M\succ0\). A direct substitution in the original ODE gives
\[
M\dot F+(1-2\tau)\dot M F=2FA(I-F^\top F).
\]
For \(\tau=1/2\), write \(\delta F=[X,Y]\) and \(\delta M=D\). The linearization becomes
\[
\dot X=-2(X+X^\top),\qquad
\dot Y=2(\Lambda^{-1}YB-Y),\qquad
\dot D=2(X\Lambda+\Lambda X^\top-D).
\]
Set \(H=\operatorname{sym}X,\ J=\operatorname{skew}X\). The quotient perturbations of the polar coordinates are \(H,\ Y,\ D_q=D+\Lambda J-J\Lambda\). Since \(\dot J=0\), the transverse equations are
\[
\dot H=-4H,\qquad \dot D_q=2(H\Lambda+\Lambda H-D_q),\qquad
\dot Y_{ij}=2\big(B_{jj}/\Lambda_{ii}-1\big)Y_{ij}.
\]
Every transverse eigenvalue is strictly negative by the eigengap. The remaining directions are the skew rotations tangent to the equilibrium orbit. Smooth dependence on both \(A\) and \(\tau\), the explicit equilibrium frame from Step 2, and the same quadratic Lyapunov estimate give a uniform attracting ellipsoid with integrable angular speed. The compact-family and probability arguments now follow exactly as in Steps 1–2, using the published endpoint set convergence in place of the flat-top energy. In particular \(\mathcal B_*\) is open: it is the basin of this local attracting orbit, and finite-time entrance into its open tube is stable under perturbation of the initial state. This makes the probability statement measurable and allows the compact inner approximation of \(\mathcal B_*\).

## 4. Finite-time entry into the matrix cone

This estimate applies to arbitrary \(A\succ0\) and \(0<\tau<1/2\). Define \(C=WW^\top-2\tau M^2\), \(m_0=\lambda_{\min}(M_0)\), \(\delta=\lambda_{\min}(C(0)+2\tau m_0^2I)\), and \(b=2/\tau-4>0\). A direct substitution in the product rule gives
\[
\dot C+4C=4(1-2\tau)M^2 .
\]
The \(M\) equation gives \(M(t)\succeq e^{-t/\tau}M_0\). Thus \(\lambda_{\min}(M(t))\ge e^{-t/\tau}m_0\) and \(M(t)^2\succeq e^{-2t/\tau}m_0^2I\) by the scalar spectral bound. Integrate the equation for \(e^{4t}C\); since \(4(1-2\tau)/b=2\tau\), this yields
\[
C(t)\succeq e^{-4t}\big(\delta-2\tau m_0^2e^{-bt}\big)I.
\]
When \(\delta>0\), the trajectory satisfies \(C(t)\succeq0\) for every \(t\ge T\) in its interval of existence, with
\[
T=\max\{0,\ b^{-1}\log(2\tau m_0^2/\delta)\}.
\]
For example, when \(M_0=m_0I\) and \(W_0\) has full row rank, \(\delta=\sigma_{\min}(W_0)^2>0\); the strict condition also holds throughout an open neighborhood of that initial state. Following entry, congruence by \(M^{-1}\) gives \(FF^\top\succeq2\tau I\). Hence
\[
M(t)\succeq e^{-(t-T)/\tau} M(T)
+2\tau\lambda_{\min}(A)(1-e^{-(t-T)/\tau})I .
\]
The original paper's global-existence result for these equations makes the bounds valid at all indicated times. They give a positive lower spectral bound on \(M\) for this class of initial states. A general claim of a positive floor for all initial states would fail already for \(W_0=0\), which gives \(M(t)=e^{-t/\tau}M_0\).
