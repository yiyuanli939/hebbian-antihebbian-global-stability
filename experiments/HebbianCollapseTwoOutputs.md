# Almost-sure persistence of both recurrent eigenvalues

**Theorem.** Let \(k=2<n\), \(A\in\mathbb R^{n\times n}\) be symmetric positive definite, and \(0<\tau<1/2\). For Lebesgue-almost every \((W_0,M_0)\in\mathbb R^{2\times n}\times\mathrm{Sym}^{++}_2\), the solution of
\[
\dot W=2(M^{-1}WA-W),\qquad \tau\dot M=FAF^\top-M,\qquad F=M^{-1}W
\]
satisfies \(\liminf_{t\to\infty}\lambda_{\min}(M(t))\ge 2\tau\lambda_{\min}(A)\). All input eigenvalue multiplicities are allowed. The conclusion concerns persistence in the positive-definite region. Convergence to a leading-subspace equilibrium is a further dynamical question.

The proof below is analytical. It uses the local center-stable manifold theorem once, in the last section. An integrable angular-speed bound identifies a single direction in each limiting eigenspace.

## The two spectral branches

Write \(\ell=\lambda_{\min}(A)\), \(h=\lambda_{\max}(A)\). Global existence with \(M(t)\succ0\) follows from [Lipshutz and Lipshutz, Theorem 1](https://arxiv.org/html/2601.13170v1). Along a solution \(W,M\) are bounded. Indeed put \(G=\operatorname{tr}(WW^\top)\) and \(B=G-2\tau\operatorname{tr}(M^2)+2\tau\operatorname{tr}(M^3)/(3h)\). Substitution gives
\[
B'+2B\le(4-4\tau)\operatorname{tr}(M^2)
 -(2-4\tau/3)\operatorname{tr}(M^3)/h.
\]
Here \((G-2\tau\operatorname{tr}M^2)'=-4G+4\operatorname{tr}M^2\) and \(\operatorname{tr}(WAW^\top)\le hG\). The right-hand side is bounded above; the scalar cubic in \(B\) bounds the positive eigenvalues from above and is bounded from below, giving the asserted bounds.

We record the spectral dichotomy used below. Setting \(C=WW^\top-2\tau M^2\) gives \(C'+4C=4(1-2\tau)M^2\), so \(C(t)\succeq-K e^{-4t}I\), with \(K=\max(0,-\lambda_{\min}(C(0)))\). For any ordered eigenvalue \(u\) of \(M(t)\), testing the \(M\) equation on a unit eigenvector gives, almost everywhere,
\[
\tau u'\ge\ell(2\tau-Ke^{-4t}/u^2)-u.
\]
At a multiple eigenvalue the same lower bound holds for the entire compression of \(\dot M\) to that eigenspace, hence for every one-sided eigenvalue derivative. For \(K>0\), let \(b(t)=\sqrt{K/\tau}\,e^{-2t}\). At sufficiently late contacts \(u=b\) the right derivative of \(u-b\) is strictly positive. Once above \(b\), a downward crossing is impossible; integrating \(u'+u/\tau\ge\ell\) then bounds \(u\) away from zero. Substitution in the original inequality gives \(\liminf u\ge2\tau\ell\). If it never reaches the barrier on that tail, \(u=O(e^{-2t})\). For \(K=0\) the positive lower bound follows immediately.

Write \(a=\lambda_{\max}(M)\) and \(m=\lambda_{\min}(M)\). Discard the null initial set \(W_0=0\). In the input eigenbasis each initially nonzero column \(w\) remains nonzero and obeys \((\log\|w\|)'\ge2(\lambda/a-1)\), where \(\lambda>0\) is its input eigenvalue. If \(a\to0\), this would contradict bounded \(W\). Thus \(a\) is bounded away from zero on a tail. It remains to show that the initial states yielding the other branch \(m=O(e^{-2t})\) have measure zero. Assume that branch throughout the rest of the proof.

## Resolving the disappearing row

The gap \(a-m\) is uniformly positive on a tail. Choose a continuous oriented frame \(Q\in SO(2)\) with \(Q^\top M Q=\operatorname{diag}(a,m)\), and write \(Q^\top W=(x;y)\), where \(x,y\) are row vectors. Put \(f=y/m\), and let \(Q^\top\dot Q=\left(\begin{smallmatrix}0&-\omega\\\omega&0\end{smallmatrix}\right)\). Direct differentiation gives
\[
\omega=\frac{xAf^\top}{\tau a(a-m)},\quad
\dot x=2xA/a-2x+\omega mf,\quad
\dot y=2fA-2y-\omega x,\quad
\tau\dot a=xAx^\top/a^2-a,\quad
\tau\dot m=fAf^\top-m.
\]
Use a new time variable \(ds=dt/m\), which tends to infinity since \(m\) is bounded above. Subscripts \(s\) denote its derivative. The equations take the form
\[
\begin{aligned}
f_s&=fL-\big(fAf^\top/\tau+(2-1/\tau)m\big)f,&
L&=2A-Ax^\top x/[\tau a(a-m)],\\
m_s&=m(fAf^\top-m)/\tau,&\theta_s&=m\omega,\\
x_s&=m(2xA/a-2x+\omega mf),&
a_s&=m(xAx^\top/a^2-a)/\tau .
\end{aligned}
\]
Here \(\theta\) is a local angle coordinate for the frame. These equations extend smoothly to both signs of \(m\) near \(m=0,\ a>0\). Because \(a\) and the gap stay away from zero and \(x\) is bounded, \(L\) is bounded. Hence \((\|f\|^2)_s\le C\|f\|^2-(2\ell/\tau)\|f\|^4\) and \(f\) is bounded. In physical time the forcing \(e=\omega m f\) of the first row is therefore \(O(e^{-2t})\).

## Selecting one direction inside a repeated eigenspace

The pair \((x,a)\) stays in a compact subset of \(a>0\), and follows the rank-one equations
\[
\dot x=2xA/a-2x+e(t),\qquad \tau\dot a=xAx^\top/a^2-a .
\]
Every cluster point lies on a complete orbit of the unforced rank-one system inside the cluster set. Indeed, center time translates at a convergent sequence, extract a uniformly convergent subsequence on each bounded interval using bounded derivatives, and pass to the integral equations using \(e(t)\to0\). If a cluster point had \(x=0\), its forward orbit would have \(x=0,\ a(t)=a(0)e^{-t/\tau}\), contrary to the uniform lower bound on \(a\). Thus \(\|x\|\) is bounded away from zero on a tail.

The Rayleigh quotient \(R=xAx^\top/\|x\|^2\) satisfies
\[
\dot R=\frac4a\left(xA^2x^\top/\|x\|^2-R^2\right)+O(e^{-2t}).
\]
The nonnegative term has finite integral because \(R\) is bounded and the error is integrable. Thus \(R\) has a limit \(\lambda\). On each complete limiting orbit the quotient is constant and its unforced derivative is zero, so every limiting row belongs to \(E=\ker(A-\lambda I)\). In particular \(\lambda\) is an eigenvalue.

Let \(\Pi\) be the orthogonal projection onto \(E\). For \(z=x\Pi\), the lower bound on \(\|x\|\) and \(\|x(I-\Pi)\|\to0\) give \(\|z\|\ge c>0\) eventually. The equation
\[
\dot z=2(\lambda/a-1)z+e(t)\Pi
\]
shows \(\|(z/\|z\|)'\|\le\|e(t)\|/\|z\|=O(e^{-2t})\). Hence \(z/\|z\|\) tends to one unit row \(v^\top\in E\). This excludes unbounded angular drift within \(E\), including the isotropic case \(E=\mathbb R^n\).

On each complete limiting orbit \(x=r v^\top,\ r>0\). Set \(\xi=r/\lambda\), \(b=a/\lambda\). Its equations are \(\dot\xi=2(1/b-1)\xi,\ \tau\dot b=\xi^2/b^2-b\), and the energy
\[
U=\xi^2-\log(\xi^2)+4\tau(b^3/3-b^2/2+1/6)
\]
has derivative \(-4(b-1)^2(b^2+b+1)/b\). Both ends of the orbit are precompact in the positive quadrant. The alpha- and omega-limit sets are invariant; on each the energy is constant. They must have \(b=1,\xi=1\), the latter following from the \(b\) equation. Both energy limits coincide, forcing the whole orbit to be constant. Consequently \(a\to\lambda\) and \(x\to\lambda v^\top\) on the original solution.

## Convergence to a saddle of the extended equations

The matrix \(L\) tends to \(L_\infty=2A-(\lambda/\tau)vv^\top\). It is symmetric, with one negative eigenvalue \(\lambda(2-1/\tau)\) on \(v\) and positive spectrum on \(v^\perp\), including the other directions of \(E\). From \(m_s/m=(fAf^\top-m)/\tau\), with the origin of \(s\) on the tail,
\[
0\le\frac1s\int_0^s fAf^\top\,du
=\frac{\tau}{s}\log(m(s)/m(0))+\frac1s\int_0^s m\,du\longrightarrow0.
\]
The last assertion follows by an upper limsup since \(m\) is bounded above and tends to zero. Write \(h_1=fAf^\top/\tau+(2-1/\tau)m\), and \(g=f\exp(\int_0^s h_1\,du)\). Then \(g_s=gL(s)\), and \(\int_0^s h_1=o(s)\), so \(\|g\|\le C e^{o(s)}\).

For an elementary check, split \(g=(p,q)\) in the stable line and its orthogonal complement, and take \(d=\min|\operatorname{spec}L_\infty|>0\). Where \(\|L-L_\infty\|<d/8\), the cone \(\|q\|\ge|p|\) is forward invariant. On its nonzero boundary the derivative of \(\|q\|^2-p^2\) is strictly positive, and inside, \(d\|q\|/ds\ge(d/2)\|q\|\). Subexponential growth excludes this cone for a nonzero solution. Outside the cone \(d|p|/ds\le-(d/2)|p|\). Thus \(g\) decays exponentially in \(s\), as does \(f\). Finally \(|\theta_s|\le C m\|f\|\) is integrable, so \(Q\) tends to a single oriented frame.

## A null set after allowing all limit directions

Every collapsing solution converges in these extended coordinates to a fixed point with \(a=\lambda,\ x=\lambda v^\top,\ m=0,\ f=0\) and an arbitrary frame \(Q_*\). The possible endpoints form a finite union, over input eigenvalues, of a unit eigensphere times \(SO(2)\). This is a compact set even for repeated eigenvalues.

At each endpoint the \(f\)-block of the fast linearization is \(L_\infty\) and all other linear blocks vanish. In particular the derivatives of \(x_s,a_s\) with respect to \(m\) vanish by the rank-one equilibrium equations. The local time-one map has \(n-1\) expanding directions. By the local center-stable manifold theorem there is an open neighborhood \(V\) of that fixed point and a \(C^1\) submanifold of codimension \(n-1\) containing points whose forward time-one iterates stay in \(V\). The fast field is smooth on an open neighborhood extending through \(m=0\); it may be cut off outside a larger chart to construct this map. [Local theorem and trapping property, Theorem 7 in Lee et al.](https://proceedings.mlr.press/v49/lee16.pdf)

Take a finite subcover of the possible endpoints by these open neighborhoods. A convergent trajectory eventually stays in the neighborhood covering its endpoint, hence at some integer physical time \(N\) its lifted state belongs to the corresponding null submanifold: its entire later continuous fast-time orbit stays inside that neighborhood. There are finitely many submanifolds and countably many \(N\). On \(a>m>0\) the lifted coordinates map smoothly and locally diffeomorphically to \((W,M)\); the two choices of signs for the oriented frame cause no difficulty. The physical time-\(N\) map is also a smooth local diffeomorphism by uniqueness and local backward existence. Using countably many coordinate neighborhoods, the inverse images of the indicated null sets are null. Adding the discarded \(W_0=0\) set proves the theorem.
