# Pointwise counterexamples to the proposed Hebbian envelope

For the fixed covariance $A=\operatorname{diag}(10^6,1,49)$, fixed $\tau=49/100$, and $k=2,n=3$, **every real $b$ admits an initial state with $\dot F_b<0$ satisfying the complete-orbit pointwise history bounds**. Two rational states suffice for all $b$. This excludes a proof of monotonicity from those bounds. The examples do not establish a negative derivative along a compact complete orbit, or disprove the PCA convergence conjecture.

Write $G=WW^\top$, $S=WAW^\top$, $T=S^{1/3}$ and $Q=\|M-T\|_F^2/2$. The proposed candidate is $F_b=L_0-bQ$, with $L_0=3\operatorname{tr}(T^2)/2-\operatorname{tr}(G)$. The pointwise bounds tested here consist of $I\preceq M\preceq aI$ and
$$2\tau M^2+(1-2\tau)I\preceq G\preceq 2\tau M^2+(1-2\tau)a^2I,$$
where $a=10^6$ and the least input eigenvalue is $1$. These imply both $I\preceq G\preceq a^2I$ and $G\succeq 2\tau M^2$.

## Two states for the same parameters

Let
$$R_d=\frac{1}{d^2+1}\begin{pmatrix}d^2-1&-2d\\2d&d^2-1\end{pmatrix}.$$

1. Set $M=\operatorname{diag}(13,630000)$ and $W=[\operatorname{diag}(560,630000)R_{500}\mid 0]$. Orthogonality of $R_{500}$ gives $G=\operatorname{diag}(560^2,630000^2)$ and
   $$(G-2\tau M^2)/(1-2\tau)=\operatorname{diag}(15671719,396900000000).$$
   All eigenvalue inequalities are strict. $M$ and $T$ do not commute because $S$ has a nonzero off-diagonal entry and $M$ has distinct eigenvalues. Integer interval arithmetic gives
   $$8253340774704.386\le\dot L_0\le8253340774704.387,\qquad
   62429741807423.588\le\dot Q\le62429741807423.589.$$
   Thus $\dot F_b<0$ whenever $b\ge 133/1000$. At $b=1/2$ the derivative lies in $[-22961530129007.408,-22961530129007.407]$.

2. Set $M=\operatorname{diag}(36,1)$ and
   $$W=\begin{pmatrix}0&0&512/7\\0&1&0\end{pmatrix}.$$
   Then $(G-2\tau M^2)/(1-2\tau)=\operatorname{diag}(9995504/49,1)$. The first row forms a scalar subsystem with $t=(49(512/7)^2)^{1/3}=64$ and the second row is at equilibrium. Exact differentiation gives
   $$\dot L_0=-266240/147,\qquad \dot Q=-699712/81.$$
   Hence $\dot F_b<0$ for every $b<8640/41209$, including $b=133/1000$.

Since $133/1000<8640/41209$, these two domains cover $\mathbb R$. Both states also give $k=3,n=4$ examples with the same derivatives. Append an input eigenvalue $7$ and take $M'=\operatorname{diag}(M,7)$, $W'=\operatorname{diag}(W,7)$ using rectangular block diagonal notation. The added block has zero velocity and satisfies the history bounds. The eigenvalues in descending order are $10^6,49,7,1$, so the third-to-fourth spectral gap is positive.

## Endpoint example

For $\tau=1/2$ take $A=\operatorname{diag}(10^5,1,49)$, $M=\operatorname{diag}(40,10000)$ and $W=[MR_{140}\mid 0]$. Then $G=M^2$ exactly. The certified ratio satisfies
$$0.481211096999\le\dot L_0/\dot Q\le0.481211097000,\qquad \dot Q>0.$$
Consequently $\dot F_b<0$ throughout $[1/2,2]$ and for every larger $b$. The derivative at $b=1/2$ is in $[-75789238.2393,-75789238.2392]$. A smaller example with $A=\operatorname{diag}(1000,1,49)$, $M=\operatorname{diag}(4,160)$ and $W=[MR_{20}\mid0]$ gives $\dot F_3\in[-164193.9003,-164193.9002]$.

## Derivation and reproducibility

Put $V=2(M^{-1}WA-W)$ and $N=(M^{-1}SM^{-1}-M)/\tau$. Differentiating the trace spectral function gives
$$\dot L_0=2\langle T^{-1}WA-W,V\rangle_F,\qquad
\dot Q=\langle M-T,N-\dot T\rangle_F.$$
Writing $T=\sum_i t_iP_i$ and differentiating $T^3=S$ gives
$$\dot T=\sum_{i,j}\frac{P_i\,(VAW^\top+WAV^\top)\,P_j}{t_i^2+t_it_j+t_j^2}.$$
All displayed certified enclosures use precisely rational input and outward integer rounding on a $2^{-200}$ lattice. The two-dimensional spectral projectors use the quadratic formula for $s_+$, $s_-=\det(S)/s_+$ and $P_+=(S-s_-I)/(s_+-s_-)$. Each square or cube root is bracketed by taking the corresponding integer root of the scaled lower and upper endpoints. Run the standard-library certificate from the project root with

```sh
python3 experiments/CodexFbAdversarial.py
```

The targeted search for the first example used $M=\operatorname{diag}(m_i)$ and $W=[\operatorname{diag}(w_i)R_d\mid0]$ with $w_i^2=2\tau m_i^2+(1-2\tau)h_i^2$, $m_i,h_i\in[1,a]$. Minimizing $\dot L_0/\dot Q$ over positive $\dot Q$ at $a=10^6$ gave about $0.13052$ before rounding the input by hand. The certificate evaluates the rounded state afresh.

The companion CSV contains exploratory double-precision searches with five condition numbers $10^2$ through $10^6$, four values of $\tau$ and 1,200 independent states per dimension, parameter cell and sampling domain. The three samplers guarantee the cone alone, the two spectral boxes plus cone, and the boxes plus the history inequalities, respectively. They can generate overlapping sets of states. In the history sampler, the $k=2$ runs found 0, 5, 31, 198 values below $-10^{-7}$ at $b=1/2,1,2,3$ respectively; for $k=3$ the counts were 0, 0, 18, 103. The explicit witnesses resolve failures missed by this finite random scan. To reproduce the CSV with NumPy, run

```sh
python3 experiments/CodexFbAdversarial.py --scan --csv experiments/CodexFbAdversarial.csv
```
