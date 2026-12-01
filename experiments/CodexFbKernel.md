# Exact derivative of Gemini’s quadratic-gap candidate

This calculation uses the definition in `test_Fb_lyapunov.py`. All assertions below are algebraic or follow by differentiating the original ODE. The matrix differentiation and general theorems are mathematical proofs. The exact matrix-product evaluation for the rational witness below is independently checked by [CodexFbWitness.lean](CodexFbWitness.lean) in Lean 4.33.1, with only propext, Classical.choice, and Quot.sound.

## The moment multiplying kernel

Let H=M⁻¹, G=WWᵀ, S=WAWᵀ, Q=WA²Wᵀ and T=S^(1/3). Assume full row rank when applying the matrix derivative. Write

    F_b = (3/2)tr(T²) − tr G − (b/2)||M−T||²_F.

In an orthonormal T-eigenbasis, define the self-adjoint linear operator

    D_T(E)_ij = E_ij/(t_i² + t_i t_j + t_j²).

Differentiating T³=S gives T²T' + TT'T + T'T² = S'. Its unique solution is T'=D_T(S'), including when some t_i coincide. Differentiating the first energy term gives tr(T⁻¹ S'). This follows directly from the diagonal entries of the same formula. Thus the complete derivative with respect to S is K_b=T⁻¹+b D_T(M−T). Equivalently,

    K_b = (1−b/3)T⁻¹ + b D_T(M).

From W'=2(HWA−W) and τM'=HSH−M one obtains S'=2(HQ+QH−2S) and (tr G)'=4tr(HS−G). Substitution yields

    F_b' = tr(Q H_b) + 4tr G − 4tr[S(K_b+H)]
           + (b/τ)tr[(M−T)(M−HSH)],
    H_b = 2(K_b H + H K_b).

In particular, the gap term involving T' contributes to the coefficient of Q. Dropping this term would change the candidate being tested.

## One output with any number of input channels

For k=1 write t=(wAwᵀ)^(1/3)>0, m=M, r=m/t and p=2(t⁻¹ wA−w). For b=3 one has K₃=m/t², so H₃=4/t². Collecting all four terms of the derivative gives the exact sum

    F₃' = ||p||² + t²(r−1)²/r · [(3/τ)(r+1+1/r)−4].

Indeed ||p||²=4Q/t²+4G−8t², and the remaining terms are −4t²(r−1)²/r plus (3/τ)t²(r−1)²(r²+r+1)/r². No identity relating Q and S other than their definitions was used. Hence the derivation applies to every n and every SPD A.

For 0<τ≤9/4, r+1+1/r≥3 gives F₃'≥0. If r≠1 the second term is strictly positive even at τ=9/4. When r=1, equality requires p=0, precisely the equilibrium conditions. If w=0 then the entire solution has w=0, m'=−m/τ and F₃'=3m²/τ>0. This last assertion concerns the derivative along the unique ODE solution; a Fréchet derivative of the full candidate at w=0 is unnecessary. The parameter threshold is sharp as a global derivative assertion: choose a unit input eigenvector e with eigenvalue λ and w=λeᵀ, which gives t=λ and p=0. If τ>9/4, every sufficiently small nonzero perturbation of r about 1 makes the derivative strictly negative.

## Commuting M and T for any output dimension

At any state with M and T commuting, let m_i,t_i be their positive simultaneous eigenvalues and r_i=m_i/t_i. The same calculation gives

    F₃' = ||2(T⁻¹WA−W)||²_F
           + Σ_i t_i²(r_i−1)²/r_i · [(3/τ)(r_i+1+1/r_i)−4].

Here Q and W need not be diagonal. This proves the same sign and equality statements at all commuting full-rank states. Commutativity at one instant does not imply its preservation under the ODE.

## A single rational counterexample for every b ≥ 0

Take k=2, n=3, τ=1/2 and the following matrices:

    M = [[6,2],[2,1]],             W = [[6,2,0],[2,1,0]],
    A = [[129/4,−131/2,140], [−131/2,134,−210], [140,−210,12000]].

The full endpoint identity G=M² holds. In particular FFᵀ=I for the filter F=M⁻¹W. Direct multiplication gives

    H = [[1/2,−1],[−1,3]],          S = diag(125,1),    T = diag(5,1),
    G = [[40,14],[14,5]],           HSH = [[129/4,−131/2],[−131/2,134]],
    Q = [[783725/4,57925/2],[57925/2,4910]],
    K_b = [[1/5+b/75, 2b/31],[2b/31,1]].

The upper 2×2 principal block of A is HSH, which is positive definite. Its Schur complement is 28444/5, so A is positive definite. Its compression to coordinates 1 and 3 is strictly larger than I. The Rayleigh quotient on (2,1,0) is 1/5, hence λ₂(A)>1>λ₃(A). The smallest eigenvalue of M is (7−√41)/2>1/5, and its largest is less than 7, far below λmax(A)≥12000. Thus M and G^(1/2) obey the compact spectral box. In addition, tr(A)=48665/4 and tr(A⁻¹)=309013/28444, giving κ(A)≤tr(A)tr(A⁻¹)<132174.

Substitution in the exact derivative gives

    F_b' = −3827/2 − (666789/31)b.

Thus a single gapped input produces a strictly decreasing F_b at this state for *every* nonnegative scalar weight b. The example satisfies the endpoint Gram identity and spectral box, not merely the weaker cone inequality. Membership of this state in a compact invariant set has not been asserted. Its instantaneous derivative refutes global monotonicity of F_b and any proof using only those pointwise constraints; it does not refute almost-everywhere convergence of the flow.

## Why the noncommuting obstruction persists

This obstruction is not special to the chosen weight or input. Fix any real b, let T=diag(t₁,t₂) with distinct positive entries, and set u=(1,1)ᵀ. At the limiting matrix M₀=suuᵀ the difference between the two entries of K_b u is

    (1−b/3)(1/t₁−1/t₂) + (bs/3)(1/t₁²−1/t₂²).

For some s>0 this is nonzero. In a basis with first vector parallel to u, the anticommutator M₀K_b+K_bM₀ has determinant strictly less than zero: its lower right entry vanishes and its off-diagonal entry is nonzero. Negative determinant persists at M=M₀+εI for all sufficiently small ε>0. The congruence M(K_bH+HK_b)M=MK_b+K_bM then gives a vector v with vᵀH_bv<0.

Set W=[M|0] and choose a block input covariance

    A_N = [[H T³ H, N H v], [N vᵀ H, 1+αN²]],
    α > vᵀT^(−3)v.

Its Schur complement is positive. It gives G=M² and S=T³ for all N, whereas Q=T³H²T³+N²vvᵀ. Therefore F_b' tends to minus infinity as N increases with τ fixed. An outer eigengap can also be arranged: C=HT³H has distinct eigenvalues (its off-diagonal entry is nonzero), and for α sufficiently large so does C−(Hv)(Hv)ᵀ/α. Via the Schur determinant formula the two bounded eigenvalues of A_N converge to those of the latter matrix while the third goes to infinity. This family isolates the sign change in the kernel multiplying Q.
