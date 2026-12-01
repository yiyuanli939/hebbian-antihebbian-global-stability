# A Lyapunov function for the Hebbian flow when τκ(A) ≤ 2

Mathematical proof, 2026-12-01. Let A be a real symmetric positive definite covariance, with smallest and largest eigenvalues ℓ and a. Write κ = a/ℓ. The result applies to every output dimension k. Assume 0 < τ ≤ 1/2 throughout. All matrix inequalities below are in the Loewner order, and the inner product of real matrices is the Frobenius inner product.

**Result.** On every compact invariant set contained in the region M ≻ 0, the dynamics admit a strict Lyapunov function when τκ ≤ 2. Its derivative is strictly positive at every non-equilibrium state in that set. In particular, every relatively compact forward orbit whose omega-limit set lies in the positive definite region has only equilibria as limit points in this parameter window. This includes all 0 < τ ≤ 1/2 whenever κ ≤ 4. Global absence of singular-boundary accumulation, exclusion of attraction to nonprincipal equilibria outside a null set, and convergence of weights to a single point require additional arguments.

## Exact spectral bounds on complete trajectories

Write Γ = WWᵀ and B = Γ^{1/2}. For solutions of the original ODE, the Gram identity gives

    d/dt (Γ − 2τM²) = −4(Γ − 2τM²) + 4(1−2τ)M².

Let K be a compact invariant interior set, so every point lies on a bounded complete orbit in K. Integration from the infinite past yields

    Γ(t) = 2τ M(t)² + (1−2τ) ∫₀^∞ 4 exp(−4s) M(t−s)² ds.

The two nonnegative weights sum to one. If m₀ and m₁ are respectively the smallest and largest eigenvalues attained by M on K, then m₀>0 and m₀² I ≤ Γ ≤ m₁² I everywhere on K. At a state attaining m₀, fix a unit minimizing eigenvector v. The scalar vᵀM(t)v attains a two-sided minimum there because the orbit is complete. Its derivative is zero. With S = WAWᵀ and H=M⁻¹, the M equation gives

    m₀ = vᵀ H S H v ≥ ℓ vᵀ Γ v / m₀² ≥ ℓ.

At a state attaining m₁, its maximizing eigenvector likewise gives m₁ = vᵀHSHv ≤ a vᵀΓv/m₁² ≤ a. Consequently ℓI ≤ M,B ≤ aI on K. In particular S ≻ 0 and ℓ³I ≤ S ≤ a³I throughout K.

## The minimizing matrix and the derivative

Use the saddle function

    L(W,M) = tr(M⁻¹ S) + ½ tr(M²) − tr(WWᵀ).

The original equations read W' = ∇_W L and τ M' = −∇_M L. With W fixed and S ≻ 0, the first-order condition for M is M − M⁻¹ S M⁻¹ = 0, equivalent to M³ = S. The unique solution is T=S^{1/3}. It is the global minimum: along any symmetric direction V the second derivative in M is

    ||V||²_F + 2||M^(−1/2) V C^(1/2)||²_F,   C = H S H.

Define L₀(W) = L(W,T) = (3/2)tr(S^{2/3}) − tr(WWᵀ) and Φ(W,M) = 2L₀(W) − L(W,M). All are smooth locally around K, since S and M are positive definite. Set

    U = W' = 2(H W A − W),      G = ∇_M L = M − C,
    p = ∇ L₀(W) = 2(T⁻¹ W A − W).

The term involving the derivative of T vanishes in the derivative of L₀ by stationarity. Along the original ODE,

    Φ' = 2⟨p,U⟩ − ||U||²_F + ||G||²_F/τ
       = ||p||²_F − ||p−U||²_F + ||G||²_F/τ.

## A noncommutative matrix identity

Set Δ=M−T, K₀=T⁻¹, and P=(H−K₀)S^{1/2}. Two products with P are

    MP = −Δ K₀ S^{1/2},       TP = −Δ H S^{1/2}.

Since K₀ S K₀=T and H S H=C, cyclicity of trace gives

    ⟨T−C,Δ⟩ = tr S (K₀ Δ K₀ − H Δ H)
             = tr S [(K₀−H) Δ K₀ + H Δ (K₀−H)]
             = tr[Pᵀ(M+T)P].

Adding ||Δ||²_F and completing the square proves the identity

    tr[Pᵀ(M+T)P] + ||Δ−G/2||²_F = ||G||²_F/4.

Only cyclic invariance of the trace was used in the expansion; M and T may have different eigenvectors. On K, both M and T have eigenvalues at least ℓ, hence 2ℓ ||P||²_F ≤ ||G||²_F/4. Also A² ≤ a A, so

    ||p−U||²_F = 4 tr[(H−K₀) W A² Wᵀ (H−K₀)]
                ≤ 4a ||P||²_F ≤ (κ/2) ||G||²_F.

Consequently Φ' ≥ ||p||²_F + (1/τ−κ/2)||G||²_F. For τκ<2 this is strictly positive unless p=G=0, precisely an equilibrium because G=0 implies M=T and U=p.

**Equality at τκ=2.** If M≠T then P≠0 and tr[Pᵀ(M+T)P]>2ℓ||P||²_F. Indeed, equality would force every column of P into the common eigenspace E = ker(M−ℓI) ∩ ker(T−ℓI). For any y in E one has Pᵀy=S^{1/2}(H−K₀)y=0. Its range would then be both contained in and orthogonal to E, forcing P=0. This supplies strictness at the closed endpoint whenever G≠0. If G=0, Φ'=||p||²_F again.

## Consequence for compact omega-limit sets

The spectral box was established on the omega-limit set itself. To deduce the conclusion for a relatively compact forward orbit, apply the argument on its compact, internally chain transitive omega-limit set. At equilibrium F=M⁻¹W has orthonormal rows and spans an A-invariant subspace: the W equation gives FA=MF, the M equation gives FAFᵀ=M, and invertibility of M then gives FFᵀ=I. There Φ=L=½tr(M²), so only finitely many equilibrium values appear, namely sums of k squared covariance eigenvalues with multiplicity, divided by two.

If a point had Φ'>0, its orbit would cross a level strictly between its initial and a later Φ value, chosen away from those finitely many equilibrium values. Compactness gives a band around the level where Φ' is bounded below by a positive constant. Sufficiently small chain jumps separated by a fixed positive flow time cannot cross that band downwards, contradicting internal chain transitivity. Hence every point in the omega-limit set is an equilibrium. The same strict Lyapunov argument excludes any compact interior periodic orbit in the stated window.

## A limitation of a condition-number-free estimate

A proposed replacement of κ/2 by 2 based solely on the spectral box and forward-invariant cone fails. Even the full derivative Φ' can have the opposite sign at states satisfying those two constraints when κ is large. For instance let

    A = diag(257,4,1),     τ=1/4,     M=diag(4/3,4),
    W = [(√18/16,0,√2286/16); (0,4,0)].

Then B=diag(3,4), T=diag(3,4), and Γ−2τM² is positive definite. The second row is stationary. The first row of WA has squared norm 4653, giving ||p||²_F−||p−U||²_F=−4797/4 and ||G||²_F/τ=442225/576. Thus Φ'=−248543/576. This falsifies the sign test on those pointwise constraints. It does not produce a recurrent trajectory or require this particular state to belong to a compact invariant set.
