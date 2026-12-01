# Persistence from volume on a fixed initial-feedback slice

Fix positive definite A, output dimension k < n, and 0 < τ ≤ 1/2. Initial time is zero. Use Frobenius inner products and independent symmetric feedback coordinates. The derivative inclusion at t=0 is one-sided.

## A two-solution identity in physical time

For two physical solutions, write X=W₂−W₁, Y=M₂−M₁, D=F₂−F₁, with Fᵢ=Mᵢ⁻¹Wᵢ. A bar denotes an arithmetic mean. Polarization gives X=M̄D+YF̄ and Δ(FAFᵀ)=DAF̄ᵀ+F̄ADᵀ. By symmetry of A and Y the feedback terms cancel exactly:
$$
E=\|X\|_F^2-\tau\|Y\|_F^2,\qquad
E'+4E=4\operatorname{tr}(\bar M D A D^\top)+2(1-2\tau)\|Y\|_F^2\ge0.
$$
For a common M₀, E(t)≥exp(−4t)‖X(0)‖². In particular the map W₀↦W(t) at fixed M₀ is injective, even though the final feedback varies.

## Conditional volume grows in every collapsing orbit

Along a single solution, let X(t) and Y(t) now be the linear maps from the whole kn-dimensional initial rectangular variation to the current rectangular and symmetric variations. X(0)=I and Y(0)=0. Symmetric variation is given its full Frobenius norm, with both off-diagonal entries counted. With adjoints in these metrics put G=X*X−τY*Y. Applying the infinitesimal identity to every vector shows G≥exp(−4t)I and X is an invertible square map. Also G≤X*X.

Let Π be orthogonal projection onto ker F(t), and ℓ>0 a lower spectral bound for A. For each initial variation u,
$$
\langle u,(G'+4G)u\rangle
\ge 4\ell\|M^{-1/2}(X u-(Y u)F)\Pi\|_F^2
=4\ell\|M^{-1/2}(X u)\Pi\|_F^2 .
$$
Indeed, the variation of F is M⁻¹(Xu−(Yu)F). The projection may vary with t; it is used at this single time and is never differentiated.

Put B(H)=M⁻¹/² H Π. Since G≤X*X and X is invertible, XG⁻¹X*≥I. Taking traces yields
$$
(\log\det G)' +4kn
\ge 4\ell\operatorname{tr}(BXG^{-1}X^*B^*)
\ge 4\ell\|B\|_{HS}^2
=4\ell\operatorname{rank}(\Pi)\operatorname{tr}M^{-1}
\ge 4\ell(n-k)\operatorname{tr}M^{-1}.
$$
There is no assumption that F misses a fixed input eigendirection or that M has a fixed eigenbasis. Moving modes are included in the trace. Since |det X| ≥ sqrt(det G),
$$
|\det D_{W_0}W(t)|\ge
 \exp\!\left(-2kn t+2\ell(n-k)\int_0^t\operatorname{tr}M(u)^{-1}\,du\right).
$$

## Integration in the original initial coordinates

On each compact patch K of original SPD initial data the physical weights are uniformly bounded, by the existing uniform physical bounds. On each slice M₀=constant and at any finite t the projected flow W₀↦W(t) is smooth on its domain and injective by the first identity. The change-of-variables theorem bounds the integral of |det X(t)| on the slice by the volume of a fixed rectangular box, independent of t. Integrate over the bounded feedback coordinates by Fubini. Equivalently use the map (W₀,u₀)↦(W(t),u₀); its full determinant is exactly det X(t), and it is injective.

By the ordered-eigenvalue splitting, a trajectory with no eventual positive feedback floor has λ_min(M(t))≤C exp(−2t) for all sufficiently large t. Thus the time average of tr M⁻¹ tends to infinity, and the conditional determinant tends to infinity even on integer times. Fatou on each compact initial patch excludes positive outer measure of bad initial data. The determinant growth condition defines a measurable superset, so measurability of the bad set itself is unnecessary. Compact exhaustion and the existing main_of_persistence then give the official conclusion. If using local flows, the same area argument works on the open finite-horizon existence domains; global solutions lie in all these domains.

The official single-file OMA.solution was accepted by the project checker on 2026-12-01. The signed-energy, conditional area and spectral escape arguments were connected to the original statement. The checked file is open-math-agents/proofs/aist-hebbian-antihebbian-global-stability.lean.

## A smaller formalization of the trace step

It suffices to keep one unit vector v∈ker F. Pick any unit output u and the unique initial variation a with X a = u vᵀ. Then aᵀGa≤1 and the filter variation satisfies (δF)v=M⁻¹u. Since A≥ℓ v vᵀ, the signed balance gives aᵀ(G'+4G)a ≥ 4ℓ uᵀM⁻¹u. The generalized Rayleigh inequality for any H≥0 and G>0 gives tr(G⁻¹H)≥aᵀHa whenever aᵀGa≤1: completing a square gives G⁻¹≥aaᵀ, and one takes the trace against H. Taking each standard basis vector u in turn and averaging gives the sufficient lower bound (4ℓ/k) tr M⁻¹. This version needs neither a differentiable kernel basis nor the rank of an orthoprojector.
