# Almost-everywhere convergence to a principal frame in Hebbian/anti-Hebbian subspace learning

Yiyuan Li · December 1, 2026 · version 3

[Read the paper (PDF)](Li_Hebbian_Convergence_v3.pdf) · [LaTeX source](Li_Hebbian_Convergence_v3.tex) · [Figure script](make_figures.py) · [Verified Lean proof](../proof/aist-hebbian-antihebbian-global-stability.lean) · [Verification record](../proof/HebbianOfficialAcceptance.json)

The first version is kept for reference: [PDF](Li_Hebbian_Convergence.pdf) · [LaTeX source](Li_Hebbian_Convergence.tex).

## What changed in version 3

The main theorem and its proof (Sections 2 to 5) are the same as before. The changes are:

- **Introduction.** It now explains the network, states what was known (Pehlevan–Sengupta–Chklovskii 2018 for the ODE and linear stability, Lipshutz–Lipshutz 2026 for τ = 1/2 and the conjecture), says why τ < 1/2 is harder, and outlines the proof as three obstructions and the tool that removes each.
- **New Section 6, on τ > 1/2.** The principal equilibria are linearly stable exactly for τ ≤ τ\*(A) = 1/2 + min λᵢλⱼ/(λᵢ − λⱼ)² (Lemma 6.1). For τ > τ\*(A), almost no solution converges to a principal equilibrium (Proposition 6.2). For every τ > 1/2 there are explicit rotating-wave solutions with angular frequency √(τ − 1/2)/τ (Proposition 6.3). Version 2 mentioned such limit cycles in one sentence without a statement or proof.
- **Figures.** All six were redone. Figure 1 shows the network, convergence for τ ≤ 1/2 and a rotating wave for τ > 1/2. Figure 2 compares the phase portraits at τ = 1/2 and τ = 0.2. Figure 3 is the structure of the proof. Figures 4 and 5 show the collapse dichotomy, the quartic energy and the slice Jacobian on a family of solutions that start closer and closer to the collapsing set. Figure 6 is a stability map in the (λ₁/λ₂, τ) plane from 5952 simulated solutions.
- **Corrections.** The proof of Lemma 5.1 now says why the projections onto row F and E_k commute, and the lemma states the eigengap hypothesis. A wrong phrase about the growth of the Jacobian ("faster than doubly exponentially") was removed.

## Building

```bash
latexmk -pdf Li_Hebbian_Convergence_v3.tex
```

`latexmk -xelatex` also works. The references are in the source.

To regenerate the figures (numpy, scipy, matplotlib and a LaTeX installation are needed):

```bash
python3 make_figures.py
```

Every curve is computed by integrating the ODE. The script also checks the formulas of Lemma 6.1 and Proposition 6.3 numerically (`python3 make_figures.py checks`). The stability map of Figure 6 takes a few minutes; its data are stored in `figures/fig6_map_data.npz` and reused, so delete that file to recompute it.

## Research notes

Earlier derivations and independent audits are available in [the research archive](../experiments/).

- [`experiments/HebbianConditionalVolume.md`](../experiments/HebbianConditionalVolume.md) — Unified conditional-volume persistence argument covering all $0 < \tau \le 1/2$
- [`experiments/HebbianConditionalProofCN.md`](../experiments/HebbianConditionalProofCN.md) — Chinese write-up of the unified conditional-volume proof
- [`experiments/HebbianGlobalStability.md`](../experiments/HebbianGlobalStability.md) & [`experiments/HebbianGlobalStability.pdf`](../experiments/HebbianGlobalStability.pdf) — Full-manuscript draft
- [`experiments/HebbianCollapseGeneralK.md`](../experiments/HebbianCollapseGeneralK.md) — General-$k$ orthogonal block dissipation & singular-boundary analysis
- [`experiments/ClaudeAudit.md`](../experiments/ClaudeAudit.md) & [`experiments/HebbianIndependentReview.md`](../experiments/HebbianIndependentReview.md) — Line-by-line independent mathematical and numerical audits
- [`experiments/ClaudeGradientStructure.md`](../experiments/ClaudeGradientStructure.md) — Riemannian gradient structure of the flow for $0 < \tau < 1/2$ with respect to the global quartic Lyapunov $\mathcal{V}_\tau$
