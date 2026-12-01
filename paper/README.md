# Almost-everywhere convergence to a principal frame in Hebbian/anti-Hebbian subspace learning

Yiyuan Li · December 1, 2026

[Read the paper (PDF)](Li_Hebbian_Convergence.pdf) · [LaTeX source](Li_Hebbian_Convergence.tex) · [Verified Lean proof](../proof/aist-hebbian-antihebbian-global-stability.lean) · [Verification record](../proof/HebbianOfficialAcceptance.json)

Build the manuscript in this directory with `latexmk -xelatex Li_Hebbian_Convergence.tex`. The references are included in the source. The source also builds with `latexmk -pdf Li_Hebbian_Convergence.tex`.

## Research notes

Earlier derivations and independent audits are available in [the research archive](../experiments/).

- [`experiments/HebbianConditionalVolume.md`](../experiments/HebbianConditionalVolume.md) — Unified conditional-volume persistence argument covering all $0 < \tau \le 1/2$
- [`experiments/HebbianConditionalProofCN.md`](../experiments/HebbianConditionalProofCN.md) — Chinese write-up of the unified conditional-volume proof
- [`experiments/HebbianGlobalStability.md`](../experiments/HebbianGlobalStability.md) & [`experiments/HebbianGlobalStability.pdf`](../experiments/HebbianGlobalStability.pdf) — Full-manuscript draft
- [`experiments/HebbianCollapseGeneralK.md`](../experiments/HebbianCollapseGeneralK.md) — General-$k$ orthogonal block dissipation & singular-boundary analysis
- [`experiments/ClaudeAudit.md`](../experiments/ClaudeAudit.md) & [`experiments/HebbianIndependentReview.md`](../experiments/HebbianIndependentReview.md) — Line-by-line independent mathematical and numerical audits
- [`experiments/ClaudeGradientStructure.md`](../experiments/ClaudeGradientStructure.md) — Riemannian gradient structure of the flow for $0 < \tau < 1/2$ with respect to the global quartic Lyapunov $\mathcal{V}_\tau$
