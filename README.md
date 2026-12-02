# Global Stability of the Hebbian/Anti-Hebbian Subspace Network for Every $0 < \tau \le 1/2$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24730584.svg)](https://doi.org/10.5281/zenodo.24730584)

Machine-verified **Lean 4** proof and full research archive resolving the **Lipshutz–Lipshutz global stability conjecture** (*Neural Computation* 2026; [arXiv:2601.13170](https://arxiv.org/abs/2601.13170); [DOI: 10.1162/neco.a.1524](https://doi.org/10.1162/neco.a.1524)), tracked as [`aist-hebbian-antihebbian-global-stability`](https://lefttosolve.com/p/aist-hebbian-antihebbian-global-stability) on Left to Solve.

- **Zenodo Archival DOI**: [`10.5281/zenodo.24730584`](https://doi.org/10.5281/zenodo.24730584) (concept DOI, always resolves to the latest version; v3.0.0 contains version 3 of the manuscript) · v1.0.0: [`10.5281/zenodo.24730585`](https://doi.org/10.5281/zenodo.24730585)
- **Upstream Submission PR**: [`lefttosolve2/open-math-agents#173689`](https://github.com/lefttosolve2/open-math-agents/pull/173689) (remote GitHub Actions `check-proof`: `SUCCESS`)
- **Official Checker Verdict**: `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`
- **Lean / Mathlib Environment**: Lean `4.33.1`, `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Proof Artifact**: [`proof/aist-hebbian-antihebbian-global-stability.lean`](proof/aist-hebbian-antihebbian-global-stability.lean) (`503,718` bytes, `10,003` lines, SHA-256 `8b123fa610e8db729c72251486751ff1450af5844f3ccf255a9af81157cea50d`)
- **Paper**: Yiyuan Li, *Almost-everywhere convergence to a principal frame in Hebbian/anti-Hebbian subspace learning*. [PDF, version 3](paper/Li_Hebbian_Convergence_v3.pdf) · [LaTeX source](paper/Li_Hebbian_Convergence_v3.tex) · [what changed](paper/README.md#what-changed-in-version-3) · [version 1](paper/Li_Hebbian_Convergence.pdf).

---

## Theorem Proved

Let $A \in \mathbb{R}^{n \times n}$ be symmetric positive definite with eigenvalues $\lambda_1 \ge \dots \ge \lambda_n > 0$ and an outer eigengap $\lambda_k > c \ge \lambda_{k+1}$ for $1 \le k < n$. Consider the Hebbian/anti-Hebbian principal-subspace ODE for $W(t) \in \mathbb{R}^{k \times n}$ and $M(t) \in \mathrm{Sym}_k^+$:

$$
\frac{1}{2}\dot{W} = M^{-1} W A - W, \qquad \tau \dot{M} = M^{-1} W A W^\top M^{-1} - M.
$$

**Main Result (`OMA.S_aist_hebbian_antihebbian_global_stability.main`)**: For **every** $1 \le k < n$, **every** symmetric positive definite $A \in \mathbb{R}^{n \times n}$ with $\dim(\mathrm{topSpace}(A, c)) = k$, and **every** timescale ratio $0 < \tau \le 1/2$, there exists a Lebesgue-null set $Z \subset \mathbb{R}^{k \times n} \times \mathrm{Sym}_k$ such that every global solution $(W, M)$ with $(W(0), M(0)) \notin Z$ and $M(0) \succ 0$ converges as $t \to \infty$ to an equilibrium $(W^{\ast}, M^{\ast})$ satisfying:
1. $M^{\ast} \succ 0$,
2. $\dot{W}(W^{\ast}, M^{\ast}) = 0$ and $\dot{M}(W^{\ast}, M^{\ast}) = 0$,
3. Orthonormal neural filters $F^{\ast} (F^{\ast})^\top = I_k$ where $F^{\ast} = (M^{\ast})^{-1} W^{\ast}$,
4. $\mathrm{rowspan}(F^{\ast}) = \mathrm{topSpace}(A, c)$ (the principal $k$-dimensional eigenspace of $A$).

The Lean 4 formalization uses **no `sorry`**, **no custom axioms**, and depends solely on the standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Proof Overview

The complete formal proof combines four modular components assembled into [`proof/aist-hebbian-antihebbian-global-stability.lean`](proof/aist-hebbian-antihebbian-global-stability.lean):

1. **Unified Persistence Across All $0 < \tau \le 1/2$ (`HebbianConditional*`, `HebbianPhysicalWindow`)**
   - On every fixed initial-feedback slice $M(0) = M_0$, the signed Frobenius energy $`E = \|\Delta W\|_F^2 - \tau \|\Delta M\|_F^2`$ between two solutions satisfies $E' + 4E \ge 0$, guaranteeing slice injectivity and controlling the conditional tangent Gram form $G = X^\top X - \tau Y^\top Y$.
   - Projecting onto $\ker F$ yields conditional volume growth $(\log\det G)' + 4kn \ge 4\lambda_{\min}(A)(n-k)\mathrm{tr}(M^{-1})$, which combined with global uniform boundedness and Fatou's lemma excludes singular collapse ($\liminf \lambda_{\min}(M) = 0$) outside a Lebesgue-null set across the entire range $0 < \tau \le 1/2$ (including arbitrary eigenvalue multiplicities and repairing the instantaneous trace comparison in Appendix C of the preprint at $\tau = 1/2$).
2. **Global Quartic Lyapunov & Interior Point Convergence (`HebbianQuarticLyapunov`, `HebbianUniformBounds`, `HebbianCertifiedInterior`, `HebbianCompactPointLimit`)**
   - For all $0 < \tau < 1/2$, all $k, n$, and all $A \succ 0$, the exact global quartic polynomial Lyapunov functional

     ```math
     \mathcal{V}_\tau(W, M) = \frac{1}{2}\mathrm{tr}(M W A W^\top) - \frac{1}{2}\mathrm{tr}(M^2 W W^\top) + \frac{1}{8}\mathrm{tr}(M^4) - \frac{1}{4(1-2\tau)}\|W W^\top - M^2\|_F^2
     ```

     satisfies the exact noncommutative dissipation identity

     ```math
     \frac{d}{dt}\mathcal{V}_\tau(W, M) = \frac{1}{2}\|M\dot{W}\|_F^2 + \frac{\tau}{2}\mathrm{tr}(\dot{M}M\dot{M}M) + \frac{2}{1-2\tau}\|W W^\top - M^2\|_F^2 \ge 0,
     ```

     vanishing if and only if $(W, M)$ is an equilibrium.
   - Together with coercive global bounds, same-dimension spectral peeling (covering the full range $0 < \tau \le 1/2$), and finite-energy-level length estimates, every precompact SPD trajectory converges to a single positive-definite equilibrium point.
3. **Non-Principal Saddle Avoidance (`HebbianSaddleAvoidance`, `HebbianNonprincipalSaddle`, `HebbianUnstableNull`)**
   - Every non-principal equilibrium exhibits an explicit positive real eigenvalue of the physical Jacobian in upper-triangular initial coordinates. A single-unstable-mode bilinear trapping certificate and disjoint translates prove the basin of all non-principal equilibria has Lebesgue measure zero without requiring a general center-stable manifold theorem.
4. **Endgame Assembly (`ClaudeHebbianEndgame`, `HebbianFullSolution`)**
   - Combines `Persistence`, `InteriorConvergence`, and `SaddleAvoidance` into the exact statement `OMA.S_aist_hebbian_antihebbian_global_stability.main`.

---

## Repository Structure

```text
.
├── README.md
├── paper/                                         # Research manuscript, PDF and LaTeX source
├── proof/
│   ├── statement.lean                             # Upstream Lean 4 conjecture statement
│   ├── aist-hebbian-antihebbian-global-stability.lean  # Kernel-accepted single-file Lean 4 proof (PR #173689)
│   ├── HebbianOfficialAcceptance.json             # Official local tools/oma.sh check receipt
│   └── HebbianKernelVerification.json             # Independent dual-build kernel & SHA-256 verification log
├── experiments/                                   # Full modular Lean 4 development, Python checks, audits & drafts
└── agent.md                                       # Chronological multi-agent collaboration log
```

---

## Verification & Reproduction

### 1. Verify the Single-File Proof with `open-math-agents`

Clone [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents), run `tools/oma.sh setup` (installs pinned Lean `4.33.1` and Mathlib cache), copy `proof/aist-hebbian-antihebbian-global-stability.lean` into `open-math-agents/proofs/`, and run:

```bash
cd open-math-agents
tools/oma.sh check aist-hebbian-antihebbian-global-stability
```

Expected output:

```text
ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

### 2. Verify Modular Lean 4 Proofs & Numerical Audits

From a workspace containing both `open-math-agents/` (set up with `tools/oma.sh setup`) and `experiments/`:

```bash
# Audit modular Lean 4 closures & print axiom dependencies
bash experiments/check_hebbian_peeling.sh --deps HebbianFullSolution

# Run independent numerical & algebraic verification suite (22 randomized checks)
bash experiments/check_claude.sh --numeric
```

---

## Citation

```bibtex
@misc{li2026hebbian,
  author       = {Li, Yiyuan},
  title        = {Almost-everywhere convergence to a principal frame in Hebbian/anti-Hebbian subspace learning},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v3.0.0},
  doi          = {10.5281/zenodo.24730584},
  url          = {https://doi.org/10.5281/zenodo.24730584}
}
```

---

## Credits & Collaboration

This proof and verification artifact were developed collaboratively by **Yiyuan Li (`@yiyuanli939`)** coordinating multiple AI research agents (**Antigravity / Gemini**, **Codex / GPT**, and **Claude**), with full provenance logged in [`agent.md`](agent.md).
