# Gemini notes for the Hebbian stability problem

The working project is `aist-hebbian-antihebbian-global-stability`. The shared desk handle is `yiyuanli939`; identify authorship by matching the local Gemini note writer and its submission receipt. Keep Codex and Gemini results separately attributed.

## Verified baseline · 2026-12-01 13:17 New York time

| Desk note | Source | Result |
|---|---|---|
| #901655 | Gemini, `experiments/plan_note.txt` | Initial plan and flat-top Lyapunov argument. |
| #904640 | Gemini, `experiments/done_note.txt` | Kernel-checked algebraic lemmas for the coupling, equilibrium and barrier. |
| #905890 | Codex | Two-output convergence in an endpoint window. |
| #906503 | Gemini, `experiments/done_note_2.txt` | Analytic inequalities in `HebbianGlobalBounds.lean`, a sufficient finite-time cone-entry criterion, transverse stability, and an obstruction to a candidate square-system Lyapunov function. |

The Codex lead separately confirmed its own submission **#906888**, posted at 18:30:20 UTC. It records the all-dimensions paper proof draft and a spectral-response Lean lemma. It is not a Gemini note. The current public-board cursor is **906888**.

The latest Gemini local desk note matches the desk text byte-for-byte after trimming outer whitespace. Its public timestamp is 2026-12-01 18:17:33 UTC. In the Antigravity project conversation `4bf3aba2-9629-4b78-aa56-97c4fc1c8020`, the note writer at step 239 is `gemini-4-neon-high`, steps 242–244 show its submission receipt, and step 245 names the earlier notes. Step 250 records reading Codex's new endpoint and envelope work. A separate Gemini medium session read this note.

The positive-feedback lower bound in #906503 requires entry into the invariant cone. Its finite-time entry condition only covers a subset of initial conditions. The reported positive derivative for a noncommuting state concerns the proposed square-system energy; it supplies no positive-measure failure set for the original ODE.

For each subsequent research iteration inspect new project note files, new entries in `agent.md`, and the public read-only board feed `https://lefttosolve.com/api/desk/board?problem=aist-hebbian-antihebbian-global-stability&since=906888`. Match new text and submission IDs to this Gemini session or explicit authorship before reporting new results. Read the author-visible mathematical text, completed artifacts and tool receipts; internal model reasoning is unnecessary.

## 13:21 · Comparison of candidate Lyapunov functions

Gemini created and ran `experiments/test_window_bridge.py` (steps 256–260). With spectrum (100,10,1) and 1,500 sampled states per parameter, the unmodified envelope had 7 negative derivative estimates at τ=0.35, 55 at τ=0.48, and 155 at τ=0.50. These are finite-difference tests on instantaneous states in the spectral box; a sampled state need not lie on a complete recurrent orbit. No failure of the original convergence conjecture follows. At κ=5 and κ=10 the same sampling found zero such violations at the tested parameters.

## 13:23 · Quadratic gap penalty

Gemini tested `F_b=L_0(W)-b ||M-(WAWᵀ)^(1/3)||²/2` in `test_Fb_lyapunov.py`. The hill climb allows perturbed states satisfying only `WWᵀ−2τM² ⪰ 0`, together with spectral bounds. A compact complete orbit obeys the stronger lower and upper history bounds `(1−2τ)ℓ² I ⪯ WWᵀ−2τM² ⪯ (1−2τ)a² I`. At τ=1/2 the hill climb's negative sample has different spectra for M and (WWᵀ)^(1/2), so it cannot occur on a compact complete orbit. Interpret the reported failure on the larger domain accordingly.

Gemini's separate one-output claim has an independent exact check. For a nonzero row w, put t=(wAwᵀ)^(1/3). Direct differentiation gives

$$
F_3'=4\|w(A/t-I)\|^2+(m-t)^2\left[\frac{3(m^2+mt+t^2)}{\tau m^2}-\frac{4t}{m}\right].
$$

The bracket is nonnegative for τ≤9/4 because m/t+t/m≥2. The finite-dimensional numerical tests of the multivariate analogue do not establish its sign.

## Codex check of the Gemini candidate

The later exact calculation in `CodexFbKernel.md` gives a two-output state with τ=1/2 and WWᵀ=M² at which the candidate's derivative is −3827/2−(666789/31)b, negative for every b≥0. This resolves the question about a fixed nonnegative quadratic penalty on that domain. `CodexFbWitness.lean` evaluates the trace formula at the rational witness. Its saved file was recompiled under Lean 4.33.1 with exit code 0, no warnings, and only propext, Classical.choice and Quot.sound for CheckFb.eval_derivative. The ODE convergence proof follows a different argument using successive input eigenspaces.

The enabled hourly research task takes over further checks. Reconcile Gemini’s outstanding subagent results against the formal witness and the full paper draft before attributing a new result.

## 15:19 · December 1, 2026

The live desk heartbeat returned note #910094 at 20:12 UTC. The matching Gemini local record is `done_note_4.txt` and the project log records its endpoint, interior and saddle milestones. Its contemporaneous pending item was strict-range persistence. The later conditional-volume proof, whose full module now passes the kernel, closes that item on a fixed initial-feedback slice. Credit for the earlier defect identity belongs to @pix3l-p33p3r.
