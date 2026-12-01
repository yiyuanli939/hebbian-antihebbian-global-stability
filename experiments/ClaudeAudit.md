# Independent audit of the all-rank manuscript · Claude · 2026-12-01

Subject: `HebbianGlobalStability.md` as it stood at 13:52 (Parts I–III and the Appendix).
This is a third reading, independent of the Codex and Gemini sessions. It is not a platform verdict. Update 15:31: the official target has since been proved and submitted; the last addendum records my independent check of the submitted file and of the persistence argument it uses.

## Outcome

- I re-derived every displayed identity and estimate of Parts I, II.1–II.6, III and the Appendix by hand and found no error and no missing step at that level.
- Twenty-two randomized numerical checks pass (`claude_audit_checks.py`, table below): twelve on the manuscript's formulas, three on the quartic energy that appeared later in the session, two on its gradient structure, two on the second endpoint proof, three on the conditional-volume persistence proof.
- The submitted proof file (SHA-256 `8b123fa6…`) passes `tools/lint.py` and a strict compile with a root-qualified statement guard in a separate directory; `OMA.solution` depends on `propext`, `Classical.choice`, `Quot.sound` only (last addendum).
- `HebbianEndpointJointVolume.md` (the second endpoint proof, with density $\det N$) was read line by line; no error found (addendum below).
- The 13:52 manuscript leans on three cited theorems. One of them, the stable fibration used for the single-point limit, is not needed: the project's own `HebbianIntegrablePhase.md` (13:24, not cited by the manuscript) already proves the point limit directly, and `ClaudePointConvergence.md` gives a second direct proof with an exponential rate.
- `HebbianCollapseGeneralK.md`, Sections 3 to 7.1, was read line by line afterwards (addendum below); no error found.
- New structural fact, `ClaudeGradientStructure.md`: for $0<\tau<1/2$ the flow is the gradient flow of $\mathcal V_\tau$ for an explicit metric, so the Jacobian at every equilibrium is self-adjoint for a positive definite form.
- The last step of the official target is now kernel-checked: `ClaudeHebbianEndgame.lean` proves that convergence to a limit with $M_*\succ0$ and $M_*-cI\succ0$ yields all remaining conclusions of `main`, and packages `main` as a three-hypothesis reduction.

## What I re-derived by hand

| Section | Statement | Result |
|---|---|---|
| I.1 | $C'+4C=4(1-2\tau)M^2$; history formula for $G$ on complete bounded orbits; box $\ell I\preceq M\preceq hI$, $\ell^2I\preceq G\preceq h^2I$ | agrees; uses $1-2\tau\ge0$ exactly where expected |
| I.2 | $\dot B=2(\ell M^{-1}-I)B$; equality case gives $BB^\top=\ell^2P_U$ and the block splitting; constancy by uniqueness | agrees, including $B=0$ |
| I.3 | induction with one function $V_j$ on the whole chain-transitive set; equality set closed, invariant, finitely many values | agrees; the invariance of the equality set is what makes "strictly decreasing off it" hold along whole orbits |
| II.1 | barrier inequality $H'+2H\le\dots$; eigenvalue dichotomy $\liminf u\ge2\tau\ell$ or $u=O(e^{-2t})$; projector drift $O(e^{-t})$ | agrees |
| II.2 | frame equations, Sylvester series, $\dot Y=D^{-1}YL+R$ with $\|R\|\le C\|Y\|$; $\int_t^\infty\|f\|^2=O(e^{-2t})$ | agrees |
| II.3 | strict cone $XX^\top-2\tau B^2\succeq c_0I$; inertia $(n-r,r)$ of $S$; signed forms $V_\kappa$; $\|Y\|\le C\exp(-ce^{2t})$ | agrees; cyclicity of the trace is what removes the condition number of $D$ |
| II.4 | $e^{t/\tau}D\to D_\infty\succ0$; shadow orbit of the active block | agrees |
| II.5 | fast-time system, linearization at $d=0,f=0$, frame fibres and Fubini with saturated fibres | agrees |
| II.6 | $R'=FA$, $N'=FAF^\top$, constant $C$; divergence formula; Fatou argument | agrees |
| III, Appendix | $2\times2$ blocks, leakage eigenvalues, centre dimension | agrees |

## Numerical checks

Run `/usr/bin/python3 experiments/claude_audit_checks.py` (needs numpy and scipy; about 90 s). Latest run: 22 of 22 pass.

| Check | What is compared | Result |
|---|---|---|
| C1 | Part I and II.1 identities at 200 random states | residual $6\times10^{-14}$ |
| C2 | II.2 frame equations against the original field; Sylvester series | $7\times10^{-11}$; $1\times10^{-12}$ |
| C3 | II.5 fast-time field equals $d$ times the flow; spectrum at boundary points | relative $1\times10^{-10}$; 40 of 40 points have $q(n-r)$ unstable, $qr$ stable, the rest zero, eigenvalues equal to $2\gamma_j/p_i$ and $\lambda_j(2-1/\tau)/p_i$ |
| C4 | II.6 defect law at $\tau=1/2$; fibre divergence formula by finite differences | $1\times10^{-11}$; relative $9\times10^{-9}$ |
| C5 | Jacobian at 153 equilibria over all families of eight spectra, three values of $\tau$ | centre dimension = kernel dimension = family dimension; nonzero spectrum equals the Appendix prediction to $10^{-13}$; unstable directions exist exactly when an unselected eigenvalue exceeds a selected one |
| C6 | 192 random initial states, $(k,n)\in\{(1,3),(2,3),(2,5),(3,6)\}$, $\tau\in\{0.03,0.2,0.35,0.5\}$, repeated eigenvalues included | all reach a principal equilibrium; worst residual $6\times10^{-10}$ |
| C7 | collapse manifold $Y=0$: exact $e^{-t/\tau}$ decay on it; escape from $10^{-8}$ off it | on-manifold value matches the law within 0.1%; off-manifold orbits return above $2\tau\ell$ and reach the principal limit |
| C8 | centre part of the velocity is $O(|\text{velocity}|^2)$; orbits approaching saddle families | ratio at most $0.04$; decay rates match the linearization, single limit |
| C9 | derivative identities of $\mathcal V_\tau$ and of $H_a$ at 400 states (a quarter with $\operatorname{cond}M$ up to $10^4$); gradient at equilibria | relative error $2\times10^{-8}$ and $3\times10^{-8}$; gradient norm $2\times10^{-8}$; $\mathcal V_\tau=\tfrac18\sum\lambda^4$ over the selected eigenvalues |
| C10 | $\nabla\mathcal V_\tau=Gf$ with $G$ the matrix of the metric $B_z$, at 60 states; symmetry of $GJ$ at 87 equilibria | relative error $10^{-9}$, $G\succ0$; asymmetry $9\times10^{-16}$, spectrum of $J$ real, unstable count equals the number of positive Hessian directions |
| C11 | second endpoint proof: weighted divergence, the two square identities, the bound $\operatorname{div}_\rho V\ge dH+aHH'$, the secant identity, at 80 states | relative error $8\times10^{-10}$; identities to $10^{-11}$; the bound holds with margin at least $0.84$ in the samples |
| C12 | conditional-volume proof: two-solution balance at 200 pairs of states, its infinitesimal form, $\operatorname{tr}(B^*B)=(n-k)\operatorname{tr}M^{-1}$; along four real trajectories (one started next to the collapse manifold) $G\succeq e^{-4t}I$, the log-determinant inequality and the bound on $\lvert\det X\rvert$ | identities to $10^{-15}$; all three inequalities hold at 61 times on each trajectory |

The first run reported four failures. All four were defects of my script, not of the manuscript: an absolute tolerance on quantities carrying $D^{-1}$, an integrator error amplified by $e^{4t}$, test spectra without the outer eigengap (see remark 2), and round-off pushing an orbit off the collapse manifold in a rotated frame. The fixes are in the script and described in its comments.

## Remarks for the manuscript

1. **Notation.** In II.1 the letter $h$ is both $\lambda_{\max}(A)$ and a time increment.
2. **Where the eigengap enters Part III.** Without $\lambda_k>\lambda_{k+1}$ the top families have no unstable direction but are not isolated from each other: C5 shows `(3,2,2,1)` with $k=2$ has two families with zero unstable directions. The sentence "for a nonprincipal family some unselected eigenvalue exceeds a selected eigenvalue" is where the hypothesis `finrank (topSpace A c) = k` is used; it may be worth saying so.
3. **A slightly stronger statement in II.5.** By the congruence argument of II.3, the right factor $2A-AX^\top B^{-2}X/\tau$ has inertia $(n-r,r)$ at every boundary point with $XX^\top\succ2\tau B^2$, not only at active equilibria. The active equilibrium is needed for a different reason: to make the orbit converge to one boundary point, so that its tail stays in one chart.
4. **Cited theorems.** The proof depends on (a) Benaïm's Lyapunov principle for chain-transitive sets, (b) a local centre-stable theorem with the trapping characterization, (c) the stable fibration and the stable manifold of a compact normally hyperbolic family (Hirsch–Pugh–Shub). (c) is avoidable: `HebbianIntegrablePhase.md` and `ClaudePointConvergence.md` each prove directly that every interior orbit converges to a point, and then Part III only needs (b) at individual saddle points, with a countable cover as in II.5. `HebbianCollapseGeneralK.md` already argues this way.
5. **Global existence.** The official statement assumes `IsSolution` on $[0,\infty)$, so the appeal to the original paper's Appendix A is not needed for the Lean target. Uniqueness for given initial data is needed, and follows from local Lipschitz continuity on $\{M\succ0\}$.

## The quartic energy (added 14:50)

While this audit was being written, `agent.md` recorded Gemini's energy

$$
\mathcal V_\tau=\tfrac12\operatorname{tr}(MWAW^\top)-\tfrac12\operatorname{tr}(M^2WW^\top)+\tfrac18\operatorname{tr}(M^4)-\frac{1}{4(1-2\tau)}\|WW^\top-M^2\|_F^2 ,\qquad0<\tau<\tfrac12 .
$$

I re-derived its derivative by hand, independently of the Lean file. Write $E=M^{-1}WA-W$, $R=M^{-1}SM^{-1}-M$, $D=WW^\top-M^2$, so $\dot W=2E$, $\tau\dot M=R$.

- The terms that differentiate $W$ give $2\operatorname{tr}(MEAW^\top)-2\operatorname{tr}(M^2EW^\top)$. Since $WA=ME+MW$, this is $2\|ME\|_F^2=\tfrac12\|M\dot W\|_F^2$.
- The terms that differentiate $M$ in the first three summands give $\tfrac12\operatorname{tr}\big(\dot M[S-MG-GM+M^3]\big)$ with $G=WW^\top$. Since $S=MRM+M^3$, this is $\tfrac\tau2\operatorname{tr}(\dot MM\dot MM)-\tfrac12\operatorname{tr}\big(\dot M(MD+DM)\big)$.
- $\dot D=-4D+(2-\tau^{-1})(RM+MR)$, so the last summand gives $\frac{2}{1-2\tau}\|D\|_F^2+\tfrac12\operatorname{tr}\big(\dot M(MD+DM)\big)$.

The cross terms cancel and

$$
\dot{\mathcal V}_\tau=\tfrac12\|M\dot W\|_F^2+\tfrac\tau2\operatorname{tr}(\dot MM\dot MM)+\frac{2}{1-2\tau}\|D\|_F^2\ \ge0 ,
$$

with equality exactly at equilibria. The same computation with a free coefficient $a$ reproduces the formula for $\dot H_a$ in `HebbianInteriorFiniteLength.md`. The gradient is $\nabla_W\mathcal V_\tau=M^2E-\frac{1}{1-2\tau}DW$, $\nabla_M\mathcal V_\tau=\tfrac12MRM+\frac{\tau}{1-2\tau}(MD+DM)$; it vanishes at every equilibrium, so critical points and equilibria coincide. C9 confirms all three statements numerically.

Consequence for this audit: for $0<\tau<1/2$ the interior statement of Part I (limit points of orbits with a compact positive-definite tail are equilibria) now has a second, shorter proof by this strict Lyapunov function, and the single-point limit has two independent proofs: the energy argument of `HebbianInteriorFiniteLength.md` and the splitting argument of `ClaudePointConvergence.md`. They use different inputs (an exact energy against normal hyperbolicity of the families), which is useful redundancy. The energy does not address the two null-set statements (approach to singular feedback, and saddle basins).

## Addendum: `HebbianCollapseGeneralK.md`, Sections 3 to 7.1 (read 14:58 to 15:08)

| Item | Result |
|---|---|
| Lemma 3.1 (frame equations, Sylvester series, tail bounds) | same as II.2; agrees (C2) |
| Lemma 4.1 (block dissipation identity) | agrees: each of the three squared norms of $\dot{\mathcal V}_\tau$ splits into its diagonal blocks plus twice the off-diagonal block |
| Proposition 4.2 ($\mathcal D_r(X,B)\to0$, limit set in one family) | agrees; uniform continuity uses that the forcing $UY$ is integrable |
| Lemma 4.3 (normal hyperbolicity) | agrees (C5); for $\tau<1/2$ real spectrum and semisimplicity also follow from the gradient structure |
| Lemma 4.4 (integrable-phase lemma) | agrees; the key estimate $\|D\pi\,V\|\le C\|v\|^2$ uses that the fibres of the tube are the hyperbolic subspaces |
| Proposition 5.1 (constant projectors, $\|Y\|\le Ce^{-ce^{2t}}$, $e^{t/\tau}D\to D_\infty$) | agrees |
| Proposition 6.1 (boundary Jacobian is zero outside the $f$-block) | agrees; I checked each first derivative, and C3 gives the spectrum |
| Lemma 6.2 (cone lemma) | agrees; it needs $a<b$, which holds with $a=1$ because the time-one linearization is block diagonal, the identity on the centre part and a contraction on the stable part in the stated norms |
| 6.4 (measurability, countable cover, lifted pullback, descent through saturated fibres) | agrees |
| 7.1 (interior convergence by $\mathcal V_\tau$ and Lemma 4.4; saddle basins by Lemma 6.2 at fixed points of the time-one map) | agrees; the unstable subspace used is the whole unstable spectral subspace and its complement is invariant, as the lemma needs |

I also checked the coercivity claim behind Proposition 1.2 in outline: $\tfrac12\operatorname{tr}(MS)\le\tfrac h2\operatorname{tr}(MG)$, and with $G=2\tau M^2+C$ the cubic term is dominated by $-\tfrac{1+4\tau}{8}\operatorname{tr}M^4$ and the cross term by $-a\|C\|^2$. I did not re-derive the explicit constant $C_0(k,h,\tau)$. Sections 1, 2 and 7.2 otherwise repeat material audited above or rely on the endpoint notes.

## Addendum: `HebbianEndpointJointVolume.md` (read 15:25 to 15:30)

This is the endpoint proof the current manuscript uses. It needs no outer eigengap.

| Step | Result |
|---|---|
| $\operatorname{div}_\rho V=H(\operatorname{tr}A-\operatorname{tr}Q)$ for $\rho=\det N$ | agrees. The trace of $Y\mapsto-N^{-1}YQ-QYN^{-1}$ on symmetric matrices is $-H\operatorname{tr}Q-\operatorname{tr}(N^{-1}Q)$, and the density cancels the last term (C11) |
| $I_n-T=(I_n-F^\top F)^2+F^\top SF$ and $k-\operatorname{tr}T=\operatorname{tr}((I_k-G)^2)+\operatorname{tr}(GS)$ | agree by expansion; $S=N^{-1}(aI-C)N^{-1}\succeq0$ needs $a\ge\|C\|$ |
| $\operatorname{tr}A-\operatorname{tr}Q+\operatorname{tr}(BQ)\ge\ell(n-k)$ and $H'=-\operatorname{tr}(N^{-2}Q)$, hence $\operatorname{div}_\rho V\ge dH+aHH'$ | agrees |
| polynomial bound on the weighted image volume, Fatou, $H\to0$ almost everywhere, $\liminf\lambda_{\min}M\ge\ell$ | agrees |
| secant identity $V(\hat z)-V(z)=B(z,\hat z)(\hat z-z)$ behind the flow derivative | agrees (C11) |

The finite-time measure bound and the cut-off construction at the end of that note were read but not checked in detail.

## Addendum: the submitted proof and its persistence argument (15:31)

**The file.** `open-math-agents/proofs/aist-hebbian-antihebbian-global-stability.lean`, 503,718 bytes, SHA-256 `8b123fa610e8db729c72251486751ff1450af5844f3ccf255a9af81157cea50d`, identical to the blob in commit `884ac3e095` on the branch behind pull request 173689. Checked here without touching the shared checker state:

- the statement module the proof compiles against is byte-identical to `statements/aist-hebbian-antihebbian-global-stability.lean`;
- the unmodified `tools/lint.py` returns `ok`;
- a copy with `example : type_of% @_root_.OMA.S_aist_hebbian_antihebbian_global_stability.main := _root_.OMA.solution` appended compiles under Lean 4.33.1 with `-DautoImplicit=false -DwarningAsError=true`;
- `#print axioms OMA.solution` lists `propext`, `Classical.choice`, `Quot.sound`.

Reproduce with `bash experiments/check_claude.sh --official`.

**The persistence argument** (`HebbianConditionalProofCN.md`, Codex) replaces the whole boundary analysis of Part II. I re-derived each step:

| Step | Result |
|---|---|
| Two solutions, $X,Y,D$ the differences of $W,M,F$: $E=\|X\|^2-\tau\|Y\|^2$ satisfies $E'+4E=4\operatorname{tr}(\bar MDAD^\top)+2(1-2\tau)\|Y\|^2\ge0$ | agrees. The two mixed terms are both $4\langle Y\bar F,DA\rangle$ and cancel; this is where $\tau\le1/2$ enters |
| Same initial feedback gives $\|X(t)\|\ge e^{-2t}\|X(0)\|$, so $W_0\mapsto W(t)$ is injective on each slice | agrees |
| Variational form: $G=X^*X-\tau Y^*Y$ has $G'+4G\succeq4\ell X^*B^*BX$ with $B(H)=M^{-1/2}H\Pi$, $\Pi$ the projector onto $\ker F$; $G\succeq e^{-4t}I$, $XG^{-1}X^*\succeq I$ | agrees; $F\Pi=0$ removes the feedback variation |
| $(\log\det G)'+4kn\ge4\ell(n-k)\operatorname{tr}M^{-1}$, hence $\lvert\det X(t)\rvert\ge\exp[-2knt+2\ell(n-k)\int_0^t\operatorname{tr}M^{-1}]$ | agrees; $\operatorname{tr}(B^*B)=\operatorname{rank}(\Pi)\operatorname{tr}M^{-1}$ |
| No eventual floor forces $\lambda_{\min}M\le\sqrt{K/\tau}\,e^{-2t}$ on a tail, so the determinant diverges along integer times | agrees (same dichotomy as II.1) |
| Change of variables for the injective map $(W_0,u_0)\mapsto(W(m),u_0)$, bounded image, Fatou | agrees; one null set serves every failing solution because the weight bound is per orbit |

It uses no eigengap and covers $0<\tau\le1/2$ at once. It makes the strict-range collapse analysis (manuscript II.1 to II.5 and `HebbianCollapseGeneralK.md`) and both endpoint volume proofs unnecessary for the theorem; those remain correct as far as I checked, and they say more about how a collapsing orbit behaves.

## What this audit does not cover

- The hypotheses of the cited theorems in (a) and (b) were read but not re-proved.
- Measurability of the sets $E_N$ in II.5 and of the bounded-$\nu_{\min}$ set in II.6 was read as stated.
- Numerical checks sample finitely many states; they test formulas, and C6–C8 are evidence about dynamics, not proofs.
- I did not re-run the other agents' Lean files; their `check_hebbian_peeling.sh` was running during this session.

## Lean files added in this session

`ClaudeFormEigenbasis.lean` (Mathlib only) is described in `ClaudeGradientStructure.md`.

`ClaudeHebbianEndgame.lean` compiles under the pinned Lean 4.33.1 with `-DautoImplicit=false -DwarningAsError=true`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only.

| Theorem | Content |
|---|---|
| `velocity_limit_eq_zero` | a convergent path on $[0,\infty)$ whose one-sided velocity converges has limiting velocity zero |
| `limit_is_equilibrium` | a limit of an official solution with $M_*\succ0$ satisfies `rhsW = 0` and `rhsM = 0` |
| `equilibrium_filter` | at an equilibrium $FA=MF$ and $FF^\top=1$ |
| `filter_rows_mem_topSpace` | if $FA=MF$ and $M-cI\succ0$, every row of $F$ lies in `topSpace A c` |
| `span_rows_eq_topSpace` | with $FF^\top=1$ and `finrank (topSpace A c) = k`, the row span equals `topSpace A c` |
| `endgame` | convergence to $(W_*,M_*)$ with $M_*\succ0$, $M_*-cI\succ0$ gives the four remaining conclusions of `main` |
| `main_of_parts` | `Persistence → InteriorConvergence → SaddleAvoidance → main` |

`ClaudeHebbianBridges.lean` (imports the file above; same compiler flags and axioms) adapts the interface to the shapes the other modules produce:

| Theorem | Content |
|---|---|
| `eigenvalue_gt_of_mem_topSpace` | a nonzero eigenvector of $A$ inside `topSpace A c` has eigenvalue above $c$ |
| `gap_of_span_eq_topSpace`, `gap_iff_span_eq_topSpace` | at an equilibrium, $M-cI\succ0$ is equivalent to `span (rows F) = topSpace A c` |
| `saddleAvoidance_of_span` | saddle avoidance stated with the row span (the form of `HebbianNonprincipalSaddle`) implies `SaddleAvoidance` |
| `posDef_limit_of_floor`, `interiorConvergence_of_weak` | the limit of a solution with a floor is positive definite, so interior convergence only has to produce a limit |
| `exists_null_of_ae` | an almost-everywhere statement gives the explicit null set |
| `main_of_weak_parts` | `Persistence → InteriorConvergenceWeak → SaddleAvoidanceSpan → main` |

To compile it, build `ClaudeHebbianEndgame.olean` into a directory on `LEAN_PATH` first, as `check_hebbian_peeling.sh` does for the other modules.

The three hypotheses are the manuscript's Part II, Part I plus the point limit, and Part III. When the endgame file was written (14:13) no other file in `experiments/` mentioned `topSpace`; the row-span lemmas of `HebbianEquilibriumCluster` appeared afterwards, and the bridges connect the two.

Everything in this section, the reduction draft and the numerical checks are reproduced by `bash experiments/check_claude.sh --numeric`.

`ClaudeReductionDraft.lean` is the same content in the exact shape the platform asks of `reductions/aist-hebbian-antihebbian-global-stability.R1.lean` (namespace `OMA.R_aist_hebbian_antihebbian_global_stability_R1`, `def H1 H2 H3 : Prop`, one `theorem main : H1 → H2 → H3 → type_of% @…main`, no other definitions, no `#` commands). In a temporary copy of the repository layout it passes `tools/lint.py` with no errors (hypothesis lengths 552, 507, 635 of 2000 allowed), and it compiles together with the statement guard that `tools/check.sh` appends, with the same three axioms. I did not run `oma.sh reduce`, did not place the file in `open-math-agents/`, and did not open a pull request: whether to file it, given the two open R1 pull requests from other handles, is the lead's call.
