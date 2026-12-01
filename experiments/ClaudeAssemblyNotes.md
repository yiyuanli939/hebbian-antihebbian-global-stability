# Single-file assembly: constraints, audit and a dry run · Claude · 2026-12-01

The platform checks `proofs/aist-hebbian-antihebbian-global-stability.lean` as **one file**. The working proof is spread over more than a hundred modules in `experiments/` that import one another. This note records what the final file must satisfy, what the current modules would trip over, and a tool that does the concatenation.

## What `tools/lint.py` requires of the proof file

- First line `import OMAStatements.S_aist_hebbian_antihebbian_global_stability`; only `import Mathlib…` lines may follow. No import of a project module.
- Exactly one `theorem OMA.solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := …`, and no other use of the upstream declaration.
- At most **512 KiB of raw bytes**, comments included. A larger cap needs a line in `tools/large_proofs.txt` upstream, granted only when the smallest form of the proof is shown to be larger.
- No double-quote character. No `#` command. No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `attribute`, `meta`, `IO`, `prefix`, `postfix`, `infix`, nor any identifier beginning with `macro`, `syntax`, `elab`, `notation`.
- `@[…]` only as `@[simp]` or `@[local simp]`.
- `set_option` only for `maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`, with a numeric value and `in`.

## Tool

`claude_assemble.py` (plain `python3`, no dependencies):

```bash
python3 experiments/claude_assemble.py audit
```

```bash
python3 experiments/claude_assemble.py closure HebbianInteriorConclusion ClaudeHebbianBridges
```

```bash
python3 experiments/claude_assemble.py assemble <root modules> --final <Module.theorem> --out <file> --lint
```

`audit` applies the rules above to every module. `closure` lists the local import closure in dependency order with comment-stripped sizes. `assemble` writes the statement import, then each module of the closure with its imports and `#` commands removed and comments stripped, each wrapped in an anonymous `section … end` so that top-level `open` and `variable` do not leak into the next module, then `theorem OMA.solution : type_of% @… := <Module.theorem>`. `--lint` runs the real `tools/lint.py` on the result inside a temporary copy of the repository layout.

## Audit of the current modules (14:55)

- 112 modules, 1049 KiB comment-stripped in total.
- **One module would be rejected:** `HebbianOrbitFloors.lean` line 63 uses `set_option backward.isDefEq.respectTransparency false in`. It is on the interior chain (`HebbianInteriorConclusion` imports it through the spectral ladder). A replacement proof of `rayleigh_rhs` that needs no option is below; it was compiled inside the assembled closure of `HebbianOrbitFloors` with `-DautoImplicit=false -DwarningAsError=true`. I did not edit the module, because its SHA-256 is recorded in the existing audits.
- No module contains a double quote, a banned token or a disallowed attribute once `#print axioms` lines are dropped.
- Two namespaces are opened by two modules each (`HebbianCompleteHistory` in `HebbianCompleteHistory` and `HebbianCompleteHistoryODE`; `HebbianRankOneLimit` in `HebbianRankOneCore` and `HebbianRankOneLimit`). This is legal; it only matters if both files declare the same name.

## Size budget

| Root modules | Modules in closure | Stripped size | Share of 512 KiB |
|---|---|---|---|
| `HebbianInteriorConclusion` | 25 | 119 KiB | 23% |
| `HebbianAsymptoticRest` | 26 | 121 KiB | 24% |
| interior + saddle pullback and trapping + endpoint persistence + frame correction and energy length + `ClaudeHebbianBridges` | 49 | 266 KiB | 52% |
| `HebbianBarbalatEquilibria` alone | 1 | 80 KiB | 16% |

The strict-range persistence chain is not in the 49-module closure yet. `HebbianBarbalatEquilibria` (80 KiB), `HebbianUniformBounds` and `HebbianGlobalBounds` would add roughly 160 KiB if all three were pulled in. The cap is therefore a real constraint: prefer one bounded-orbit module and one interior module in the final closure, and check `closure` before adding a large dependency.

## Dry run

The 49-module closure above was assembled into one file of 267 KiB and compiled as a single file with the pinned Lean 4.33.1: no error, 17 s. This also shows that modules compiled against a few Mathlib modules still compile against all of Mathlib, and that the section wrapping keeps their `open` and `variable` lines apart. With the replacement below pasted in, the real `tools/lint.py` returns `ok` for that file (with a placeholder name after `OMA.solution :=`, since the three parts are not all proved).

For the closing step, the weakest interface is `ClaudeHebbianBridges.main_of_weak_parts : Persistence → InteriorConvergenceWeak → SaddleAvoidanceSpan → main`. The final module then only has to state the three parts as theorems and apply it.

## Status at 15:22: the target is reduced to `Persistence`, and the reduction fits

`HebbianCertifiedSaddles.main_of_persistence : ClaudeHebbianEndgame.Persistence → main` (Codex and Gemini, on top of the endgame interface) was checked here independently of their build: its whole import closure was concatenated into one file and compiled as a single file, and `#print axioms` on it lists only `propext`, `Classical.choice`, `Quot.sound`. So `InteriorConvergence` and `SaddleAvoidance` are proved, and the only remaining hypothesis is the almost-sure positive floor on the feedback matrix.

| Closure of | Modules | Stripped size | Share of 512 KiB |
|---|---|---|---|
| `HebbianCertifiedSaddles` (as imported today) | 68 | 422 KiB | 82% |
| the three modules `main_of_persistence` needs (`HebbianPhysicalSaddleCriterion`, `HebbianUnstableNull`, `HebbianCertifiedInterior`) | 62 | 401 KiB | 78% |
| `HebbianCertifiedInterior` alone | 53 | 351 KiB | 68% |
| the saddle part alone | 15 | 94 KiB | 18% |

The interior chain is two thirds of the cap before any of `Persistence` is included, so the unpruned submission would not fit.

## Pruning by actual dependencies

Module-level closure keeps every theorem of every imported module. Most modules contain theorems the final proof never uses. The pipeline below asks Lean which constants the closing theorem really depends on and drops the other theorems.

```bash
bash experiments/claude_prune.sh OUT.lean FINAL_THEOREM MODULE...
```

It assembles the closure, compiles it to an `.olean`, runs `claude_deps.lean4` (a 25-line Lean script that walks types and proof terms from `OMA.solution`), removes every `theorem`/`lemma` block that is not needed, recompiles the pruned file with `#print axioms`, and runs `tools/lint.py`. Definitions, instances, structures, `open`, `variable` and namespaces are always kept. A theorem whose short name occurs anywhere in the kept text is kept too: a lemma that `simp` applies by definitional unfolding leaves no trace in a proof term, and the first version of the pruner removed such a lemma (`translation_apply`) and broke the build.

Dry run on today's reduction, with `ClaudeRoot.reduced := HebbianCertifiedSaddles.main_of_persistence` as the closing theorem:

- 479 constants of the assembled file are needed; 96 theorems removed, 269 kept;
- 422 KiB becomes **310 KiB, 61% of the cap**;
- the pruned file compiles and `ClaudeRoot.reduced` has the three standard axioms;
- the lint's only complaint is the missing `OMA.solution`, as expected for a dry run.

That leaves about 200 KiB for `Persistence` and the closing module. If the final chain still exceeds the cap after pruning, the remaining route is a line in `tools/large_proofs.txt` upstream, which the maintainers grant when the smallest form of a proof is shown to be larger; the pruned size is the number to quote.

`claude_deps.lean4` imports `Lean` and is a local tool only. It has a different extension so that module globs and the lint audit do not pick it up.

## Replacement for `HebbianOrbitFloors.rayleigh_rhs`

Delete the `set_option … in` line and replace the theorem by:

```lean
private theorem rayleigh_rhs (φ : Flow ℝ X) (W : X → Matrix (Fin k) (Fin n) ℝ)
    (M : X → Matrix (Fin k) (Fin k) ℝ) {K : Set X} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x))))
    (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    {x : X} (hx : x ∈ K) (v : Fin k → ℝ) :
    HasDerivAt (fun s => v ⬝ᵥ (M (φ s (φ (-1) x)) *ᵥ v))
      (v ⬝ᵥ (rhsM τ A (W x) (M x) *ᵥ v)) 1 := by
  have h := (hsol _ (hInv _ hx (-1)) 1 (by norm_num)).2.2
  have he : φ 1 (φ (-1) x) = x := by rw [← φ.map_add]; simp
  beta_reduce at h
  rw [he] at h
  have h' : HasDerivWithinAt (fun s => (M (φ s (φ (-1) x)) : Fin k → Fin k → ℝ))
      (rhsM τ A (W x) (M x) : Fin k → Fin k → ℝ) (Ici 0) 1 := h
  have hentry : ∀ i j, HasDerivWithinAt (fun s => M (φ s (φ (-1) x)) i j)
      (rhsM τ A (W x) (M x) i j) (Ici 0) 1 :=
    fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h' i) j
  have hsum : HasDerivWithinAt (fun s => ∑ i, v i * ∑ j, M (φ s (φ (-1) x)) i j * v j)
      (∑ i, v i * ∑ j, rhsM τ A (W x) (M x) i j * v j) (Ici 0) 1 :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (HasDerivWithinAt.fun_sum fun j _ => (hentry i j).mul_const (v j)).const_mul (v i)
  exact HasDerivWithinAt.hasDerivAt (s := Ici 0) hsum (Ici_mem_nhds (by norm_num))
```

The statement is unchanged, so the two call sites in `orbit_boxes_of_attained_extrema` need no edit.
