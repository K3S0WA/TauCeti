# TauCeti#70406 — `pr/sub-ball-exterior-boundary-sum-r3` member review

Exact clean start: `cd078cc4917472ac9a19bc095b808d31c0e9b993`.
Exact upstream base: `47b8dff129a73cc13dc623c8148b27374112d02d`.
Final committed clean head: `8ef3d31a5b2f3a11139f8d67109652b4d123afa0`.

## Repair scope

The two r3 repair commits are `bde27d5d9a2cac4276a8b6fdba832b70e096edbf` and the final head. Against the clean start, only these files changed:

- `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean`: one generic off-collar chart and atlas, its source/target and four transition lemmas, manifold/inclusion/boundary/interior assembly, and the existing side API as a specialization.
- `TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean`: the exterior now consumes that generic atlas; the copied chart/transition/assembly proofs are deleted. Public declarations are in `Topology.IsOpenEmbedding`, use the required names, and the five diffeomorphism statements take `hk0`. The two application lemmas use explicit witnesses. The exterior interior formula and four import removals are included.
- `TauCeti/Geometry/Manifold/Boundary/Collar/Basic.lean`: only the required public `boundaryProj_collarDiffeomorph` simp lemma, stated in simp-normal form after scoped-lint feedback.

`BallExterior.lean` was not edited in r3. Its inherited +7/−5 diff remains in the exact PR scope and was included in verification. The accepted r2 ref still resolves to `35da391c373cdcbb2434f0ecb4a89000d5fbbc58`. No other source, ref, package, build output, worktree, or scratch directory was deleted or changed.

The exact-base PR diff is +971/−264 across four files. `BoundarySum.lean` is 574 lines. There are no library Consumer/Checks/Examples files, anonymous examples, `sorry`, new axioms, `native_decide`, or `set_option` declarations. The required comments and simp attributes are present.

## Exact-head gate

All commands used the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`, one build/replay at a time. Final build/replay start readings were 19 GiB free, and the final reading was 19 GiB; no check started below 15 GiB or fell below 10 GiB.

- **Changed-module build:** four named modules in one `--wfail` build, 11,998 jobs, **pass** (`final-build-8ef3d31.log`).
- **Warning-fatal source replays:** all four exact changed sources, **pass** (`final-replay-*.log`).
- **Exact-base scoped lint:** **pass**, +971/−264, 235 declarations, 15 documentation checks, 13 environment linters, no findings (`lint-8ef3d31.log`). The normalized collar projection statement resolved the sole `simpNF` finding from the preceding run.
- **Native LocalAxioms:** 242 compiled declarations, **zero violations** (`final-native-axioms-8ef3d31.log`).
- **Ordinary-import consumer:** **pass**, including a simp consumer and every new public API signature; 32 principal axiom reports, all only `propext`, `Classical.choice`, and `Quot.sound` (`final-consumer-8ef3d31.log`).
- **Long lines and declaration spans:** actual `long_lines.py` **pass**; comment-aware span maxima 50, 43, 28, and 47, all **≤50** (`final-spans-8ef3d31.log`). The comment-aware audit avoids treating module-doc prose as declarations.
- **Scope and cleanliness:** `git diff --check`, forbidden-construct scans, exact file lists, immutable r2 ref, clean status, and final head all **pass** (`final-state-8ef3d31.log`).
- **Q1–Q5:** rewritten for the new statements, with theorem-by-theorem Q3, in `QUALITY.md`. Exact-base and pinned-Mathlib duplicate searches are in `duplicate-search-8ef3d31.log`; read-only open-PR searches found only this PR or no result.

## Gaps

No assigned repair or required gate remains unrun. No full verifier or external CI was run, as instructed; no push, PR, issue, or comment action was performed. The Q3 audit explicitly declines counterexamples for some typeclass and smoothness premises rather than claiming they are necessary.
