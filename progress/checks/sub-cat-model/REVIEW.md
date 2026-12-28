# `pr/sub-cat-model` — exact-head submission review

## Head, base and scope

- **Branch:** `pr/sub-cat-model`
- **Exact clean head:** `b838936d0993d1e237a62dac3890405d3a1809a0`
- **Exact upstream base:** `4deea3d41f597524d7b6cdd6b61674423567a762`
- **Worktree:** clean before and after the final gate
- **Scope:** three files, **+1063/−0**
  - `TauCeti/AlgebraicTopology/ModelCategory/Cat.lean` — new, 859 lines;
  - `TauCeti/CategoryTheory/Functor/Retract.lean` — new, 174 lines;
  - `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean` — +30 lines.

Source SHA-256:
- Cat `380f57c4a97356c6e83aa220d5105634171a3d69eef21f1d2b1155fd165e25e3`;
- Retract `71497f94e0d58dae56d492cfd916df503b2d36c22fbbf6e166de154897481ac9`;
- Isofibration `99de5fc9b8cf60f682ec2fe19a2a468a6a664e5f2c67e0ebe61b136cc756e0a5`;
- Consumer `cb9661017e784ffcd35c3369257096aa7ad53a58089ca272b00f7322865e6e55`.

The branch implements exactly the tenth-note submission: the canonical model structure on `Cat`,
with equivalences as weak equivalences, injective-on-objects functors as cofibrations, and
isofibrations as fibrations; every object is cofibrant and fibrant. Properness, `Cat/Generating.lean`,
`Cat/Generators.lean`, and combinatoriality are excluded until their prerequisites merge.

## Tenth-note and 27-point review

`injectiveOnObjects` is the inverse image of concrete-injective maps under `Cat.objects`, with
retract stability from the general inverse-image instance. `IsIsofibration.obj_surjective` assumes
only `[EssSurj]`. Cylinder and path constructions accept arbitrary categories and independent
universes, with capital `CylinderObjects`, `Cylinder`, `PathObject`, and `Path` types and object/map
computation lemmas. General retract results are public in `CategoryTheory.Functor` and
`IsIsofibration`, not private. `modelCategory` is not exposed, and its five class equations use
`(rfl)`. The consumer instantiates the constructions at the large `Type 0` category and checks the
class equations and bifibrancy at `Cat.{0,0}`.

## Exact-head checks

- **Warning-fatal three-module build:** `Build completed successfully (2762 jobs).`
- **Exact-base scoped lint:** **204 declarations, 23 documentation checks, 13 environment linters,
  zero new findings**; +1063/−0 against the exact upstream base, no baseline edit.
- **Native LocalAxioms:** **205 declarations, zero violations**.
- **Direct source replays:** all three with `-DwarningAsError=true`, **pass**.
- **Ordinary-import consumer:** **pass**, with **24 axiom reports**, all only
  `{propext, Classical.choice, Quot.sound}`.
- **Long lines:** all sources and consumer pass. **Spans:** Cat 95/max 39, retracts 5/max 43,
  isofibration 25/max 22, consumer 10/max 29.
- **Scope and guards:** no `sorry`, new axiom, `native_decide`, `set_option`, anonymous example,
  library Consumer/Checks/Examples file, properness, generator or combinatoriality declaration.
- **Q1–Q5:** complete declaration-family audit in `QUALITY.md`; exact names/statements searched on
  current main, pinned Mathlib, and open PRs.

The first fresh-worktree replay lacked the root `TauCeti.olean`; the named build supplied it. API
errors during the tenth-note adaptation were fixed before the final commit. A line-wrap left the
retract artifact stale once, so the named build was rerun before the consumer. Final free space was
about 18.7 GB. Before lint, only the accepted and bundled boundary-sum r3 `.lake/build` output was
removed (1.6 GB); no active member package, source, ref or receipt was touched.

No full verifier or external CI was run, as instructed for submission branches. No push, PR, issue or
comment was performed. The public branch is not claimed.
