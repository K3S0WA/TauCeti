# MC §4.1.3 final report

## Result

Committed clean head: `069475bc8dbc2e8d2a01e14e9a74ad98a3d10fcc`.
Base: `faf3eece0d7690dffb8f6237a79093751bc21b49`.
Changed file: `TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean`, +387/-0.

The file proves accessible and accessibly embedded weak equivalences, fibrations, and trivial
fibrations for every combinatorial model category, with existential regular-cardinal filtered
colimit closure. Repleteness is checked through the existing `objectPropertyArrow` instance. The
construction uses the explicit hom/pullback comparison, accessible preimages of `typeSurjections`,
small intersections, and the chosen accessible factorization's actual `rFun`.

## Checks on the exact clean head

- `lake build --wfail TauCeti.AlgebraicTopology.ModelCategory.AccessibleClasses`: PASS, 3,014 jobs.
- Warning-fatal replay of the committed source: PASS, empty log.
- Ordinary-import consumer importing both `AccessibleClasses` and `AccessibleConsumer`: PASS.
  It applies all three main theorems to `type_isCombinatorialModel.{w}`, proves the three exact
  `⊤` morphism-class identities, checks accessibility, existential filtered closure, and
  repleteness, and prints nine axiom reports.
- All nine axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Native LocalAxioms: 47 compiled declarations, 0 violations.
- Scoped lint against the exact base: PASS; 47 declarations, 13 environment linters, zero new
  dot-notation findings, zero ratchetable items, and no baseline edit.
- Actual `long_lines.py`: PASS. Actual `declaration_spans.py`: maximum 34 library, 18 consumer.
- Forbidden-construct scan: no `sorry`, new axiom, `native_decide`, `set_option`, unsafe/meta
  declaration, or anonymous example. No library Consumer/Checks/Examples file was added.
- `git diff --check`: PASS. One changed file, +387/-0, below both size limits. Final
  `git status --porcelain=v1`: empty. Disk before every build/replay/lint: 18 GiB available.
- Q1–Q5 and theorem-by-theorem Q3: see `QUALITY.md`.

## Not run / gaps

No full verifier, external CI, push, PR, issue, or comment was run, as required. No mathematical
or verification gaps remain within the requested gate set. The ordinary consumer and logs are in
`.scratch/mc-4.1.3/`; only the library source is committed.

## Coordinator independent acceptance — 2026-12-28

The coordinator checked the explicit Hom/pullback presentation and all three class arguments, then
reran the exact clean-head gate. The target is literally
`Hom(B,Y) ×_{Hom(A,Y)} Hom(A,X)` with its two projections and explicit pullback cone. A lift gives a
point in the equalizer, while a compatible pair is the commutative square, so surjectivity iff RLP
holds in both directions. Endpoint presentability supplies the four hom-accessibility instances;
the finite cospan limit supplies target accessibility and source/target colimit preservation supplies
the comparison functor. Small preimages and intersections identify `J.rlp` and `I.rlp` literally.
The weak-equivalence proof correctly uses two-out-of-three on the actual `rFun` and `fac_app`, not a
cofibrant-replacement substitute.

Independent results: **3,014-job build**, both replays, **9 standard-only reports**, native
LocalAxioms **47/0**, scoped lint **47 declarations/zero findings**, long lines clean, library spans
28/max 34 and consumer spans 13/max 18. Exact hashes, +387/−0 scope and final clean-head checks pass.
Current upstream and exact pinned-Mathlib/open-PR name searches found no competing implementation.
The empty-generator `Type` consumer confirms all three `⊤` identities and repleteness. Logs are in
`coordinator/`. Ultramath `smy6lsq2n` was accepted with `finish: true` and ended solved. No full
verifier, external CI, push, PR, issue or comment was performed.
