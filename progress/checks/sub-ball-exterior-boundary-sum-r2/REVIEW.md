# TauCeti#70406 — `pr/sub-ball-exterior-boundary-sum-r2` coordinator review

Original: `d79b7326604fa226583dc5c79a01c8616bb9352a`.
Immutable r1: `98307def922b26dc8c7a1fcf9680eb199c755a41`.
Merged upstream base: `017645e1e702a05c75900a92601120c608b8fde3`.
Merge commit: `2fb7318c3f1ec7e4f5758fe81e51345c296fec8c`.
Repair commit: `257ed5e0cdcdfb0723f7e24ac9b594ce680857b3`.
Accepted final head: `35da391c373cdcbb2434f0ecb4a89000d5fbbc58`.

Exact-base scope, only under `TauCeti/`:

- `Boundary/BicollarSide.lean`: **+39/−23**;
- `Boundary/BallExterior.lean`: **+7/−5**;
- new `Boundary/BallExterior/BoundarySum.lean`: **798 lines**;
- total: **+844/−28**.

`BicollarSide.lean` now exports one canonical collar API: `collarPiece`, `collarChart`, their
specification/application/inverse/source/target and smooth transition lemmas, without a fixed chart
on the ambient manifold. Its smooth inverse-coercion lemma accepts any target model.
`BoundarySum.lean` consumes that API with `N := Metric.sphere (0 : E) 1`,
`b := TauCeti.sphereBicollar φ r`, and `C := TauCeti.ballExterior φ r`, eliminating the duplicate
specialized chart construction.

`BallExterior.lean` has only the minimal changes: `isLocalDiffeomorph_sphereBicollar` accepts any
target model, and `isOpen_ballExterior_sdiff_range` is public. Both are used by `BoundarySum.lean`.
Existing public side and boundary-sum statements are preserved. There are no compatibility aliases,
new collar/gluing theorems, MC §4.2.3 edits, or Reedy edits.

## Independent exact-head gate

Coordinator driver: `.scratch/coordinator-review-smy56au5x-m1/review.sh`; logs in `logs/`.

- One three-module `--wfail` build: **11,962 jobs, pass**.
- All three exact-source warning-fatal replays: pass.
- Ordinary consumer: applies `collarChart_spec` with no ambient chart, checks every shared collar
  declaration, instantiates the main boundary-sum diffeomorphism, and checks the generalized
  local-diffeomorphism/openness APIs. **28 standard-only principal axiom reports**.
- Native LocalAxioms: **207 declarations, zero violations** — BoundarySum 102, BicollarSide 72,
  BallExterior 33.
- Exact-merged-base lint: **+844/−28, 196 declarations, 8 documentation checks, 13 environment
  linters, no findings**.
- Actual `long_lines.py`: pass. Declaration-span maxima: **50**, **28**, and **49**, respectively.
  New file 798 lines (<1250); PR additions 844 (<3000).
- Exact archived patch comparison, immutable-ref, forbidden-construct and clean-tree checks: pass.
  Final disk about **18 GiB**, with every build/replay above 15 GiB at start and above the 10-GiB
  floor.

Independent final compatibility check:

```text
git merge-tree --write-tree --name-only 35da391c373cdcbb2434f0ecb4a89000d5fbbc58 \
  50a4fbd34cf2534d48b41206531178d9e1361f5e
```

Exit **0**, exact output `e26160b4103a0069cb8beaa70598b7fbfbce4a31`, no conflict diagnostics.
TauCeti#70405 was not changed or merged.

Current main `017645e1e702a05c75900a92601120c608b8fde3` lacks `BoundarySum.lean`. Fresh open-PR
searches returned zero for `collarChart` and only original TauCeti#70406 for
`BallExteriorBoundarySum`, both with `incomplete_results=false`.

The complete Q1–Q5 audit is in `QUALITY.md`. No full verifier, external CI, push, PR, issue or
comment was performed by the coordinator. The repair is ready for Claude to apply to TauCeti#70406.
