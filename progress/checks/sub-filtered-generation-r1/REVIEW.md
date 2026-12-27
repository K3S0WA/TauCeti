# TauCeti#71247 — `pr/sub-filtered-generation-r1` coordinator review

Original head: `f17f4e93033edd4f1fb05e830f577d0acbcce119`.
Merged upstream base: `017645e1e702a05c75900a92601120c608b8fde3`.
Merge commit: `5740f4547e0e9596f4c9a7edcd71de6963c523b2`.
Accepted repair head: `914c58e61630d41f07d68eaf75a58c8928ee9a34`.

The exact-base PR diff has **337 additions in two `TauCeti/` files**:

- `TauCeti/CategoryTheory/ObjectProperty/FilteredGeneration.lean` — 127 lines;
- `TauCeti/CategoryTheory/Presentable/FilteredSubsetPresentation.lean` — 210 lines.

`FilteredClosure.lean` and all `ClosedSubset` material are absent from the repair PR. The original
`pr/sub-filtered-generation` ref and all three original files on `programme` remain unchanged and
byte-identical to the original versions, so the MC §4.2.3 material is preserved outside this PR.

The repair generalizes generation and closure from `ℵ₀` to regular `κ₁`, assumes only
`HasCardinalFilteredColimits C κ₁`, uses `P ≤ P₀.cardinalInd κ₁`, and chooses the larger cardinal
with `Cardinal.SharplyLT.exists_of_triple`. It retains one public
`isCardinalPresentable_colimit`, used in `le_cardinalInd_inf_of_le_ind`, and removes the `ℵ₀`-only
inclusion wrapper. Helper privacy/names, attributes, `hasSmallFilteredGenerator_iff`, docstrings,
and Joël Riou attribution match the eighth note. The ninth note's rules 71–75 were also checked.

## Independent exact-head gate

Coordinator driver: `.scratch/coordinator-review-smy53qquz-m1/review.sh`; logs in that directory.

- Named two-module `--wfail` build: **2,772 jobs, pass**.
- Both exact-source warning-fatal replays: pass.
- Exact-merged-base scoped lint: **+337/−0, 55 declarations, 8 documentation checks, 13 environment
  linters, no findings**.
- Native LocalAxioms: **59 declarations, zero violations** (52 presentation, 7 generation).
- External six-module overlay: generalized API consumer and MC §4.2.4/`LeftProperSmith` consumer at
  `κ₁ = ℵ₀`, all warning-fatal. Eight principal axiom reports contain only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Actual long-line check: pass; 26 declaration spans, maximum **35**.
- Immutable-ref, scope and forbidden-construct checks pass; every build/replay had at least 15 GiB
  free and ran sequentially in the pinned worktree. Final disk about **19 GiB**.

The downstream overlay differs from `programme` only where the new generalized API requires explicit
`κ₁ = ℵ₀` specializations in `SolutionSetCondition.lean` and `LeftProperSmith.lean`; the other four
modules are byte-identical. Thus the existing MC §4.2.4 theorem follows without changing this PR's
scope. Those downstream adaptations remain outside the submission branch.

Current upstream main `017645e1e702a05c75900a92601120c608b8fde3` lacks both files. A fresh
open-PR search for `HasSmallFilteredGenerator` returned only the original TauCeti#71247 with
`incomplete_results=false`; Q2 is not claimed as an exhaustive added-line scan of all open PRs.

The complete theorem-level Q1–Q5 audit is in `QUALITY.md`, including the valid counterexamples and
explicit `declined` reasons. No full verifier, external CI, push, PR, issue or comment was performed
by the coordinator. The repair is ready for Claude to apply to TauCeti#71247.
