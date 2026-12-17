# Tau Ceti programme queue

Updated: 2026-12-17T10:22:32+00:00

Only Stage 1 is active. Later roadmap targets are deliberately not queued until Stage 2 is
explicitly authorized. States use the programme vocabulary. `in progress` includes code-complete
items awaiting independent statement interpretation or final repository checks.

| Roadmap target | State | Notes |
|---|---|---|
| WFS §1.1.1 | statement checked | `llp_rlp_le_llp_rlp`; direct elaboration and module build passed; scoped verification pending. |
| MC §2.1.1 | statement checked | Both functor classes, adjunction class and all equivalences accepted after referee checks; build passed; scoped verification pending. |
| WFS §2.1.1 | statement checked | Local proof only, **not for submission**: upstream PR #59133 covers this as `hasSmallObjectArgument_of_isSmall`. Build passed; replace by upstream after it lands. |
| WFS §2.1.2 | statement checked | General theorem from `HasSmallObjectArgument`; roadmap form follows from WFS §2.1.1. Build passed; scoped verification pending. |
| MC §4.2.1 | statement checked | Definition, small-class/source-antitone API and accessible proposition. Build passed; scoped verification pending. |
| MC §4.2.2 | ready | Smith recognition. All Stage 1 dependencies now have compiled local proofs; this is the next proof batch. MC §4.1.4 is merged on this branch. |

## Current checks

Independent statement-interpretation run `smxresaiq` ended solved with both reports accepted; the
reports are in `progress/checks/`. The five target commits were pushed separately through
`fef1ec7b03d8ace7df0dc4e651f1b5bfa5226a5a`.

The first verify job `jmxrezb9y` stopped at the helper's precheck because a mixed uncommitted
`progress/` + Lean diff is not a PR-shaped change. No mathematical check ran in that job. Isolated
verify job `jmxrfb31x` is running in `.scratch/verify-tree` with exactly the same `TauCeti/` tree and
programme-only records omitted. Its cache checks passed; build/test/lint must still be recorded.
After it passes, start the Smith batch.

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
