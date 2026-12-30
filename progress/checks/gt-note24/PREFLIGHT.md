# Note-24 geometry launch — GT3.2.14 and GT3.3.01

## Ownership and exact base

R3 `pr/sub-well-order-wfs-r3` is accepted and its run ended solved. These are the next two
independent geometry rows. Public read-only searches found no exact open PR or Intention for either
row; `launch-search.json` records the results. The two `SmoothEmbedding`/topology PR hits (#73524
and #74573) are unrelated. The new targets are named here in `LOG.md` before launch so they can be
added to the cooperative claim coverage; no public issue or comment is made.

Both worktrees are clean at upstream `2e8097d2d16d530eb1a2fa9bb49bb23b7007f055`, Lean
`v4.38.0-rc2`, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with `.lake/packages`
symlinked to the project's matching shared package cache. Relevant dependency files are unchanged
from the preceding upstream base.

- `verify-gt-smooth-families`, branch `gt/smooth-families`.
- `verify-gt-embedding-space`, branch `gt/embedding-space-topology`.

## Direction A — GT3.2.14

Prove that for a compact parameter manifold `P` and compact `M`, every continuous map from `P` to
the diffeomorphisms of `M` is homotopic to `Diffeomorph.ofSmoothFamily` applied to a jointly smooth
family. Use the existing `Diffeomorph.weakWhitneyTopology`, `ContinuousMap.Homotopy`, the Whitney
approximation API, and openness of `Diffeomorph.range toContMDiffMap`. Do not substitute an
endpoint-fixed path theorem, a statement only about underlying maps, or a homotopy that leaves the
diffeomorphisms. The whole homotopy must remain in diffeomorphisms, and its final stage must be
jointly smooth on `P × M`. Check the precise manifold/Hausdorff/boundaryless premises of the actual
API rather than guessing them.

Relevant sources: `Geometry/Diffeomorphism/{Topology,Open}.lean`,
`Geometry/Manifold/SmoothApprox/Basic.lean`, and Mathlib `Topology/Homotopy/Basic.lean`.
A full proof is required for acceptance; if the route is blocked, report the largest genuine
`Sorry`-free helper without weakening the target.

## Direction B — GT3.3.01

Provide the embedding space's weak `$C^\infty$` topology by induction along the existing
`TauCeti.SmoothEmbedding.toContMDiffMap` into
`ContMDiffMap.manifoldWeakWhitneyTopology`. Do not create a second embedding type, a mere renaming
alias, or use compact-open topology. Supply the public coercion/membership and induced-topology API
needed by later restriction maps, plus a concrete identity/open-inclusion witness using the existing
`SmoothEmbedding.ofOpens` or another genuine existing constructor. Keep compactness of the source
embedding `N` scoped to the intended instantiation rather than assuming compactness of the ambient
`M`; no `Diff_c(M)` topology is part of this row.

Relevant sources: `Geometry/Manifold/SmoothEmbedding/Basic.lean` and
`Geometry/Manifold/ContMDiffMap/Chart/Topology.lean`. This is only GT3.3.01, not GT3.3.02 or any
restriction-fibration consequence.

## Shared constraints

Read `AGENTS.md` and the relevant complete sources before writing. Commit only genuine `TauCeti/`
changes with the configured author. Use the pinned wrapper with absolute paths and `TMPDIR` under
`repo/.scratch`; never system Lean. Build changed modules and actual direct importers only, with at
least 15 GiB free and never below 10 GiB. Do not run a full-library build or full verifier.

Require no `sorry`, custom axioms, `native_decide`, `set_option`, library examples/consumers, or
weakened statements. Supply ordinary-import external consumers and principal axiom reports,
changed-source and external warning-fatal replays, exact-base scoped lint, native scoped axiom and
module-system checks, current Mathlib/TauCeti/open-PR reuse searches by statement as well as name,
Q1–Q5 including private declarations, declaration spans at most 50 and lines at most 100. Finish at
a clean exact committed head with exact files/hashes and a report of remaining gaps.

No push, PR, issue, comment, external CI claim, r3 edit, other geometry row, collar/gluing work,
TauCetiRoadmap#285 activity, or AL §1.2.3–§1.2.5 work. Do not edit coordinator records, another
worktree, scripts, `.github/`, the lakefile or dependency pins.
