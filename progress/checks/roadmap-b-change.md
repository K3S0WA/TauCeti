# Roadmap B change: source and initial overlap audit

Checked 2026-12-18T10:15Z. This is a programme-planning audit, not independent mathematical review
and not a Tau Ceti verification receipt. It records what must be searched again immediately before
any individual target is started.

## Sources

- Roadmap: TauCetiRoadmap `c41578b4ba04eb4bfda4ccfa8f4f630a70ab2c74`, freshly fetched from
  `origin/main`; the local checkout was not rewritten after its history diverged.
- Roadmap files: `TauCetiRoadmap/GeometricTopology/{README.md,STATUS.md,PROGRESS.md}`.
- `STATUS.md` is pinned to Tau Ceti `065d36b321dbe968ff5cf845f6f55a8cce0ac8b9` at
  2026-12-17T07:28:17Z. Its still-open list guides the search; it is not treated as current proof.
- Implementation search: upstream `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55`, plus all additional
  `TauCeti/` files on `programme` (there are no Geometry changes on this branch).
- Path-scoped `065d36b..29f3df25` history found no subsequent collar, boundary-gluing,
  connected-sum or diffeomorphism-group commit. Tubular-neighbourhood commit `8e0c5c98c3`
  (#60870) adds submersive retractions and a uniform radius; it does not close collar uniqueness or
  the compact-open/restriction-fibration targets.

## Initial live PR and Intention results

The GitHub API search `repo:TauCetiProject/TauCetiRoadmap is:issue is:open
label:"roadmap/GeometricTopology"` returned only:

- [#285](https://github.com/TauCetiProject/TauCetiRoadmap/issues/285), with labels `intention` and
  `administrative-hold`. Its scope is smooth collar neighborhoods, collar-specific prerequisites,
  and boundary gluing that subsumes full-boundary gluing. The earlier claim expired 2026-11-20;
  `grunweg` commented `claim` on 2026-11-25. The administrative-hold label remains present. Treat
  this as a binding conflict within its stated scope, and inspect it again before any adjacent row.

The exact open-issue search for `GeometricTopology` also returns intentions in other roadmaps that
merely consume it; those are not claims to implement its targets. The open-PR search returned five
matching records; the relevant selected-layer records are:

- [#55888](https://github.com/TauCetiProject/TauCeti/pull/55888), draft/on-hold: noncompact collar
  complement and interior-inclusion homotopy equivalences (Layer 1.1).
- [#61869](https://github.com/TauCetiProject/TauCeti/pull/61869): normal-exponential refactor for
  Layer 1.5; consume changes when landed, but do not mistake this for tube-uniqueness work.
- #54085 and #54055 concern Layer 5 surgery/framing and #55006 concerns Layer 4 diagrams, all
  outside the selected layers.

A separate collar/uniqueness keyword search found four PRs, not all with GeometricTopology as their
primary roadmap. In particular:

- [#59019](https://github.com/TauCetiProject/TauCeti/pull/59019), Poincare3D ball-cap attachment,
  uses the whole-boundary gluing API and says independence of the retained collar remains open.
  Check it again before handle-cap work; do not count it as collar-uniqueness work.
- #56440 constructs metric doubles, #61212 collars a Morse trajectory boundary, and #56956 concerns
  Hölder quotient traces; their titles/bodies do not establish the selected collar-uniqueness claim.

The exact `restriction`/`fibration` searches found no open record. A broad `compact-open`/`Diff`
search is lexically noisy (78 results); it is not evidence of absence. Before any compact-open row,
repeat a specific Diff/weak-Whitney search and inspect actual source names. API queries were
`incomplete_results:false`; nevertheless every target receives a fresh conflict check, not a global
negative claim from this initial sample.

## Roadmap A priority check

WFS §3.2.2 remains the next Roadmap A target. At 2026-12-18T10:10Z, exact searches for
`isAccessibleWFS_of_isSmall`, `IsAccessibleWFS`, `accessible weak factorization`, and
`WeakFactorizationSystems` found no open matching PR or Intention. Upstream has no
`IsAccessibleWFS`; its definition and prerequisites are on this branch. These results do not defer
the required fresh checks when later A targets are selected.

## Final queue reconciliation at 2026-12-18T10:45:05Z

The planning run ended after one accepted Layer 3 inventory and one rejected Layer 1 inventory whose
member had no remaining budget for a revision. No new run was started. The coordinator added the
three required dimension-one claims, verified the two existing sphere identities locally, and wrote
the remaining open `ℝ#ℝ` target explicitly. Layer 1 is now 81 statements (27 taken, 23 ready,
31 waiting); Layer 3 is 63 statements (36 taken, 17 ready, 10 waiting).

The resulting `QUEUE.md` has 144 unique IDs. Before applying the live collar-interior PR hold there
are 63 taken, 40 ready and 41 waiting rows. Re-fetching PR #55888 immediately before the queue write
confirmed it is still open, draft and `on-hold` at head `b12cbf862eb25e53bb9ea21d52f9711296f92074`;
it is therefore marked `taken by others`, leaving 64 taken and 39 ready in the final queue.
Re-fetching Intention #285 at the same stage confirmed that `administrative-hold` remains present.
No issue/PR was written by this programme step.

Generator checks parse both inventory formats, require every Source/Statement-or-Target/Needs/Status
field, reject duplicate or unresolved IDs and excluded sections/wrong ordering, and reject malformed
table boundaries or leaked separator prose. `git diff --check` is clean. These checks do not replace
mathematical statement review or Lean compilation. No new proof files have been changed yet.
