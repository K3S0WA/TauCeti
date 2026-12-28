# `pr/sub-morse-triad-r3` — coordinator acceptance

Accepted exact head: `4c2bfdc499deae0c61c9ad81510f889a1be561bc`.
Upstream base: `889d196cf3a0de6adc10f4af973ade7627be7052`.
Public predecessor: TauCeti#70404 head `d81df7aac147a389ab3ba94ee39bc5c95ca31cdb`.
The clean merge into `pr/sub-morse-triad-r3` was `5d1114ddbb9089618b52ab06c62afda3c67eba79`.

Scope is exactly seven existing `TauCeti/` files, **+613/−6**, with no new file and no other path
changed. The source implements every item of the fourteenth note, part A; no collar, gluing, handle,
or other new result was introduced.

## Mathematical and statement review

- Two public `ModelWithCorners` interior restriction equivalences use the preferred-chart identity,
  the interior range neighbourhood, and no `IsManifold` premise. The global result follows
  pointwise using openness of the interior. `ContMDiff.extend_zero_of_tsupport_subset_interior`
  and the interior Morse characterization consume these forms, and the local-diffeomorphism import
  is removed.
- `criticalPoints_const_sub` is next to `criticalPoints_neg`, with `@[simp]` and the required text.
- The boundary-height/interpolation construction and all of its helper declarations are private.
  Deleted and renamed names are absent from the public API. The three existence theorems remain
  public, including the concrete excellent-triad and interval witnesses.
- The triad replacement theorem takes `hf₀` first, one eventual equality on the boundary
  neighbourhood, and strict interior values. Its local `key` handles boundary and interior points;
  both fibres use that fact and the original triad function's endpoint characterizations.
- The two ordered-ring lemmas use `PartialOrder`, with the documented `0 ≤ a ≤ 1` and `0 ≤ r < 1`
  bounds. The support proof has the exact requested one-line body.

The coordinator's later changes were proof repairs only: explicit `TauCeti.` qualification in the
same-named `ContMDiff` declarations, the distinct `Eventually`/`EventuallyEq` neighbourhood
applications, `filter_upwards` for the neighbourhood equality, omission of the newly unused
`IsManifold` instance, and proof-line shortening. No statement was weakened or strengthened.

## Exact-head gate

On clean head `4c2bfdc499d…`:

- Warning-fatal seven-module build: **13,012 jobs, pass**.
- All seven direct warning-fatal source replays: **pass**.
- Ordinary-import consumer: **pass**, including general interior API, ordered-ring results, triad
  replacement, public existence theorems and the concrete interval witness.
- **15** principal/consumer axiom reports, only `propext`, `Classical.choice`, `Quot.sound`.
- Negative consumer: **23** private/deleted names inaccessible (`Unknown identifier` and
  `Unknown constant` diagnostics counted together).
- Native LocalAxioms: **337 declarations, zero violations**.
- Focused seven-module module-system check: **pass**.
- Exact-base scoped lint: **329 declarations, zero new findings**, diff **+613/−6**.
- Every changed declaration has span at most **48**; every changed source/consumer line is at most
  **100** characters. The generic parser's inherited Boundary/Interior span-80 artifact is unchanged
  in kind from the base's span-75 report and is documented in `inherited-span-note.log`.

`QUALITY.md` and `MEMBER-REPORT.md` contain the declaration-specific Q1–Q5 audit, including private
helpers and the exact ordered-ring counterexamples. `coordinator/` contains the gate, negative,
axiom, lint, span and cleanup evidence. The disk-blocked member was stopped only after its exact
source head had been bundled; the coordinator completed the mechanical repairs and gate directly.
No full verifier, external CI, push, PR, issue or comment was performed.
