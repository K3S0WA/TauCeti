# WFS 5.1.4 independent delivery audit

Audit snapshot: 2026-12-19T23:25:28Z. This is an audit only. No canonical TauCeti file, PR,
issue, comment, remote branch, or accepted source was changed. All proposed files exist only in
this member's `.scratch/` staging directories.

## Decision

**A single current-upstream PR cannot deliver complete WFS 5.1.4 within 3,000 additions.** The
fresh-base closures are over 10,000 additions in each direction, not merely in a hypothetical rich
consumer graph. The accepted archive remains a local proof bundle on programme
`2974c8cee84fecc02d91b75dd0696e56f62209cc`; it is not canonical source, CI, or an upstream merge.

The unqualified independent helper that is allowable for preparation now is the **generic EM
algebra carrier-isomorphism module: two canonical files, 117 additions**. It has no dependency on
an unmerged TauCeti module, a concrete ordinary-import consumer, and no competing declaration on
current main.

The previously noted seven-file/2,419-line raw coalgebra closure is real. With a valid canonical
64-line generic consumer it becomes eight files/2,483 additions and compiles. Nevertheless, I do
**not** recommend publishing that eight-file draft as the next PR without a coordinator ownership
decision: its five base files duplicate declarations already present on older listed candidates,
and its small concrete Type-0 witness remains deferred. It is a measured consolidation option, not
an approved replacement for those immutable branches or for full recognition.

## Fresh primary state

* Upstream main:
  [`4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1`](https://github.com/TauCetiProject/TauCeti/commit/4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1),
  confirmed by <https://api.github.com/repos/TauCetiProject/TauCeti/commits/main> at 23:25:28Z and
  independently cloned with `--filter=blob:none` into `.scratch/upstream-latest`.
  Its three changed files are pseudodifferential/manifold files, unrelated to WFS.
* The fresh clone and programme have byte-identical `lake-manifest.json` (SHA-256
  `e8b7108d766e44845a1688e27c985f573173842322d38df342bb535547015392`) and both select Lean
  4.37.0. The dependency pin is therefore exact, while the compilation run below is a focused
  warning-fatal replay, not a full fresh-clone Lake build.
* On that tree, `Factorization`, `Algebraic`, `Endofunctor/Pointed`, `Realization`,
  `AlgebraicUnderlying`, and every proposed recognition/carrier target path are absent. Thus no
  conclusion relies on the older cached programme overlay.
* At the same live check:
  * `pr/algebraic-coalgebra-double` is public at exactly
    `7361a565660c1af0b7843e0ebd1cf6154bc1f148`;
  * `pr/algebraic-algebra-double`, `pr/algebraic-wfs`, and
    `pr/algebraic-underlying-wfs` return **404 Branch not found**;
  * pull requests filtered by each of those four heads return `[]`;
  * open-PR searches for `AlgebraicWFS`, `AlgebraicCoalgebra`, `Bourke Garner`,
    `WeakFactorizationSystems`, `ofCarrierIso`, and `AlgebraCarrierIso` each return zero results.
  The exact dated URLs/statuses are in `evidence/live-primary.json`. The 404s do not show a merge:
  current-main source absence establishes that the work is still unmerged, and the local listed
  refs remain immutable records.
* The broader `carrier isomorphism monad` search also found only open #62894, `feat: represented
  internal-Hom module functors`. Its PR metadata and all 16 files were inspected at 23:15:26--27Z;
  they concern `CategoryTheory/Monoidal/{Action,Mod}`, not `CategoryTheory.Monad.Algebra` or the
  names `ofCarrierIso`, `isoOfCarrierIso`, and `mapOfCarrierIso`.

The archive's 92 listed files were rechecked read-only with `sha256sum -c manifest.sha256`; all 92
passed (`evidence/archive-manifest-check.txt`).

## Replay closure versus actual fresh-base additions

| Direction | Accepted replay | Fresh-base relevance | Reason |
|---|---:|---:|---|
| Algebra recognition | 34 sources, 8,901 lines | **39 new modules, 10,206 additions** | The verifier leaves five missing base modules in its cached overlay: 145 + 201 + 165 + 522 + 272 = 1,305 lines. |
| Coalgebra recognition | 50 sources, 11,993 lines | **45 new/changed modules, 10,398 additions** | Five rebuilt modules already exist byte-identically upstream: `Prefunctor` 210, DoubleCategory `Basic` 444, `Transpose` 145, `Functor` 724, `CommutativeSquares` 72, totaling 1,595 lines. |
| Raw coalgebra AWFS only | 7 sources, 2,419 lines | **7 additions, 2,419 lines** before a consumer | All seven paths are absent upstream. The exact valid-consumer draft below is 2,483 lines. |
| Generic carrier helper | 77 + 31 accepted lines | **2 additions, 117 lines** | Canonical consumer headers/import add nine lines to the 31-line replay consumer. |

Every module and source line count for the two 10,000-line closures is listed in
`evidence/algebra-final-with-cached-prerequisites-audit.json` and
`evidence/coalgebra-final-audit.json`. `evidence/audit_closures.py` recomputes imports, upstream
identity, and sums. No missing external TauCeti import is hidden in either graph once the stated
cached prerequisites are included.

The complete final files still use replay-only plain-root imports: nine distinct roots for algebra
and 25 for coalgebra, enumerated by the same JSON. Therefore these are not canonical PR file sets.
In particular the coalgebra replay has both plain `AlgebraicCoalgebraProp4` and a 10-line canonical
adapter that imports it. A canonical package must put the 772-line mathematical source directly at
`TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4.lean` and eliminate the adapter.
This avoids two declaration owners, but saving ten lines does not make a 10,398-line graph eligible.
All other plain roots likewise need explicit canonical homes and import rewrites before any later
numstat or compilation can be called PR-shaped.

## Exact independent helper permitted now

Base-to-candidate `git diff --numstat` on `4e8db4f9` is exactly:

```text
77  0  TauCeti/CategoryTheory/Monad/AlgebraCarrierIso.lean
40  0  TauCeti/CategoryTheory/Monad/AlgebraCarrierIsoChecks.lean
```

**Total: 117 additions, two files, zero deletions.** Both changes are under `TauCeti/`, both files
are below 1,250 lines, every line is at most 100 characters, and neither imports another candidate
or PR.

* `AlgebraCarrierIso.lean` is byte-identical to accepted hash
  `c623e2d991d3fc800626300eb6cdaeac5c21179f6a43dff17ba21b8908493b1c`; it imports only
  `Mathlib.CategoryTheory.Monad.Algebra`. It supplies `ofCarrierIso`, `isoOfCarrierIso`,
  `mapOfCarrierIso`, and their public formulas for later recognition normalization.
* `AlgebraCarrierIsoChecks.lean` retains all accepted examples and definitions, changing only the
  module path and canonical copyright/module/public-section/import headers. Its exact diff is in
  `evidence/carrier-canonical-header.diff`. It constructs a transported free algebra and free
  algebra map, not merely an example with an uninstantiated recognition premise.
* Current source/search found no existing `ofCarrierIso`, `isoOfCarrierIso`, or `mapOfCarrierIso`
  owner. The canonical path is `TauCeti.CategoryTheory.Monad.AlgebraCarrierIso`, not the replay
  root `AlgebraCarrierIso`.

This is a genuine independent generic helper. It is not a substitute for WFS 5.1.4 recognition and
must not be advertised as such. Future normalized-composition code must import the canonical path
only after this helper (or an equivalent owner) is actually on upstream.

## Exact raw coalgebra measurement, and why it is conditional

The staged eight-file graph has no external TauCeti dependency and no plain-root import:

| Canonical file | Additions |
|---|---:|
| `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean` | 145 |
| `TauCeti/CategoryTheory/MorphismProperty/Algebraic.lean` | 201 |
| `TauCeti/CategoryTheory/Endofunctor/Pointed.lean` | 165 |
| `TauCeti/CategoryTheory/MorphismProperty/Realization.lean` | 522 |
| `TauCeti/CategoryTheory/MorphismProperty/AlgebraicUnderlying.lean` | 272 |
| `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4.lean` | 772 |
| `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4Distributivity.lean` | 342 |
| `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4DistributivityChecks.lean` | 64 |
| **Total** | **2,483** |

The first five sources are byte-identical to those hashed in the accepted final replay. The raw
772-line source is also byte-identical. Distributivity has exactly one source-line change: plain
`import AlgebraicCoalgebraProp4` becomes the full canonical import
(`evidence/raw-canonical-import.diff`, new hash
`6be0d33d950ed2550432159c69a1d491224297ae376ab9526dd32fd491ac35f4`). The accepted ten-line
adapter is excluded, so every declaration has one owner inside this graph.

The new 64-line ordinary-import consumer checks factorization recovery, raw comonad and
reconstructed monad recovery, `Δ_point`, `Δ_copoint`, **both higher laws `Δ_μ` and `Δ_δ`**,
coassociativity, and reconstructed multiplication associativity. No higher law is dropped to fit
under the cap. It explicitly says that it supplies no new concrete vertical-composition witness.

Two constraints prevent me from calling this an unconditional next submission:

1. **Ownership.** `evidence/base-file-ownership.json` records exact byte comparisons against the
   listed `pr/algebraic-wfs`, `pr/algebraic-underlying-wfs`,
   `pr/algebraic-coalgebra-double`, and `pr/algebraic-algebra-double` refs. The five base files
   already occur in those alternatives (with two noted historical byte differences). A new
   self-contained alternative does not depend on those branches, but silently designating it the
   replacement declaration owner would violate the audit's ownership condition. It requires an
   explicit coordinator replacement/consolidation decision, or an actual upstream merge after
   which the bytes disappear from the new PR's base-to-head diff.
2. **Concrete witness.** The accepted 166-line `CoalgebraProp4Consumer` requires the §5.1.3
   coalgebra-double and `AlgebraicIdentity` closure; `AlgebraicIdentity` itself imports
   `Accessible` and the excluded small-object chain. It cannot be appended to the 2,419-line raw
   set as a free consumer. Moreover, that source was compiled in its old replay under the name
   `Prop4Consumer`; the archive stores it as `CoalgebraProp4Consumer`, while
   `DistributivityConsumer` still imports plain `Prop4Consumer`, which the manifest assigns to the
   different 79-line algebra consumer (`d141e6e...`, not coalgebra's `9135a94...`). This
   replay-root alias is not a valid canonical dependency. The new 64-line consumer resolves the
   ordinary-import/axiom issue only; it deliberately records the concrete-witness deferral rather
   than fabricating a Type-0 example.

If those two administrative/API conditions are resolved, the exact 2,483-line set is the measured
raw AWFS package to re-run, not the >6,000-line rich adapter graph. If the five base modules first
merge upstream, the remaining raw core, distributivity, and generic checks would instead total
1,178 additions, but that hypothetical future PR still needs a fresh ownership/consumer audit.

## Focused validation actually run

`./evidence/verify-candidates.sh` compiled all ten canonical candidate modules dependency-first
with Lean **4.37.0**, `-DwarningAsError=true`, required `.olean.server` files for module-system
sources, and ordinary imports. Output (`evidence/verify-candidates.stdout`):

* both carrier modules passed;
* all eight raw modules passed;
* seven carrier axiom reports passed;
* eight raw axiom reports passed;
* every one of those 15 reports contains exactly `propext`, `Classical.choice`, `Quot.sound`;
* every other compilation log is empty and no error/warning occurs in any log.

Final SHA-256 values are in `evidence/carrier-sha256.txt` and `evidence/raw-sha256.txt`. Fresh
`numstat` results are `evidence/carrier-numstat-latest.tsv` and
`evidence/raw-numstat-latest.tsv`; import closure is checked by
`evidence/audit_candidates.py`. There are no forbidden placeholders/options, every changed path is
`TauCeti/`, all line limits pass, and both latest-base worktree statuses were clean after staging.

This is not a full `lake build`/`lake test`/`lake lint` PR-scoped receipt and not CI. Those remain
required before an actual submission. No PR was opened or pushed.

## What must wait

All of the following must wait for their imported generic prerequisites to be merged upstream and
then be repartitioned with fresh, valid canonical base-to-candidate numstat:

* normalized algebra composition and AWFS transport;
* both induced composition round trips;
* source-connected coalgebra composition/AWFS recovery;
* strict comparison bridges and both final `topStrictDoubleIso` recognitions;
* any canonical consumer importing those recognition modules.

The 34- and 50-source closure files show why no non-stacked final-recognition PR can be opened now:
including their prerequisites exceeds the cap, while omitting the prerequisites creates hidden
unmerged dependencies. Copying only small final files is not a valid alternative, and neither is a
stacked PR, a plain-root adapter, duplicate declarations, or deletion of higher laws/object
identity/EM/source-target/cell fields.

The correct immediate next action is therefore the independent 117-line carrier helper, followed by
actual prerequisite consolidation/merges. The raw 2,483-line option is ready for coordinator review
of the two stated conditions, not for silent publication. Only after the relevant generic modules
are on upstream should the final recognition file sets be measured again and split into independent
PRs one upstream state at a time.
