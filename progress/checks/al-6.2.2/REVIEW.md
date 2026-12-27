# AL §6.2.2 — exact-head verification record

## Result and scope

Proved the full small-family intersection theorem in
`TauCeti/CategoryTheory/Presentable/AccessibleIntersection.lean`.
For `P : ι → ObjectProperty C` with `[Small.{w} ι]`, an accessible ambient category, accessible
component full subcategories, and an existential filtered-colimit-closure witness for every
component, the theorem returns both

* `IsAccessibleCategory.{w} (⨅ i, P i).FullSubcategory`, and
* an existential regular cardinal at which `(⨅ i, P i)` is closed under filtered colimits.

The index is arbitrary and explicit; the proof is not a binary-intersection argument. Repleteness
is not an additional redundant premise: the component closure witnesses imply it.

* Branch: `integrated/mc-cat-model`.
* Exact base: `34e02c832473d151d8d482d1b3f988cbabc08856`.
* Exact committed head: `247190b03c31ef33412ab71252c9de30ed0b8ce6`.
* Current upstream main recorded by preflight: `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`.
* Exact diff: one new file, **+203/−0**, 203 lines.
* Source SHA-256: `83da6ace2a3138da850624aac6b1e31259dc1d991c222f05252c5f21b46cd186`.
* Consumer SHA-256: `114d6b49f5c6ae813afd14d8d14358420302cf64890294c141029d879fd3b491`.
* Worktree was clean before and after the gate; no accepted Cat or pseudo-generating source was
  edited.

## Construction

`ObjectProperty.pi P` is the componentwise predicate on `ι → C`.
`piFullSubcategoryEquivalence` identifies its full subcategory with the product of the component
full subcategories. `iInf_eq_inverseImage_pi` identifies the canonical infimum with the inverse
image of that product property along the diagonal. A common regular cardinal is chosen sharply
above all component accessibility and closure witnesses, above the ambient witness, and above a
cardinal bounding the small index. The existing accessible-product and componentwise-functor APIs
then make the product property and diagonal accessible. The accepted accessible-preimage theorem,
whose proof uses the categorical-pullback equivalence, supplies both conclusions.

The named concrete instantiation uses the two-component constant top family on `Type 0`.
`typeTopFamily_iInf_iff` states its exact predicate, `typeTopIntersectionObject` gives a genuine
`PUnit` member, and `typeTopIntersection_accessible_and_closed` applies the general theorem.
The separate ordinary-import consumer checks the underlying object, exact membership, the diagonal
predicate, and the accessibility/closure conjunction.

## Exact-head checks

The pinned wrapper was used with absolute paths and `TMPDIR=repo/.scratch`; commands ran
sequentially in the assigned worktree. Every build/replay started with about **18 GiB free**, above
the 15-GiB start threshold, and the final reading was also about 18 GiB, above the 10-GiB floor.

* Changed-module `lake build --wfail TauCeti.CategoryTheory.Presentable.AccessibleIntersection`:
  **PASS, 2,886 jobs**.
* Exact changed-source `lake env lean -DwarningAsError=true`: **PASS**.
* Ordinary-import consumer warning-fatal replay: **PASS**.
* Principal and consumer axiom reports: **14 reports**, all subsets of
  `{propext, Classical.choice, Quot.sound}`; no other axioms.
* Native LocalAxioms: **1 module, 27 declarations, 0 violations**.
* Exact-base scoped lint against `34e02c832473d151d8d482d1b3f988cbabc08856`: **PASS**, +203/−0,
  27 declarations, 6 documentation checks, 13 environment linters, no findings.
* Actual long-line checker: **PASS** on source and consumer.
* Actual declaration-span checker: **14 source declarations, maximum span 33**, hence all ≤50.
* Diff check, forbidden-construct scan, exact file list/numstat, source/committed-source comparison,
  final head and clean-tree checks: **PASS**.

Evidence files are `final-module-build.log`, `final-source-replay.log`, `final-consumer.log`,
`final-native-axioms.log`, `final-scoped-lint.log`, `final-long-lines.log`,
`final-declaration-spans.log`, `final-disk.log`, and `final-state.log` beside this report.

## Gaps and exclusions

No mathematical or required local-gate gap remains. No full verifier or external CI was run, as
instructed. No push, PR, issue, or comment was performed. This is a local integration commit on
unmerged prerequisites, not an independent publication or coordinator acceptance claim.

## Coordinator independent review and acceptance — 2026-12-27

The coordinator independently read the statement, construction and consumed APIs, then reran the
exact-head gate on the clean committed worktree. The product equivalence and diagonal infimum
identity express the exact componentwise intersection. The common-cardinal construction accounts
for the small index, ambient category, every component accessibility witness and every closure
witness. The empty family is included. Repleteness is preserved by the standard
`IsClosedUnderCardinalFilteredColimits.isClosedUnderIsomorphisms` argument; it is not a missing
premise or conclusion. No binary-only weakening or residual cardinal hypothesis was found.

Independent results:

* exact-head `--wfail` build: **2,886 jobs, PASS** (`coordinator-build.log`);
* changed-source and ordinary-consumer `-DwarningAsError=true` replays: **PASS**;
* **14** ordinary axiom reports, all standard-only;
* native LocalAxioms: **27 declarations, zero violations**;
* exact-base scoped lint: **27 declarations, 6 documentation checks, 13 environment linters,
  no findings**;
* long lines clean; **14 source declarations, maximum span 33**;
* exact source and consumer hashes, +203/−0 one-file scope, diff guards and final clean head:
  **PASS**;
* independent principal-name searches on recorded upstream main and pinned Mathlib: no hits
  (`coordinator/duplicate-search.log`).

The coordinator replay script and logs are in `coordinator/`; its final summary is
`coordinator/final-state.log`. Ultramath `smy6a7vzw` was accepted with `finish: true` and ended
solved. The safety bundle was refreshed and verified: **9 refs, 26 prerequisites, 7,566,544 bytes**,
SHA-256 `42e69006f1745fffbb7908cb1ebee3056c0ca35864f3e14e8e7d1e5e5403546a`.
`integrated/mc-cat-model` in the bundle resolves to the accepted head. No full verifier, external
CI, push, PR, issue or comment was performed.
