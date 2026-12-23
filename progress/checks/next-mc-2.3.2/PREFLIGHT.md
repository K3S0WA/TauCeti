# ModelCategories §2.3.2 preflight — uniqueness of model structures

Canonical `ModelCategoryTheory/ModelCategories/README.md:232–239`, read from roadmap checkout
`e71f844d8a9b4e4a0751a9cd2408a0120555b29f`, requires the full statement:

> Two model structures on a category with the same cofibrations and the same fibrant objects have
> the same weak equivalences, hence coincide.

The required dependency is §1.1.4, with Mathlib `bijective_leftHomotopyClassToHom` and `Cylinder`.
The canonical proof route observes that trivial fibrations, hence the cylinders with a cofibrant
inclusion and trivial-fibrant projection, are determined by cofibrations. Such a cylinder detects
homotopy of maps from a cofibrant source to a fibrant target. Weak equivalences between cofibrant
objects are then detected by bijections on homotopy classes into fibrant objects, using §1.1.4 and
Yoneda in the homotopy category; trivial fibrations reduce arbitrary maps to that case. The saved
verbatim excerpt is `canonical-excerpt.md`.

The delivered result must retain two arbitrary explicit `ModelCategory C` terms, equalities of
their cofibration properties and fibrant-object predicates, and conclude both equality of their
weak-equivalence properties and equality of the model-structure terms themselves. A conditional
helper about maps or homotopy classes alone is incomplete. A concrete consumer must instantiate
both explicit terms and apply the weak-equivalence and structure-equality conclusions. It may use
the same canonical model structure twice for non-vacuity, but the general theorem may not collapse
the two terms or strengthen the hypotheses to equality of all fibrations.

Accepted local §1.1.4 is available as
`TauCeti/AlgebraicTopology/ModelCategory/Localization.lean:110`, theorem
`weakEquivalence_iff_isIso_map`; `HomotopyExtension.lean` supplies the accepted left-homotopy
extension API. No upstream or programme declaration of the full uniqueness theorem was found;
see `api/local-search.log`.

Live primary checks at 2026-12-23T10:13:48–58Z found no competing model-structure uniqueness PR.
The sole `same fibrant objects` hit is #66560, whose two changed files are quasicategory
localization files under GeneralizedCohomology, not this target. The only Intention hit is our own
#7256, which explicitly lists MC §2.3.2 as in progress. Raw summaries and the PR file check are in
`api/live-search.json`. Latest steering-note commit
`8980d3505caa31ee87ace2dca4f0ef0981c04f93` makes no `pr/` branch change and keeps model-category
rows first.

## Base, pins, and directions

Base for both worktrees: `e986486508deff72f3ed1ca546eb663a94c6f64e`, containing newest upstream
main `0bb1a10d622b69f3cce44c69d651ef7e03a8878b` and the accepted local §1.1.4 and other integrated
model-category dependencies. Lean is 4.38.0-rc2; Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Shared rc2 packages are linked from the canonical
cache; no full-cache setup or full verifier is authorized for this run.

- Direction A worktree `../verify-model-structure-uniqueness`, branch
  `pr/model-structure-uniqueness`: direct cylinder/left-homotopy construction and Yoneda bijection
  criterion, followed by arbitrary-map reduction and structure extensionality.
- Direction B worktree `../verify-model-structure-uniqueness-alt`, branch
  `al/model-structure-uniqueness`: independently assemble the result through the homotopy-category
  localization/inversion characterization and an explicitly identified left-homotopy relation,
  avoiding Direction A's Yoneda-bijection assembly while still proving structure equality.

Both directions must supply a genuine explicit two-model-structure consumer and run named builds,
warning-fatal source replays, actual `long_lines.py`, exact-base scoped lint, native LocalAxioms
and principal axiom reports. Commit only `TauCeti/` changes. Do not push, open PRs/issues/comments
or run a full verifier. Disk after allocation is 72 GiB free; the 15/10 GiB small-build start/floor
rules apply. There are zero accepted solutions and no coordinator replay at launch.
