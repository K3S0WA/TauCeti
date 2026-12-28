# AL §6.2 surjections-check preflight — `Arrow (Type w)`

## Exact target and scope

Prove the surjections half of the AccessibleLimits §6.2 Checks: the surjections in
`Arrow (Type w)` form an accessible, accessibly embedded, replete full subcategory. This is a
named prerequisite of ModelCategories §4.1.3. The current roadmap source is
`TauCetiRoadmap/ModelCategoryTheory/{AccessibleLimits,ModelCategories}/README.md` at roadmap main
`f7791b5485446f5359ebeb906cb136d33b6822f5`.

The full subcategory must have the exact predicate `Function.Surjective f.hom`. Package:
repleteness, `IsAccessibleCategory` of its `FullSubcategory`, and an existential regular cardinal
at which it is closed under filtered colimits. Give the exact equivalence with split epimorphisms
using Mathlib `isSplitEpi_iff_surjective`, but do not confuse the category of split-epi structures
with the full subcategory of all arrow morphisms.

Do **not** prove the separate bijections check and do **not** start ModelCategories §4.1.3.
Include a positive `Bool ⟶ PUnit` witness and a negative `PUnit ⟶ Bool` non-witness. An ordinary
import consumer must check the exact predicate and all three conclusions.

## Ownership and upstream checks

Claim TauCetiRoadmap#7256 covers MC §4.1.3 and its named prerequisites. Current upstream main is
`d89d081dfa4866acdec50b435b954df4ebe3b944`; the integrated source tree has no accessible-surjection
implementation. A GitHub open-PR search for `splitEpimorphisms` returned zero. The single result
for accessible surjections was TauCeti#59134, an unrelated GeneralizedCohomology PR. No competing
implementation was found.

## Exact integrated base

* Worktree: `verify-cat-presentability`.
* Branch: `integrated/mc-cat-model`.
* Exact base: `fb3be1611f5f317993bedb98549f4f4ad424944b` (accepted WFS §4.1.3).
* Upstream main rechecked by `git ls-remote`: `d89d081dfa4866acdec50b435b954df4ebe3b944`.
* Exact-base build of `AccessiblePreimage`, `AccessibleIntersection`, `FilteredGeneration`,
  `Monad.OverCodomain.SplitEpi` and `AlgebraAccessible`: **2,990 jobs, PASS**.

Prefer one new `TauCeti/CategoryTheory/Presentable/TypeSurjections.lean`. Do not edit accepted
AL/WFS/Cat/Smith sources or old completeness branches.

## Mathematical requirements and pitfalls

`MorphismProperty.splitEpimorphisms (Type w)` has the right underlying predicate because Mathlib
proves `IsSplitEpi f ↔ Function.Surjective f`. It is legitimate to use this to define a canonical
`typeSurjections` object property and to prove repleteness and concrete membership statements.

Accessibility of `(splitEpiMonad C).Algebra`, or of chosen sections as structures, is **not** a
proof of the required full-subcategory accessibility: algebra morphisms commute with chosen
sections, whereas arbitrary morphisms in the required full subcategory need not. Likewise, a
strict-image solution-set theorem alone does not establish accessibility. Do not posit an
accessible-image theorem without checking its exact statement.

Two possible rigorous directions are:

1. Prove filtered-colimit closure directly and construct a genuine small filtered generator (for
   example, a precise finite-surjection presentation) for
   `ObjectProperty.isAccessibleCategory_of_hasSmallFilteredGenerator`. All smallness and generation
   obligations must be proved; a list of finite surjections without a generation proof is not enough.
2. Find and verify an existing theorem that yields accessibility of this exact strict class, or
   construct an accessible-limit/preimage presentation of that exact class. If using AL §6.2.1 or
   §6.2.2, the preimage/intersection predicates must match surjectivity literally. Check any
   general strict-image theorem's hypotheses and conclusion before using it.

Filtered-colimit closure needs a real colimit-of-functions argument (or a verified existing API),
including the empty and nonempty corner cases; it must not be inferred from split-epi structure
creation in the wrong direction. The final report must state which route was used and why it
produces the required full subcategory.

## Gate and constraints

Require exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint against the base above, native LocalAxioms,
ordinary-import consumers and principal standard-only axiom reports, actual long lines and
declaration spans at most 50, and Q1–Q5 with theorem-by-theorem Q3. Additions <3000, new files
<1250 lines. No `sorry`, new axiom, `native_decide`, `set_option`, library Consumer/Checks/Examples
file or anonymous example. Search exact new names on current upstream, pinned Mathlib and open
PRs before the final quality report. Informational baseline-ratcheting is not a new finding and
must not trigger a baseline edit.

Use the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete sources, refs, packages,
build outputs, worktrees or scratch directories. Coordinator builds are paused while the member
works. No full verifier, external CI, push, PR, issue, comment, Reedy work, cell-complex work,
collar/gluing work, bijections check, MC §4.1.3 or other target. Record exact
head/files/checks/gaps and do not claim success with an unrun gate.
