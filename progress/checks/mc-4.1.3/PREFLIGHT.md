# MC §4.1.3 preflight — accessible model-category subcategories

## Full target and ownership

Prove HTT Cor. A.2.6.8 for every combinatorial model category: weak equivalences, fibrations and
trivial fibrations each form an accessible, accessibly embedded, replete full subcategory of the
arrow category. All three `objectPropertyArrow` categories need `IsAccessibleCategory` and an
existential regular cardinal for `IsClosedUnderCardinalFilteredColimits`; repleteness must be proved
explicitly or obtained from that closure. Do not prove only fibrations, only weak equivalences, or
accessibility without filtered-colimit closure.

Claim TauCetiRoadmap#7256 explicitly covers MC §4.1.3. Current upstream main
`4deea3d41f597524d7b6cdd6b61674423567a762` has no matching declaration. Open-PR searches for
`combinatorial model category` with `accessible` and for `trivialFibrations` with
`IsAccessibleCategory` each returned zero. The current `REVIEW-RULES.md` on `claude-notes` (commit
`79b8aec578b8e42783f97e8d16791f24109fe38f`) must appear verbatim in the member task.

## Exact integrated base

* Worktree: `verify-cat-presentability`.
* Branch: `integrated/mc-cat-model`.
* Exact base: `faf3eece0d7690dffb8f6237a79093751bc21b49`, whose parents are accepted surjections
  `8785d191edf4f08a0013d490afe57efb4d49d1f5` and current upstream main `4deea3d41f…`.
* Exact-base prerequisite build of `ModelCategory.Accessible`, `AccessibleFactorization`,
  `AccessiblePreimage`, `AccessibleIntersection`, `TypeSurjections` and Mathlib `Presentable.Comma`:
  **3,010 jobs, PASS**.
* MC §4.1.1/§4.1.2 and AL §6.2.1/§6.2.2 are accepted. The surjections prerequisite is accepted at
  `8785d191edf4f08a0013d490afe57efb4d49d1f5`.

Prefer one new `TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean`. Do not edit the
accepted surjections, AL/WFS, Cat, Smith or strict-pullback sources. No properness, generator,
Smith, Reedy or cell-complex work, and no separate bijections check.

## Required mathematical route

For `h : IsCombinatorialModel.{w} C I J`, use the named model and factorization APIs, not a new model
existence theorem. `isAccessibleModel_of_isCombinatorialModel` supplies accessible factorizations;
their actual `lFun` and `rFun` are accessible by MC §4.1.2.

### Fibrations and trivial fibrations

For each generator `i : A ⟶ B`, a map `p : X ⟶ Y` has RLP against `i` exactly when the canonical
map of types

`Hom(B, X) ⟶ Hom(B, Y) ×_{Hom(A, Y)} Hom(A, X)`

is surjective. The map sends a candidate `g` to `g ≫ p` together with its restriction along `i`.
Prove this equivalence in both directions: a diagonal lift is a point of `Hom(B, X)` lying in the
equalizer, and a diagonal in the displayed pullback of types is exactly a compatible pair of maps.

Construct this lifting comparison as an accessible functor `Arrow C ⥤ Arrow (Type w)`, or prove an
equivalent exact presentation with the same object and map formulas. Use presentability of `A` and
`B`, accessible hom functors, and the fact that filtered colimits of types commute with pullbacks.
Do not substitute the old cell-complex or map-counting route. `typeSurjections` is the exact
accessible, accessibly embedded replete full subcategory to pull back. AL §6.2.1 supplies each
preimage and AL §6.2.2 the small intersection over `I` or `J`; the index must remain explicitly
small. Identify the resulting classes literally with `fibrations C = J.rlp` and
`trivialFibrations C = I.rlp` using the combinatorial-generation equations and `rlp_llp_rlp`.

### Weak equivalences

Use the chosen accessible `(trivialCofibrations, fibrations)` factorization and its actual second
factor endofunctor `rFun`. A map is a weak equivalence exactly when that second factor is a trivial
fibration. Hence weak equivalences are the preimage of the already accessible trivial-fibration
class under the accessible `rFun`; apply AL §6.2.1. Preserve the exact model-category class
identities, and do not use `cofibrantReplacement` in place of `rFun`.

## Concrete consumer and review gates

The ordinary-import consumer must also import `ModelCategory/AccessibleConsumer.lean` and apply the
three main theorems to `AccessibleModelConsumer.type_isCombinatorialModel`, the empty-generator model
on `Type w`. Check all three exact object predicates: weak equivalences `⊤`, fibrations `⊤`, and
`trivialFibrations = top`. Check accessibility, existential filtered-colimit closure and repleteness
for each, and print only standard axiom reports. No new library Consumer/Checks/Examples file or
anonymous example.

Require exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint against `faf3eece0d7690dffb8f6237a79093751bc21b49`,
native LocalAxioms, ordinary-import consumers and principal standard-only axiom reports, actual long
lines and declaration spans at most 50, and Q1–Q5 with theorem-by-theorem Q3. Additions <3000, new
files <1250 lines. No `sorry`, new axiom, `native_decide`, `set_option`, library Consumer/Checks/
Examples file or anonymous example. Search exact new names and statements on current upstream,
pinned Mathlib and open PRs. Informational baseline-ratcheting is not a new finding and no baseline
edit is allowed.

Use the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete sources, refs, packages,
build outputs, worktrees or scratch directories. Coordinator builds are paused while the member
works. No full verifier, external CI, push, PR, issue or comment. Record exact head/files/checks/gaps
and do not claim success with an unrun gate.
