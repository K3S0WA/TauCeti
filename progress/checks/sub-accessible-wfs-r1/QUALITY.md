# TauCeti#71090 review fixes — m2 report

## Result

- Branch: `pr/sub-accessible-wfs-r1`
- Exact head: `7c662bc31f19fe48c3ee41933ab1776edcc3d9cc`
- Launch base: `c7483bbfab1e53caab482e0efec3939a7ed90ee5`
- Worktree: `verify-accessibility-completeness-r3`, clean after all checks
- Diff: eight TauCeti files, **+811/−1**; no other files or refs changed by this run

All findings assigned to m2 were applied. The four handwritten colimit-interchange declarations
were deleted. `Functor.isCardinalAccessible_of_isColimit` now uses
`ObjectProperty.prop_of_isColimit`, and the chosen-colimit form uses `colimit.isColimit F`;
`HasCardinalFilteredColimits E κ` was removed from both. Coproducts use
`hasCoproductsOfShape_of_small` through non-instance lemmas enabled only locally, with the
small-index lemma in canonical `Limits/Shapes/Products.lean`. The square equivalence and its map
proof use `shrinkCoyonedaObjObjEquiv`; reassociated forms are generated.

The one-step implementation is private as requested. Arrow projection accessibility is factored
through two local helpers. Generic declarations moved to canonical Arrow, Presentable, Limits,
WFS and locally-presentable modules. The identity WFS uses `IsWeakFactorizationSystem.mk'`.
`IsAccessibleWFS.of` is the sole constructor, with `isAccessibleWFS_iff`; the unused composite
`factorizationData` and both information-losing existential wrappers are gone.
`llpRlpFactorizationData` has executable `Z`, `i_app` and `p_app` characterizations. Accessibility
names are predicate-first. `ρFunctorObj_naturality` has only its four necessary colimit/pushout
hypotheses and `@[reassoc (attr := simp)]`. Documentation and Rosický/GKR/HTT references were
updated; the two arXiv records were checked directly.

## Changed files

1. `TauCeti/CategoryTheory/Comma/Arrow/Basic.lean` (new)
2. `TauCeti/CategoryTheory/Limits/Shapes/Products.lean`
3. `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`
4. `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`
5. `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`
6. `TauCeti/CategoryTheory/Presentable/ShrinkYoneda.lean` (new)
7. `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`
8. `TauCeti/CategoryTheory/SmallObject/LocallyPresentable.lean`

## Exact-head verification

The driver `review.sh` checked the head, branch, clean tree, base containment, exact file scope and
file hashes before and after the checks. Disk was 17 GiB free at the start and finish; every
build/replay/check has a `df` record and stayed above the 10 GiB floor.

- **Changed-module build:** all eight modules with `--wfail`, **2,926 jobs passed**.
- **Source replays:** all eight sources with `-DwarningAsError=true`; every log is empty.
- **Exact-base lint:** **206 declarations, 13 environment linters, no findings**; source/import,
  header and dot-notation checks also passed. Diff recorded as +811/−1 across eight files.
- **Native LocalAxioms:** **207 compiled declarations, 0 violations**.
- **External consumers:** both absolute-path, ordinary-import consumers passed with warnings
  fatal. They check the public API and generated reassociation form; one instantiates both main
  theorems at `Type 0`, importing `Mathlib.CategoryTheory.Presentable.Type` for the standard
  locally-presentable instance.
- **Source guards:** no forbidden constructs, `git diff --check` passed, actual `long_lines.py`
  passed, and every new file is below 1,250 lines. The branch adds fewer than 3,000 lines and no
  library Consumer/Checks/Examples file or anonymous example.
- **Declaration spans:** 60 changed/new declaration spans checked conservatively; maximum **29**.

Evidence is under `logs/`: `named-build.log`, `scoped-lint.log`, `native-axioms.log`, the eight
`*warning-fatal.log` files, both consumer logs, `df-checks.log`, and `final-state.log` (including
all eight source SHA-256 hashes).

## Quality pass

Quality pass:
- Q1 Mathlib duplicates: changed — replaced the custom interchange proof by
  `ObjectProperty.prop_of_isColimit`, the custom coproduct constructions by
  `hasCoproductsOfShape_of_small`, raw `equivShrink` manipulation by the shrink-coyoneda API, the
  lifting-class proofs by `IsWeakFactorizationSystem.mk'`, and repeated Arrow projection arguments
  by local helpers. Exact-name and related-formula searches of the pinned Mathlib found no
  remaining duplicate of the added accessibility declarations.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the exact launch base has no
  conflicting declaration. Fresh GitHub API lexical searches for `llpRlpFactorizationData`,
  `IsAccessibleWFS`, and `isCardinalAccessible_of_isColimit` each returned only TauCeti#71090,
  with `incomplete_results=false`. This is an exact-token open-PR check, not a claim of an
  exhaustive semantic comparison of every added line in every open PR.
- Q3 Hypotheses: declined — dispositions below cover the identified gaps and the retained public
  results; no blanket necessity claim is made where no counterexample was verified.
  - **Dropped.** `HasCardinalFilteredColimits E κ` was removed from both accessible-colimit
    results. `ρFunctorObj_naturality` no longer inherits smallness, local smallness, or all-sized
    colimits; its external signature has exactly the four square-coproduct/pushout hypotheses.
  - **Colimit vertices.** At `κ = ℵ₀`, a singleton diagram at `Hom(ℕ, -)` on `Type 0` satisfies
    the other formation hypotheses but its colimit is not finitely accessible: `ℕ` is the filtered
    colimit of its finite subsets and `id_ℕ` factors through none. This covers the uniform vertex
    accessibility premise in both colimit forms.
  - **Shape-K colimits, identified gap.** `HasColimitsOfShape K E` remains in
    `Functor.isCardinalAccessible_of_isColimit`: it is required by Mathlib's closure instance used
    to identify the given functor-category colimit pointwise. No conclusion-failing counterexample
    satisfying all other hypotheses was verified, so its minimality is explicitly **declined**.
  - **Accessible C, identified gap.** `IsAccessibleCategory C` remains in
    `isAccessible_isomorphismsTopFactorizationData_Z` and supplies accessibility of the source
    projection. No counterexample satisfying the remaining hypotheses was verified; dropping or
    weakening it is explicitly **declined**, rather than covered by the unrelated discrete example.
  - **Accessible-WFS clauses.** In the empty category with the small empty morphism property,
    identity factorization exists vacuously but local presentability fails. On `Type 0`, `(⊤, ⊤)`
    is not a WFS because `⊤.rlp` is the isomorphisms. These refute dropping local presentability
    or the WFS premise while retaining the other clauses.
  - **Generator endpoints.** In the locally finitely presentable chain `ω + 2`, compact objects
    are exactly `0` and the successors. For generator `ω ⟶ ω + 1`, the one-step middle object of
    `n ⟶ ω + 1` is `n`, but at the filtered colimit it is `ω + 1`, not the stage colimit `ω`.
    For generator `0 ⟶ ω`, stages `0 ⟶ n` have middle object `0`, but the colimit `0 ⟶ ω` has
    middle object `ω`. The iteration then remains fixed. These refute dropping source or target
    presentability from the named one-step, iteration and finite-filtered-colimit statements.
  - **Smallness and local smallness.** A non-`w`-small constant-singleton coproduct cannot exist
    in `Type w`; the two-object discrete category with index `Bool` refutes the corresponding
    coproduct-existence conclusion. In `Type (w + 1)`, endomorphisms of `Type w` need not be
    `w`-small, supporting the local-smallness premise for the shrunken square representables.
  - **Other declined minimality claims.** Arbitrary non-small `I` is not a counterexample: the
    roadmap gives all maps of sets as a positive accessible example. No conclusion-failing example
    is claimed for removing local presentability from the named small-object construction or for
    the all-small-colimits implementation premise in one-step/iteration. Regularity, order-bottom,
    named diagrams/cocones, factorization data, and the four coproduct/pushout instances in
    `ρFunctorObj_naturality` are formation data for their statements, not dropped premises.
- Q4 Section variables: checked — exact-base unused-section/argument lint and all eight
  warning-fatal source replays pass. External `#check` confirms the weakened naturality signature;
  no hidden filtered-colimit binder remains in the two colimit results.
- Q5 Proofs of at most 50 lines: checked — the 60 conservative declaration spans have maximum 29.

## Remaining gaps and non-claims

There are no known unaddressed source findings. The three Q3 items explicitly left declined are
smallness/local-presentability/all-small-colimits minimality in the named construction, shape-K
colimits in the cocone theorem, and accessibility of `C` in the identity-left middle-functor lemma.
No full-library build, full verifier receipt, external CI result, push, PR update, issue, or comment
is claimed; these were not part of this local review-fix gate.
