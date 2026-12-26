# Quality pass — `pr/sub-accessible-wfs`

- **Exact head:** `dcef8612eeea2e1c63a236d8404021313c5caee9`.
- **Upstream base:** `6b499472c3d0a85cfd01265ba898e62e04b82f77`.
- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §2.1.3, §2.1.4,
  §3.2.1 and §3.2.2.
- **Files / added lines:** 534 in `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`,
  136 in `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`, and 174 in
  `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`; **844 total**.
- **Description.** Produces the named small-object functorial factorization and proves its
  middle-object functor accessible, with the sharper cardinal-accessibility and finite-filtered-
  colimit results under the corresponding endpoint-presentability hypotheses. Defines accessible
  weak factorization systems and proves small-generated systems accessible. Supporting results
  cover colimits of accessible functors and the identity-left WFS used by downstream accessible
  and algebraic WFS modules.
- **Three checks on exact head:** changed-module warning-fatal build **2,722 jobs**; exact-base
  scoped lint **127 declarations/13 environment linters/no findings**; native
  LocalAxioms **128 declarations/zero violations**. All three exact-source warning-fatal replays,
  actual `long_lines.py`, forbidden-construct checks and declaration spans (maximum 36) also pass.
  No full verifier, full receipt or external CI is claimed.

The two independent read-only audits are preserved as `AUDIT_MATHEMATICAL.md` and `AUDIT_API.md`.
Their reuse, namespace, hypothesis, documentation and instance findings were applied. The single
`@[expose]` retained on `isomorphismsTopFactorizationData` is required by the compiler for its
`Z`, `i_app` and `p_app` component statements; the other three attributes were removed.

Quality pass:
- Q1 Mathlib duplicates: changed — removed `isCardinalPresentable_arrowMk`, a one-call wrapper
  of `Comma.isCardinalPresentable_mk`; replaced the custom uniform-cardinal proof by
  `ObjectProperty.le_isCardinalPresentable`; and reused the already-declared
  `llp_rlpFactorizationData_Z_isCardinalAccessible`. Final exact-name and related-formula searches
  of the pinned Mathlib found no remaining duplicate (`duplicate-search.log`).
- Q2 Tau Ceti duplicates, on main and in open PRs: declined — upstream `6b499472c3` contains
  none of these files or declarations. Two live GitHub open-PR lexical searches returned zero
  matches with `incomplete_results=false`; the independent audit inspected #66093, #69364,
  #69366, #70402 and merged #66097 and found distinct APIs. This was not an exhaustive added-line
  scan of every open PR (`open-pr-search.json`).
- Q3 Hypotheses: declined — the dispositions below cover the retained declarations and section
  variables. Formation data are needed to state the relevant objects: regularity and order-bottom
  data for cardinal-filtered/accessibility and iteration predicates; local smallness for
  `shrinkCoyoneda` and square representables; the named diagrams, cocones and factorization data;
  and the specific colimit instances used to form those terms. `LocallySmall C` in iteration
  accessibility is now derived by `SmallObject.locallySmall I κ`. The two generic colimit lemmas
  use `HasCardinalFilteredColimits E κ` rather than all small colimits, and identity-left middle-
  functor accessibility uses `IsAccessibleCategory C` rather than local presentability.
  - **Local presentability and the WFS clause.** In the empty category with the small empty
    morphism property, the identity factorization exists vacuously but local presentability fails
    (there is no initial object), so removing local presentability falsifies `IsAccessibleWFS` in
    `isAccessibleWFS_of_isSmall`, `isAccessibleWFS_isomorphisms_top`, and `mk`/`of`. On `Type 0`,
    `(⊤, ⊤)` is not a WFS because `⊤.rlp` is the isomorphisms; this refutes dropping the WFS
    premise while retaining the other clauses.
  - **Named endpoint-presentability results.** In the locally finitely presentable chain `ω + 2`,
    compact objects are exactly `0` and the successors. For generator `ω ⟶ ω + 1`, the one-step
    middle object of `n ⟶ ω + 1` is `n`, but at the filtered colimit `ω ⟶ ω + 1` it is `ω + 1`,
    not the stage colimit `ω`. For generator `0 ⟶ ω`, the stages `0 ⟶ n` have middle object `0`,
    but the colimit `0 ⟶ ω` has middle object `ω`. The iteration then remains fixed, so these
    refute removal of source or target presentability from the named one-step, iteration and
    finite-filtered-colimit statements. Representability of `ω` also fails: the identity on `ω`
    does not factor through any finite stage.
  - **Colimit vertices and preservation.** A singleton diagram at `Hom(ℕ, -)` on `Type 0` has a
    non-finitely-accessible colimit: `ℕ` is the filtered colimit of its finite subsets but `id_ℕ`
    factors through none. For the interchange isomorphisms, take a singleton indexing category,
    `J = Discrete Bool`, `G` the diagram of two singleton sets, and the constant-singleton functor:
    its value at `1 ⊔ 1 = 2` is `1`, whereas the pointwise colimit is `2`, so the claimed
    interchange is not an isomorphism without vertex preservation.
  - **Smallness and local smallness.** Dropping `Small.{w} ι` permits a constant-singleton
    coproduct in `Type w` indexed by a non-`w`-small `ι`, which cannot exist in `Type w`.
    Dropping the coproduct existence premise is refuted by the two-object discrete category and
    `ι = Bool`. In `Type (w + 1)`, endomorphisms of an object `Type w` are not `w`-small, so the
    arrow category need not be locally `w`-small without the base local-smallness premise.
  - **Declined minimality claims.** Arbitrary non-small `I` is not a counterexample: the roadmap
    itself gives `I = ⊤` on sets as a positive accessible example. The chain examples concern the
    named construction and do not refute existential-`F` factorization variants or removal of
    local presentability from those variants. No conclusion-failing example is claimed for
    deleting endpoint presentability from existential variants, for deleting local presentability
    from the small-object construction, for a WFS without an accessible factorization, or for the
    stronger all-small-colimits assumption still used in the one-step/iteration implementation.
    A sharper specific-shapes refactor of the latter was not verified, so these premises remain
    with explicit `declined` status rather than a false necessity claim.
- Q4 Section variables: checked — the exact-base unused-section/argument lint and all three
  warning-fatal source replays pass. The derived iteration local-smallness instance was removed
  from the section binders; no hidden instance binder remains according to those checks.
- Q5 Proofs of at most 50 lines: checked — the 65 conservative declaration spans have maximum 36.
  The uniform-cardinal and wrapper deletions and direct reuse shortened the implementation.

Rules 1–37 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file, or stacked dependency is included.
All six generic colimit declarations are in `CategoryTheory.Functor`, the identity WFS is an
instance, and the retained identity block has production consumers. Each file is below 1,250
lines, the branch adds fewer than 3,000 lines, and no line exceeds 100 columns.
