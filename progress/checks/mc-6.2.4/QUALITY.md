# Declaration-specific quality pass

Candidate: `a9bd1025b3d11cf379d0083f94408e05590bc306`.

Every changed/new declaration is covered below, including private declarations and anonymous
instances. Q1 is duplication in Mathlib; Q2 is duplication in TauCeti/open PRs; Q3 is hypotheses;
Q4 is section variables/imports; Q5 is proof/declaration size. Actual searches are in
`reuse-initial.log`. Open-PR searching was declined under the no-PR-activity boundary. No
counterexample is claimed: every retained nonstructural hypothesis is explicitly marked
`declined` with its reason.

## `CategoryTheory/MorphismProperty/Colimits.lean`

Q4 for both declarations: **checked** — no new section-variable capture; the two declarations are
lemmas, not instances, because the index functor occurs only in their hypotheses. Q5 for both:
**checked** — maximum span 13.

* `IsStableUnderColimitsOfShape.of_final`
  * Q1 **checked** — searched `IsStableUnderColimitsOfShape.*Final`,
    `Final.*IsStableUnderColimitsOfShape`, and `Final.isColimitWhiskerEquiv`.
  * Q2 **checked** — same statement-expression and dual `IsStableUnderLimitsOfShape.of_initial`
    searches; no earlier replacement located.
  * Q3 **declined** — `I.Final` is used by the final-whisker equivalence;
    `P.IsStableUnderColimitsOfShape J` is the property transported to `J'`. No weakening supplied.
* `IsStableUnderLimitsOfShape.of_initial`
  * Q1 **checked** — searched `IsStableUnderLimitsOfShape.*Initial`,
    `Initial.*IsStableUnderLimitsOfShape`, and `Initial.isLimitWhiskerEquiv`.
  * Q2 **checked** — same expressions and the colimit/final dual; no replacement located.
  * Q3 **declined** — `I.Initial` and stability under limits in the source shape are used by the
    initial-whisker equivalence. No weakening supplied.

## `CategoryTheory/Functor/KanExtension/MorphismProperty.lean`

Q4 for all eight: **checked** — the left-Kan section variable is omitted from right/reindexing
lemmas that do not use it. Q5: **checked** — maximum span 41.

* `lan_map_mem`
  * Q1 **checked** — searched `lan.map.*MorphismProperty`, pointwise `coconeAt`, and stability
    under `CostructuredArrow` colimits.
  * Q2 **checked** — also searched `ran_map_mem`, lifting-class specializations, and the dual.
  * Q3 **declined** — ordinary Kan existence, pointwise existence for both diagrams, stability of
    `P` under each comma colimit, and componentwise `hτ` are all used by the statement/proof.
* `ran_map_mem`
  * Q1 **checked** — searched `ran.map.*MorphismProperty`, `coneAt`, and structured-arrow limits.
  * Q2 **checked** — searched the left dual and lifting-class specializations.
  * Q3 **declined** — the exact right-Kan, pointwise-Kan, limit-stability, and componentwise
    hypotheses displayed in the signature are used.
* `colimit_desc_precompose_coconeAt`
  * Q1 **checked** — searched `colimit.desc.*isoColimit`, `isoColimit.*lan.map`,
    `homEquiv_naturality_left_symm`, and `homEquiv_unit`.
  * Q2 **checked** — also searched the right dual and precomposition formulas.
  * Q3 **declined** — Kan existence, the displayed colimit, and `h : IsColimit` are required to
    state and identify the comparison; no replacement-naturality hypothesis was added.
* `limit_lift_comp_limMap_coneAt`
  * Q1 **checked** — searched `limit.lift.*isoLimit`, `isoLimit.*ran.map`, `limMap.*coneAt`, and
    `homEquiv_counit`.
  * Q2 **checked** — also searched the left dual and limit-map formulas.
  * Q3 **declined** — right-Kan existence, both displayed limits, and `h : IsLimit` are required.
* `colimit_desc_precompose_whisker_coconeAt`
  * Q1 **checked** — searched final reindexing of `colimit.desc`, `Final.colimitIso`, and
    `ι_colimitIso_hom_assoc`.
  * Q2 **checked** — also searched the initial/limit dual and iterated whiskering.
  * Q3 **declined** — `e.Final` and the source colimit are used by `Final.colimitIso`.
* `limit_lift_comp_limMap_whisker_coneAt`
  * Q1 **checked** — searched initial reindexing of `limit.lift`, `limMap`, and
    `Initial.limitIso`.
  * Q2 **checked** — also searched the final/colimit dual and cone whiskering.
  * Q3 **declined** — `e.Initial` and both source limits are used by the limit comparison.
* `colimit_desc_precompose_whisker_coconeAt_mem_iff`
  * Q1 **checked** — searched the reindexed equation plus `cancel_left_of_respectsIso` and
    `RespectsIso` cancellation.
  * Q2 **checked** — also searched the right membership criterion and ordinary characteristic
    equation; this is a new composition of those APIs, not a replacement.
  * Q3 **declined** — `P.RespectsIso`, `e.Final`, Kan/colimit existence, and `h : IsColimit` are
    used to cancel both isomorphisms.
* `limit_lift_comp_limMap_whisker_coneAt_mem_iff`
  * Q1 **checked** — searched the reindexed equation plus `cancel_right_of_respectsIso`.
  * Q2 **checked** — also searched the left membership criterion and ordinary characteristic
    equation.
  * Q3 **declined** — `P.RespectsIso`, `e.Initial`, right-Kan existence, both limits, and
    `h : IsLimit` are used.

## `CategoryTheory/Comma/StructuredArrow/KanExtension.lean`

Q4 for all declarations: **checked** — the unused lifting-property import was removed. Q5:
**checked** — maximum span 34.

* `TwoSquare.costructuredArrowProj` and `TwoSquare.structuredArrowProj`
  * Q1 **checked** — searched `TwoSquare.*costructuredArrow`, `TwoSquare.*structuredArrow`, and
    `CostructuredArrow.ι`/`StructuredArrow.ι`.
  * Q2 **checked** — searched comma-projection Guitart squares and both duals; no earlier square
    with these projections was located.
  * Q3 **declined** — only the category and functor data required to form the squares are present.
* `costructuredArrowProj_app` and `structuredArrowProj_app`
  * Q1 **checked** — searched the two square names and canonical-arrow component equations.
  * Q2 **checked** — no duplicate equation was located; these are required public computation
    rules, now with docstrings.
  * Q3 **n/a** — no additional hypotheses beyond the square data.
* The two `GuitartExact` instances
  * Q1 **checked** — searched `guitartExact_iff_final`, `guitartExact_iff_initial`, and
    terminal/initial comma equivalences.
  * Q2 **checked** — searched both opposite and projection forms; no duplicate instance located.
  * Q3 **declined** — only the categories/functors in the square are assumed; the terminal/initial
    `PUnit` witnesses are constructed internally.
* `hasPointwiseLeftKanExtensionAt_costructuredArrowProj` and
  `hasPointwiseRightKanExtensionAt_structuredArrowProj`
  * Q1 **checked** — searched `hasPointwiseLeftKanExtensionAt_iff` and
    `hasPointwiseRightKanExtensionAt_iff` plus both exactness criteria.
  * Q2 **checked** — no earlier projection specialization was located.
  * Q3 **declined** — the displayed `HasColimit`/`HasLimit` is exactly the pointwise-Kan existence
    condition. These lemmas are consumed explicitly in the main replacement proofs.
* `CostructuredArrow.projFiber` and `StructuredArrow.projFiber`
  * Q1 **checked** — searched `projFiber`, strict fiber/fibre inclusion, and structured/costructured
    fiber constructors.
  * Q2 **checked** — no existing strict-fiber inclusion with these projections was located.
  * Q3 **declined** — only category/functor data is used; exposure is justified because object and
    map statements need the included object and arrow.
* `projFiber_obj` in both namespaces
  * Q1 **checked** — searched `projFiber_obj`, `toStructuredArrow`, and `toCostructuredArrow`.
  * Q2 **checked** — no public object equation existed; both are exercised by bare `simp` in the
    consumer.
  * Q3 **n/a** — no additional hypotheses beyond the fiber data.
* `projFiber_map_right_left` and `projFiber_map_left_right`
  * Q1 **checked** — searched `projFiber_map`, `Discrete.eqToHom`, and strict-fiber map equations.
  * Q2 **checked** — the former eqToHom-only private steps were generalized to arbitrary discrete
    morphisms, rather than duplicated.
  * Q3 **declined** — the displayed discrete morphism `g` is the only input; the proof uses
    `Discrete.eq_of_hom` and the explicit identity source map.
* The `Initial` and `Final` strict-fiber instances
  * Q1 **checked** — searched `isConnected_of_isInitial`, `isConnected_of_isTerminal`, and strict
    fiber initial/final constructions.
  * Q2 **checked** — no existing instance with this strict-fiber shape was located.
  * Q3 **declined** — only category/functor data is used; initial/terminal objects and uniqueness
    are proved internally, without `HEq` or transport case repairs.
* `trivialFibrations_ran_comp_costructuredArrowProj`
  * Q1 **checked** — searched `ran_map_mem`, `StructuredArrow.pre`, and stability under initial
    reindexing.
  * Q2 **checked** — searched the original projection lifting result and its left dual.
  * Q3 **declined** — `e.IsEquivalence` supplies the inverse `StructuredArrow.pre` equivalence;
    right-Kan and pointwise-Kan existence and componentwise `hτ` are required by `ran_map_mem`.
* `trivialCofibrations_lan_comp_structuredArrowProj`
  * Q1 **checked** — searched `lan_map_mem`, `CostructuredArrow.pre`, and stability under final
    reindexing.
  * Q2 **checked** — searched the original projection lifting result and its right dual.
  * Q3 **declined** — `e.IsEquivalence`, left-Kan and pointwise-Kan existence, and componentwise
    `hτ` are used for the same reason as the dual.

Private declarations:

* `terminalPUnit` and `initialPUnit`
  * Q1 **checked** — searched `IsTerminal.ofUniqueHom`, `IsInitial.ofUniqueHom`, and discrete
    `PUnit` terminal/initial witnesses.
  * Q2 **checked** — these are private proof-specific witnesses for the Guitart squares, not a new
    public parallel API.
  * Q3 **n/a** — no external hypotheses; uniqueness follows from `PUnit` and discrete subsingletons.
  * Q5 **checked** — both are below the file maximum.
* `projFiberInitialObject` and `projFiberTerminalObject`
  * Q1 **checked** — searched strict-fiber initial/terminal object formulas and nested comma
    constructors.
  * Q2 **checked** — these are private witnesses used only in the corresponding instances.
  * Q3 **declined** — the displayed nested comma object `X` and category data are required to
    define the witness.
  * Q5 **checked** — both are below the file maximum.
* `projFiberInitialObject_hom_right_left` and `projFiberTerminalObject_hom_left_right`
  * Q1 **checked** — searched the nested projection formulas and `StructuredArrow.hom_ext` /
    `CostructuredArrow.hom_ext`.
  * Q2 **checked** — these are private computation lemmas for the two uniqueness proofs.
  * Q3 **n/a** — the identities are definitional and stated with `:= (rfl)`.
  * Q5 **checked** — both are below the file maximum.

## `AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`

Q4 for all eight: **checked** — `hM'` is omitted from both per-object helpers; no hidden
accessibility instance is introduced. Q5: **checked** — maximum span 50.

* `isCofibrant_restrict_costructuredArrowProj_accessibleProjectiveModelCategory`
  * Q1 **checked** — searched `isCofibrant.*whiskeringLeft`, projection restriction,
    `isCofibrant_iff_of_isInitial`, and the `ran` lifting argument.
  * Q2 **checked** — also searched the injective/fibrant dual and transported restrictions.
  * Q3 **declined** — `hM` constructs the source projective structure, `hMmax` constructs the
    lifted comma structure, and `hF` is the projective cofibrancy transported by the proof.
* `isFibrant_restrict_structuredArrowProj_accessibleInjectiveModelCategory`
  * Q1 **checked** — searched `isFibrant.*whiskeringLeft`, projection restriction,
    `isFibrant_iff_of_isTerminal`, and the `lan` lifting argument.
  * Q2 **checked** — also searched the projective/cofibrant dual and transported restrictions.
  * Q3 **declined** — `hM`, `hMmax`, and `hF` are required for the source/target injective
    structures and the fibrancy premise, respectively.
* `weakEquivalence_leftKan_app_iff_isHomotopyColimitCocone`
  * Q1 **checked** — searched the replacement criterion, reindexed characteristic equation, and
    `weakEquivalence_precomp_iff`.
  * Q2 **checked** — also searched the right per-object criterion and pointwise-Kan formulas.
  * Q3 **declined** — `hM` and `hMmax` are required for source/comma structures;
    `f.HasLeftKanExtension` is required to state the comparison; `hτ` is the levelwise weak
    equivalence and `hF'` the projective cofibrancy used by the replacement criterion.
* `weakEquivalence_rightKan_app_iff_isHomotopyLimitCone`
  * Q1 **checked** — searched the injective replacement criterion, reindexed limit equation, and
    `weakEquivalence_postcomp_iff`.
  * Q2 **checked** — also searched the left per-object criterion and right-Kan formulas.
  * Q3 **declined** — `hM`, `hMmax`, `f.HasRightKanExtension`, levelwise `hτ`, and injective
    fibrancy of `F'` are all used by the statement/proof.
* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone`
  * Q1 **checked** — searched the exact name, comma pointwise homotopy-Kan criteria, and HTT duals.
  * Q2 **checked** — no existing criterion with the lifted comma universal property was located.
  * Q3 **declined** — `hM`, `hM'`, and `hMmax` are required at the three actual diagram universes;
    the source/target localizations are canonical, so no additional localization hypothesis occurs.
* `isHomotopyRightKanExtension_iff_isHomotopyLimitCone`
  * Q1 **checked** — searched the exact name and the left dual.
  * Q2 **checked** — no existing right criterion was located.
  * Q3 **declined** — `hM`, `hM'`, and `hMmax` are required for source, target, and comma diagrams.
* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone_of_localization`
  * Q1 **checked** — searched the exact name and `isHomotopyLeftKanExtension_iff` /
    `isHomotopyColimitCocone_iff` transport.
  * Q2 **checked** — no arbitrary-localization version existed in the checkout.
  * Q3 **declined** — the three accessibility instances and `L`, `LD`, `LD'` localization
    instances are exactly those used by the transport theorem.
* `isHomotopyRightKanExtension_iff_isHomotopyLimitCone_of_localization`
  * Q1 **checked** — searched the exact name and `isHomotopyRightKanExtension_iff` /
    `isHomotopyLimitCone_iff` transport, including the timed-out dual route.
  * Q2 **checked** — no arbitrary-localization right criterion existed in the checkout.
  * Q3 **declined** — the three accessibility instances and three arbitrary localization instances
    are required; the calc proof adds no heartbeat or hidden replacement hypothesis.

## Q4 import/section review and Q5 totals

Q4 **checked** — direct import dependencies were rebuilt after every edit; the flagged lifting
import was removed, and no broad `import Mathlib`, hidden `with_unfolding_all`, or compatibility
alias was added. Q5 **checked** — the final independent span script reports 10 declarations/max 13,
8/max 41, 24/max 34, and 86/max 50 across the four files. All lines are at most 100 characters.
