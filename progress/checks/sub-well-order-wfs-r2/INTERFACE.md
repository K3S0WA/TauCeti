# Pre-proof interface plan

Baseline: `861782d94ffb87328fde8662ff82b2ebc88824f8`; exact base
`b6b2d08d64b6f2d9b41875c56f4695859492ee98`. This was written after reading all eight
modules, the review rules/rubrics, the old consumer and validation evidence, and after
`review-initial.log` and `reuse-initial.log` existed. No Lean edit preceded it.

## Final paths and namespaces

The final paths are the seven unchanged paths below plus
`TauCeti/AlgebraicTopology/Reedy/WellOrder/WeakFactorizationSystem.lean`, renamed from
`WellOrder/WFS.lean` with no forwarding module:

* `WellOrder/Latching.lean`
* `WellOrder/Interval.lean`
* `WellOrder/Lifting.lean`
* `WellOrder/Recursion.lean`
* `WellOrder/Factorization/Basic.lean`
* `WellOrder/Factorization/Recursion.lean`
* `WellOrder/Factorization/Assembly.lean`
* `WellOrder/WeakFactorizationSystem.lean`

The categorical API remains in `CategoryTheory.MorphismProperty` and
`CategoryTheory.MorphismProperty.WellOrder`; interval factorizations and lifts remain in
the respective `FactorizationOn` and `LiftOn` namespaces. The two purely order-theoretic
constructions `iicToIio` and `iicIioSuccEquiv` move to `WellOrder` in `Interval.lean`:
their statements contain no lifting data, so making them private lifting helpers would be
under-exposure. No compatibility aliases will survive these moves.

## Exact public declaration list and consumers

A named consumer below means an actual current cross-module use or the characteristic
equation needed by such a use. The two final instances are the external products.

### `Latching.lean`

* `WellOrder.restriction`, `WellOrder.restrictionMap` — `Interval`, `Lifting`, `Recursion`,
  and `Factorization/Basic` use the strict-prefix diagrams and maps.
* `WellOrder.latchingIndexIioFunctor`, `latchingIndexIioInverse`,
  `MorphismProperty.latchingIndexIioEquivalence` — the first two are the computational
  fields of the public equivalence; the equivalence is used by `Interval`, `Lifting`,
  `Factorization/Basic`, and `Factorization/Assembly`.
* `latchingIndexIioEquivalence_inverse_obj_functor_obj` and
  `latchingIndexIioEquivalence_functor_obj_inverse_obj` — the characteristic object
  equations; the second is used in `Factorization/Assembly`, and the first is the required
  symmetric simp normal form for external users.
* `WellOrder.iicTopIioEquiv`, `iicTopLatchingEquivalence` — the closed/ambient index
  comparison used by `Interval` and `Factorization/Assembly`.

### `Interval.lean`

* `WellOrder.iicDiagram` — closed-interval diagrams used throughout factorization.
* `WellOrder.iicToIio`, `WellOrder.iicIioSuccEquiv` — general order embeddings/equivalences,
  relocated here and consumed by both lift and factorization restriction/reindexing.
* `WellOrder.iicTopLatchingDiagramIso`, its `hom_app`/`inv_app` component equations,
  `iicTopLatchingObjIso`, and `ι_iicTopLatchingObjIso_hom` — the general latching comparison;
  the object iso and injection equation are consumed by `Factorization/Assembly`.
* `ToLast.Compatible`, `toLast`, `toLast_app_of_lt`, `toLast_app_top` — the public
  append-to-last construction and its complete component API, used by `Factorization/Basic`.
* `FromLast.Compatible`, `fromLast`, `fromLast_app_of_lt`, `fromLast_app_top` — the parallel
  outgoing construction and component API, also used by `Factorization/Basic`.
* `fixedCocone`, `toLastFixed`, `toLastFixed_app_of_lt`, `toLastFixed_app_top` — fixed
  boundary extension used by `Lifting` and `Recursion`.

### `Lifting.lean`

* `WellOrder.LiftOn` — the named partial-lift structure consumed by `Recursion`.
* `LiftOn.extend` — the one-stage extension consumed by `Recursion`.
* `LiftOn.extend_l_app_of_lt` — the public old-component equation needed by recursion.
  The two `LiftOn.fac_left`/`fac_right` fields characterize the new diagonal equations.
  The old body-revealing `extend_l_app` becomes private.

### `Factorization/Basic.lean`

* `WellOrder.subsetDiagram`, `subsetMap`, `FactorizationOn`, and
  `FactorizationOn.fac_app` — the public partial-factorization vocabulary used by lifting,
  recursion, and assembly.
* `FactorizationOn.targetCocone` with point/leg component equations — the boundary cocone
  used by `Factorization/Recursion` and `Factorization/Assembly`.
* `FactorizationOn.topI` with strict/top component equations — the relative-latching square
  used by recursion and assembly.
* `FactorizationOn.corner` — the selected relative-latching corner used by recursion and
  assembly.
* `FactorizationOn.newCocone` with its strict-leg equation — the appended cocone used by
  recursion and assembly; consumers use equations, not its body.
* `FactorizationOn.extendI`, `extendP`, `extend`, and
  `extendI_app_of_lt`, `extendP_app_of_lt`, `extendI_app_top`, `extendP_app_top` — the
  one-stage factorization and component API used by recursion and assembly.

### `WellOrder/Recursion.lean`

* `LiftOn.hasLiftingProperty_of_reedyLeft` — lifting theorem consumed by the final WFS.
* `FactorizationOn.restrictIic` and its `Z_obj`, `i_app`, `p_app` equations — closed-interval
  restriction used by recursion and assembly.
* `WellOrder.factorizationPresheaf` — the section type used by recursion and assembly. Its
  object reduction is part of the section statements, not merely a proof convenience.
* `FactorizationOn.stage`, `congr_Z_map`, `congr_i_app`, `congr_p_app`, and `compareObj` —
  section compatibility API used by assembly and by the characteristic glue equations.
* `FactorizationOn.glue` with public `glue_Z_obj`, `glue_Z_map`, `glue_i_app`, `glue_p_app`
  equations — compatible-family assembly used by both factorization modules.
* `FactorizationOn.restrictIicOfLT` and its component equations — strict-to-closed
  restriction used by both factorization modules.
* `FactorizationOn.natTrans_heq_of_heq_app` — heterogeneous component extensionality used
  by recursion and assembly. The initial searches found no existing NatTrans equivalent.
* `FactorizationOn.restrictIicOfLT_glue` — the recovery equation used by both modules.

### `Factorization/Recursion.lean`

* `FactorizationOn.empty`, `closedSection`, `initial`, `inductionData`, and
  `transfiniteSection` — the recursion data and chosen section consumed by assembly.
  These are constructions rather than existential assertions.

### `Factorization/Assembly.lean`

* `FactorizationOn.hasFactorization_reedyLeft_nonempty` — the nonempty-order factorization
  instance consumed by `WeakFactorizationSystem` and available for direct instantiation.

### `WeakFactorizationSystem.lean`

* `MorphismProperty.hasFactorization_reedyLeft` — public factorization result, including
  empty and nonempty well-orders.
* `MorphismProperty.isWeakFactorizationSystem_reedyLeft` — public Reedy/levelwise WFS,
  including empty and nonempty well-orders.

## Private implementation surface

The thirteen note-23B candidates are resolved as follows. `compatible_i`, `compatible_p`,
`ofCoconeFixedIso`, `newLift`, `compatible_newLift`, `reindexSucc`, `glueZ`, `glueI`, and
`glueP` are private single-file implementation helpers. `iicTopLatchingDiagramIso`,
`iicToIio`, `iicIioSuccEquiv`, and `compareObj` remain public because they are respectively
the general diagram comparison, two general order constructions, and the section equality
needed to state glue's map equation; privatizing them would hide reusable infrastructure.
`iicToIio` and `iicIioSuccEquiv` move to their earlier canonical file.

Also private are `ToLast.app`, `ToLast.naturality`, `FromLast.app`, `FromLast.naturality`,
the two `ofCoconeFixedIso` component lemmas, `topIio`, and all existing private assembly
and recursion helpers. The unused private `restriction_totalZ` and `restrictionMap_totalI`
are deleted rather than kept as definitional-equality tests.

## Remaining `@[expose]` attributes and why

The initial approximately thirty exposures are not retained wholesale. Bodies of `toLast`,
`fromLast`, `ofCoconeFixedIso`, `LiftOn.extend`, `FactorizationOn.restrictIic`,
`restrictIicOfLT`, `glue`, `glueZ/I/P`, `topI`, `newCocone`, and the latching diagram/object
isomorphisms are hidden behind the equations above. `@[expose]` on private declarations is
removed as redundant.

The remaining exposures are limited to:

* `latchingIndexIioFunctor`, `latchingIndexIioInverse`, `latchingIndexIioEquivalence`,
  `iicTopIioEquiv`, and `iicTopLatchingEquivalence`: downstream index-category computations
  use the object values of these equivalences, not only existence of an isomorphism.
* `ToLast.Compatible` and `FromLast.Compatible`: these are public predicates whose defining
  universally quantified compatibility condition is the API consumers must intro/apply.
* `fixedCocone`: the cocone occurs in the type of `toLastFixed`'s compatibility argument and
  its legs must compute when a caller supplies that argument.
* `targetCocone`: its point occurs in the types of the corner maps; the point must compute to
  `Y.obj j` for those map statements to type-check (the rule's functor/cocone exception).
* `initial`, `inductionData`, and `transfiniteSection`: assembly computes minimum,
  successor, and limit stages through these chosen recursion values. If this round can
  replace those reductions by exported stage equations, the exposures will be removed and
  this list updated.
* `factorizationPresheaf` (with `implicit_reducible`): section values in public statements
  must compute to `FactorizationOn` on closed intervals.

Every other removed exposure is replaced by a named component or unfolding equation; any
build failure will be fixed by improving that equation, not by silently restoring exposure.

## Generality, duals, placement, and names

The main statements remain for an arbitrary small linear well-order, an arbitrary category
with the displayed colimits/pushouts, and arbitrary morphism classes with exactly the used
factorization/lifting hypotheses. Empty orders stay covered. No hidden model-structure or
nonempty premise is added. Helpers retain only the order and categorical structure their
statements use. `ToLast` and `FromLast` are both kept; no opposite-category encoding is
introduced merely to identify them, since their cocone direction is shared while their map
direction is genuinely parallel. The searches included matching/cone/opposite forms.

`iicToIio` and `iicIioSuccEquiv` move to `Interval.lean`; `iicTopLatchingDiagramIso` stays
with the latching comparison; glue remains in `WellOrder/Recursion.lean`; global assembly
stays in `Factorization/Assembly.lean`. New equation names follow the left-hand projection
and conclusion (`glue_Z_map`, `extend_l_app_of_lt`, `iicTopLatchingDiagramIso_hom_app`).
`WeakFactorizationSystem.lean` spells out the subject of the two final instances and the old
`WFS` path disappears in the same commit.

## Bounded shared-recursion decision

`LiftOn` and `FactorizationOn` already share Mathlib's actual recursion engine:
`Functor.WellOrderInductionData`, `sectionsMk`, and its surjectivity theorem. Their remaining
recursion data differ in the type of a section, the successor reindexing (a glued
factorization versus `reindexSucc`), the extension witness (a corner factorization versus a
lifting property), and the recovery equations. A common wrapper would therefore be a new
framework with two instantiations and no additional mathematical content. The bounded
decision is not to add that speculative abstraction; shared variables will remove repeated
lifting hypotheses and both constructions will continue to reuse Mathlib's recursion API.

# Final interface reconciliation (head `74222803af323375228303ee29570fd9f37812cc`)

The pre-proof plan above is retained for its decision history. The following is the exact
interface at the final head; it supersedes the plan where implementation exposed an actual
type-computation constraint. There are **84 public** and **88 private** source declarations.
Names below are relative to `CategoryTheory.MorphismProperty` unless a full name is shown.

## Final public declarations and consumers

### `Latching.lean` (9)

* `WellOrder.restriction`, `WellOrder.restrictionMap` — strict-prefix diagrams and maps used
  by `Interval`, `Lifting`, `Recursion`, and `Factorization/Basic`.
* `WellOrder.latchingIndexIioFunctor`, `WellOrder.latchingIndexIioInverse`, and
  `latchingIndexIioEquivalence` — the computational strict-prefix/latching equivalence used
  by `Interval`, `Lifting`, `Factorization/Basic`, and `Factorization/Assembly`.
* `latchingIndexIioEquivalence_inverse_obj_functor_obj` and
  `latchingIndexIioEquivalence_functor_obj_inverse_obj` — its two characteristic object
  equations; the first is used by `Lifting`, the second by `Factorization/Assembly`, and both
  are the external simp API.
* `WellOrder.iicTopIioEquiv`, `WellOrder.iicTopLatchingEquivalence` — the closed/ambient
  latching-index comparison used by `Interval` and `Factorization/Assembly`.

### `Interval.lean` (26)

* `CategoryTheory.NatTrans.heq_of_heq_app` — heterogeneous natural-transformation
  extensionality used by `Recursion`, `Factorization/Recursion`, and
  `Factorization/Assembly`.
* `WellOrder.iicDiagram` — closed-interval diagrams used by `Factorization/Basic` and
  `Factorization/Assembly`.
* `WellOrder.natTransIioBot` — the shared empty-prefix map used by `Recursion` and
  `Factorization/Recursion`.
* `WellOrder.iicToIio`, `WellOrder.iicToIio_apply`, and `WellOrder.iicToIio_le` — the
  closed-to-strict inclusion and its characteristic value/order API, used by both recursion
  files.
* `WellOrder.topIio` — the strict-prefix/top inclusion required by the exposed appended
  cocone in `Factorization/Basic`.
* `WellOrder.iicIioSuccEquiv` and `WellOrder.iicIioSuccEquiv_symm_apply` — successor
  reindexing and its external component equation, used by `Recursion`.
* `WellOrder.iicTopLatchingDiagramIso`, `iicTopLatchingDiagramIso_hom_app`,
  `iicTopLatchingDiagramIso_inv_app`, `iicTopLatchingObjIso`, and
  `ι_iicTopLatchingObjIso_hom` — the latching comparison and characteristic API used by
  `Factorization/Assembly`.
* `WellOrder.ToLast.Compatible`, `toLast`, `toLast_app_of_lt`, and `toLast_app_top` —
  incoming extension and its complete component API, used by `Factorization/Basic`.
* `WellOrder.FromLast.Compatible`, `fromLast`, `fromLast_app_of_lt`, and `fromLast_app_top`
  — outgoing extension and its complete component API, also used by `Factorization/Basic`.
* `WellOrder.fixedCocone`, `toLastFixed`, `toLastFixed_app_of_lt`, and `toLastFixed_app_top`
  — fixed-boundary extension and its component API, used by `Lifting` and `Recursion`.

### `Lifting.lean` (3)

* `WellOrder.LiftOn` — the partial-lift structure consumed by `Recursion`.
* `WellOrder.LiftOn.extend` — one-stage diagonal extension consumed by `Recursion`.
* `WellOrder.LiftOn.extend_l_app_of_lt` — the old-component equation consumed by recursion;
  the two structure fields give the new diagonal equations.

### `WellOrder/Recursion.lean` (20)

* `WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft` — lifting result used by the final WFS.
* `WellOrder.factorizationPresheaf` — section type used by both factorization modules.
* `FactorizationOn.restrictIic`, `restrictIic_Z_obj`, `restrictIic_i_app`, and
  `restrictIic_p_app` — closed-interval restriction and its component API, used by recursion
  and assembly.
* `FactorizationOn.stage`, `congr_Z_map`, `congr_i_app`, `congr_p_app`, and `compareObj` —
  compatible-section API used by the glue construction and global assembly.
* `FactorizationOn.glue`, `glue_Z_obj`, `glue_i_app`, and `glue_p_app` — compatible-family
  factorization assembly and its characteristic API, used by both factorization modules.
* `FactorizationOn.restrictIicOfLT`, `restrictIicOfLT_Z_obj`, `restrictIicOfLT_i_app`,
  `restrictIicOfLT_p_app`, and `restrictIicOfLT_glue` — strict-to-closed restriction,
  component equations, and recovery equation used by both factorization modules.

### `Factorization/Basic.lean` (18)

* `WellOrder.subsetDiagram`, `subsetMap`, `FactorizationOn`, and `FactorizationOn.fac_app` —
  partial-factorization vocabulary used by lifting, recursion, and assembly.
* `FactorizationOn.targetCocone` — the boundary cocone used by recursion and assembly.
* `FactorizationOn.topI`, `topI_app_of_lt`, and `topI_app_top` — the first corner map and its
  component API, used by recursion and assembly.
* `FactorizationOn.corner` — the relative-latching corner used by recursion and assembly.
* `FactorizationOn.newCocone` and `newCocone_ι_app_heq` — the appended cocone and its strict
  leg equation, used by `Factorization/Recursion` and `Factorization/Assembly`.
* `FactorizationOn.extendI`, `extendP`, `extend`, and
  `extendI_app_of_lt`, `extendP_app_of_lt`, `extendI_app_top`, `extendP_app_top` — one-stage
  factorization and its component API, used by recursion and assembly.

### `Factorization/Recursion.lean` (5)

* `FactorizationOn.empty`, `closedSection`, `initial`, `inductionData`, and
  `transfiniteSection` — recursion data and the chosen compatible section consumed by
  `Factorization/Assembly`.

### `Factorization/Assembly.lean` (1)

* `FactorizationOn.hasFactorization_reedyLeft_nonempty` — nonempty factorization instance
  consumed by `WeakFactorizationSystem` and the external consumer's nonempty branch.

### `WeakFactorizationSystem.lean` (2)

* `hasFactorization_reedyLeft` and `isWeakFactorizationSystem_reedyLeft` — the two public
  products, exercised by the external consumer at both `Fin 2` and `Fin 0`.

## Final private-surface decisions

The thirteen candidates are resolved as follows. `compatible_i`, `compatible_p`,
`ofCoconeFixedIso`, `newLift`, `compatible_newLift`, and `reindexSucc` are private.
`glueZ`, `glueI`, and `glueP` no longer exist: their data fields are inlined in `glue`,
while the two substantial naturality proofs are private `glue_i_naturality` and
`glue_p_naturality`. `iicTopLatchingDiagramIso`, `iicToIio`, `iicIioSuccEquiv`, and
`compareObj` remain public general/characteristic infrastructure. `topIio` moved from
`Factorization/Basic` to `Interval`, also publicly, because the exposed cocone's statement
must compute through it. `NatTrans.heq_of_heq_app` is no longer under `FactorizationOn`.
No compatibility declaration or forwarding module was added.

## Every remaining exposure attribute (20)

The final source has 20 `expose` attributes. Each is required by computation in a public
statement, not merely to make a proof close:

* `latchingIndexIioFunctor`, `latchingIndexIioInverse`, `latchingIndexIioEquivalence`,
  `iicTopIioEquiv`, and `iicTopLatchingEquivalence` — downstream latching-diagram and index
  equality statements compute through the object values of these functors/equivalences.
* `iicToIio`, `topIio`, and `iicIioSuccEquiv` — restriction, appended-cocone, and successor
  reindexing map statements do not type-check without these object values.
* `ToLast.Compatible`, `FromLast.Compatible`, and `fixedCocone` (also
  `implicit_reducible`) — compatibility proof arguments and their expected types must reduce
  at `implicit` transparency; the component equations cover the resulting maps.
* `targetCocone` — its point must compute to `Y.obj j` for the relative-latching corner types.
* `newCocone` (also `implicit_reducible`) — its point must compute to the selected
  factorization object `hf.Z` in extension and stage-isomorphism statements.
* `initial`, `inductionData`, and `transfiniteSection` — assembly's minimum, successor, and
  limit stage equations compute through the chosen recursion data.
* `restrictIic` and `restrictIicOfLT` — their component equality statements require the
  restricted intermediate diagram to compute.
* `factorizationPresheaf` (also `implicit_reducible`) — section values in public statements
  must compute to `FactorizationOn` on closed intervals.
* `glue` — assembly's comparison-map types require the glued intermediate objects to compute.
  Its data is inline, so this exposure does not expose private helper declarations; public
  component equations and private naturality proofs provide the characteristic API.

All other bodies, including `toLast`, `fromLast`, `ofCoconeFixedIso`, `LiftOn.extend`,
`extendI`, and `extendP`, remain unexposed with named component equations.

## Final shared-recursion conclusion

No new recursion framework was added. Both constructions reuse
`Functor.WellOrderInductionData` and `sectionsMk`; their section types, successor
reindexing, extension witnesses, and recovery equations differ, so the proposed common
wrapper would add abstraction without sharing a further mathematical step. The bounded
investigation therefore ended with the existing Mathlib recursion engine as the shared
construction, while repeated lifting hypotheses, the stage proposition, empty maps, the
large `hZ` steps, and the append order split were factored locally.

# Canonical-placement repair (final head `4bd98570ee98e0956e2e7b08841fe3c7a626991f`)

The preceding final reconciliation identified the right namespace but the wrong file for the
fully general heterogeneous natural-transformation lemma. That placement is now corrected.

## Final changed modules and public inventory

The exact-base change now has nine files: the eight Reedy well-order files plus the existing
canonical `TauCeti/CategoryTheory/NatTrans.lean`. `NatTrans.heq_of_heq_app` is declared only in
that canonical file and removed from `Interval.lean`; there is no alias. The canonical file
already contains `NatTrans.app_eq_of_iso`, `TauCeti.stageNaturalOfCommonPresentations`, and
`TauCeti.extendOfObjectPresentations`; those three pre-existing public declarations are
unchanged but are included in the full-file quality review.

There are **84 PR-added public declarations and 88 PR-added private declarations**. Including
the three pre-existing canonical public declarations, the complete changed-file review covers
**175 source declarations: 87 public and 88 private**. The earlier public lists remain exact
for the PR-added API except that `CategoryTheory.NatTrans.heq_of_heq_app` belongs to
`CategoryTheory/NatTrans.lean`, not `Interval.lean`. The final environment/lint count is **483**
including generated declarations.

The new import is proof-only at each of its three direct users:

```lean
import TauCeti.CategoryTheory.NatTrans
```

It appears only in `WellOrder/Recursion.lean`, `Factorization/Recursion.lean`, and
`Factorization/Assembly.lean`. No public statement mentions the lemma, so a public re-export
would be unnecessary.

## Exact build/importer closure

The final build has 11 modules: the nine changed modules and the two pre-existing direct
consumers of the canonical module:

* `TauCeti.CategoryTheory.Functor.KanExtension.Stage.Recovery.Basic`;
* `TauCeti.CategoryTheory.Shift.CommShift.Two`.

`TauCeti.CategoryTheory.NatTrans` has five direct importers after the change: those two
pre-existing consumers plus `WellOrder/Recursion`, `Factorization/Recursion`, and
`Factorization/Assembly`. The other direct-importer edges are unchanged: `Latching → Interval`;
`Interval → Lifting` and `Factorization/Basic`; `Lifting → Recursion`;
`Recursion → Factorization/Recursion`; `Factorization/Basic → Lifting`;
`Factorization/Recursion → Assembly`; and `Assembly → WeakFactorizationSystem`. No Tau Ceti
module directly imports `WeakFactorizationSystem`.

## Dispositions of the five preceding import leads

1. `Interval → Mathlib.Order.Interval.Set.SuccPred`: **retained publicly**. The public
   `iicIioSuccEquiv` statement and its component lemmas use `SuccOrder` and `Order.succ`.
2. `Latching → TauCeti.AlgebraicTopology.Reedy.Pair`: **retained publicly**. The latching and
   relative-latching types, constructors, and instances occur in the public statements.
3. `Latching → Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg`: **retained
   publicly**. The exposed strict-prefix restriction and cocone statements compute through
   `Set.principalSegIio`.
4. `Recursion → Mathlib.Order.Interval.Set.SuccPred`: **resolved by deletion**. `Interval`
   already publicly re-exports this module, so the direct import was redundant.
5. `WeakFactorizationSystem → Factorization.Assembly`: **retained publicly**. Instance inference
   for the public factorization result needs `hasFactorization_reedyLeft_nonempty`.

The three new canonical `NatTrans` imports produce no additional lead: the imported lemma is
used directly in each file's proofs and only proof visibility is required.

## Unchanged API/exposure and quality counts

The thirteen visibility decisions and all 20 statement-level exposure justifications above are
unchanged. The final quality artifacts now contain 175 Q1–Q5 entries and **348** full-text
searches (175 declaration statements, 110 long-proof goals, 57 `have` fragments, and six
dual-family searches). Declaration spans cover all 175 declarations, with maximum 49. The two
private component `rfl`s remain within the explicitly allowed component-computation exception.
