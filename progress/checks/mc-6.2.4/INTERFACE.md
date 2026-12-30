# MC §6.2.4 continuation interface

Base: `cfdf2e72630b81767138552d4b9a661333267a6d` on
`mc/diagram-pointwise-kan`. Continue the four preserved sources; the stale `Main.lean`
prototype is not an input. No inserter import or history is needed. No other roadmap row is
included.

## Universes and common variables

Let `D : Type w`, `D' : Type w'` be small categories and `M : Type u` a model category with
`Category.{v} M`. The independent-universe results use

* `hM : IsAccessibleModel.{w} M` for the projective/injective structures on `D ⥤ M`;
* `hM' : IsAccessibleModel.{w'} M` for those on `D' ⥤ M`;
* `hMmax : IsAccessibleModel.{max w w'} M` for those on comma-indexed diagrams.

The last universe is exactly the comma-object universe. Raw comma morphisms are in `w`, so a
raw comma is not generally a `SmallCategory` when `w ≠ w'`. The criteria therefore use the
canonically equivalent small shapes `ULiftHom.{w'} (CostructuredArrow f d')` and
`ULiftHom.{w'} (StructuredArrow d' f)`. Searches found no parallel transported model-structure
API in this checkout. The existing accessible diagram structure is used only on these small
shapes, with the original diagrams and induced (co)cones whiskered by `ULiftHom.down`.

Write `W := weakEquivalences M`, `Φ := restrictionLocalizerMorphism W f`, and use canonical
localizations `W.Q`, `(W.functorCategory D).Q`, and `(W.functorCategory D').Q` in the main
criteria. The `_of_localization` corollaries quantify over arbitrary `L`, `LD`, and `LD'`, while
retaining canonical comma localizations; localization-independence already covers other comma
localizations.

For `η : F ⟶ Φ.functor.obj G`, set `E := Functor.LeftExtension.mk G η`. For the dual candidate
`η : Φ.functor.obj G ⟶ F`, set `E := Functor.RightExtension.mk G η`. The left orientation is
`f ↓ d'`, represented by `ULiftHom.{w'} (CostructuredArrow f d')` with projection
`ULiftHom.down ⋙ CostructuredArrow.proj f d'`; the right orientation is `d' ↓ f`, represented
by `ULiftHom.{w'} (StructuredArrow d' f)` with projection
`ULiftHom.down ⋙ StructuredArrow.proj d' f`. The (co)cones are
`E.coconeAt d' |>.whisker ULiftHom.down` and `E.coneAt d' |>.whisker ULiftHom.down`, both with
point `G.obj d'`.

## Generic morphism-property and Kan-extension API

### `TauCeti/CategoryTheory/MorphismProperty/Colimits.lean` (edit)

Namespace `CategoryTheory.MorphismProperty`, universe-polymorphic `C`, `J`, and `J'`:

* public `IsStableUnderColimitsOfShape.of_final (P) (I : J ⥤ J') [I.Final]
  [P.IsStableUnderColimitsOfShape J] : P.IsStableUnderColimitsOfShape J'`;
* public `IsStableUnderLimitsOfShape.of_initial (P) (I : J ⥤ J') [I.Initial]
  [P.IsStableUnderLimitsOfShape J] : P.IsStableUnderLimitsOfShape J'`.

These are lemmas rather than global instances because the index functor occurs only in their
hypotheses. Reformat their signatures and preserve the final/initial whiskering proofs.

### `TauCeti/CategoryTheory/Functor/KanExtension/MorphismProperty.lean` (new)

Namespace `CategoryTheory.Functor`, with pointwise-Kan, adjunction, and morphism-property-limit
imports:

* public `lan_map_mem (P) (hP) (τ) (hτ) (d) : P ((f.lan.map τ).app d)`;
* public `ran_map_mem`, the dual for `P ((f.ran.map τ).app d)`;
* public `colimit_desc_precompose_coconeAt`, identifying the replaced candidate's
  `colimit.desc` with `isoColimit.inv ≫` the ordinary left-Kan comparison;
* public `limit_lift_comp_limMap_coneAt`, the dual equation with `isoLimit.hom`;
* public `colimit_desc_precompose_whisker_coconeAt` and
  `limit_lift_comp_limMap_whisker_coneAt`, the final/initial reindexing equations;
* public `colimit_desc_precompose_whisker_coconeAt_mem_iff` and
  `limit_lift_comp_limMap_whisker_coneAt_mem_iff`, cancelling the reindexing and pointwise
  isomorphisms for any morphism property with `RespectsIso`.

All eight are independent of accessibility and model structures. Their statements use the
accepted `LeftExtension.coconeAt` and `RightExtension.coneAt` and their canonical whiskers;
no replacement-naturality hypothesis or ordinary-(co)limit-only substitute is introduced.

## Concrete comma computations

### `TauCeti/CategoryTheory/Comma/StructuredArrow/KanExtension.lean` (new)

Namespace `CategoryTheory`, with declarations in the existing `TwoSquare`,
`CostructuredArrow`, and `StructuredArrow` namespaces where applicable:

* public `TwoSquare.costructuredArrowProj f d'`, its `GuitartExact` instance, and public
  `hasPointwiseLeftKanExtensionAt_costructuredArrowProj`;
* public `TwoSquare.structuredArrowProj f d'`, its `GuitartExact` instance, and public
  `hasPointwiseRightKanExtensionAt_structuredArrowProj`;
* public `CostructuredArrow.projFiber f d' d :
  Discrete (f.obj d ⟶ d') ⥤ StructuredArrow d (CostructuredArrow.proj f d')`, with its
  `Initial` instance;
* public `StructuredArrow.projFiber f d' d :
  Discrete (d' ⟶ f.obj d) ⥤ CostructuredArrow (StructuredArrow.proj d' f) d`, with its
  `Final` instance;
* public `trivialFibrations_ran_comp_costructuredArrowProj` and
  `trivialCofibrations_lan_comp_structuredArrowProj`, using `ran_map_mem`, `lan_map_mem`, and
  strict-fiber initiality/finality transported through the equivalence-induced
  `StructuredArrow.pre`/`CostructuredArrow.pre` functors.

The existing private initial/terminal fiber witnesses and their small computation lemmas stay
private. The Guitart-exactness proofs use the accepted terminal/initial comma equivalences.
The uniqueness proofs use structured-arrow extensionality and discrete hom subsingletons, not
fragile `HEq` repairs.

## Accessible model-category results

### `TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean` (edit)

In namespace `HomotopicalAlgebra`, generalize comma restriction to the `ULiftHom` shape with
`hMmax`:

* public `isCofibrant_restrict_costructuredArrowProj_accessibleProjectiveModelCategory`;
* public `isFibrant_restrict_structuredArrowProj_accessibleInjectiveModelCategory`.

Factor the two per-object comparison arguments into public, independently quantified helper
theorems in this same model-category module:

* `weakEquivalence_leftKan_app_iff_isHomotopyColimitCocone`, for a levelwise weak equivalence
  from a projectively cofibrant replacement `τ : F' ⟶ F`, identifies weak equivalence of
  `(f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η).app d'` with the homotopy
  universal property of `E.coconeAt d' |>.whisker ULiftHom.down`;
* `weakEquivalence_rightKan_app_iff_isHomotopyLimitCone`, the exact dual for a fibrant
  replacement.

These are substantive model-category statements, not generic lemmas hidden in a special file.
The main canonical declarations remain public:

* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone`;
* `isHomotopyRightKanExtension_iff_isHomotopyLimitCone`.

They choose the standard resolutions, rewrite levelwise weak equivalence by the two helper
theorems, and stay below 50 lines. The helper proofs use the accepted §6.2.3 replacement
criteria, comma restriction, and public characteristic equations. The main module docstring
will name all four pointwise criteria and the arbitrary-localization forms.

Add public arbitrary-localization corollaries with exactly these names:

* `isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone_of_localization`;
* `isHomotopyRightKanExtension_iff_isHomotopyLimitCone_of_localization`.

Each is a three-step calc: transport the Kan universal property with the accepted
`isHomotopy…KanExtension_iff`, apply the canonical criterion, and transport every homotopy
(co)limit with `isHomotopy…(co)limit_iff`. This parallel calc formulation is intended to avoid
the previous right-dual `whnf`/`isDefEq` timeout without heartbeat options.

The accepted localized legs are used unchanged, now applied to the canonically whiskered
(co)cones. The left leg is `LJ.map (E.coconeAt.whisker ULiftHom.down).ι ≫
homotopyConstFac.inv.app (G.obj d')`; the right leg is `homotopyConstFac.hom.app (G.obj d') ≫
LJ.map (E.coneAt.whisker ULiftHom.down).π`. No ad hoc localized leg is substituted.

Every added/changed declaration is at most 50 lines and every source line at most 100
characters. Duplicate local accessibility bindings are removed.

## External consumers (only under `.scratch/mc-6.2.4-continuation/`)

* Apply both canonical equivalences to the nonidentity finite monotone functor `Fin 2 ⥤ Fin 2`
  constant at `1`. Construct two explicit objects of `CostructuredArrow f 1` at `0` and `1`, a
  nonidentity comma morphism, and prove the objects differ.
* Exercise both characteristic equations and both strict-fiber instances at that functor.
* Cover `Functor.empty` from `Discrete PEmpty` and terminal/initial-object comma equivalences.
* State consumers of both `_of_localization` theorems with arbitrary `L`, `LD`, and `LD'`.
* Include an independent-universe signature consumer (`w ≠ w'` allowed) and ordinary large
  category instances where already available; do not manufacture a new model structure merely
  for a test.

## Focused verification scope

Build only changed modules and actual direct importers, then replay all four sources and every
consumer with `-DwarningAsError=true`. Recompute importers after import changes. Run exact-base
scoped lint, native LocalAxioms, focused module-system checks, ordinary public axiom reports,
long-line/declaration-span checks, and `git diff --check`. Run `review.py` at base as a wiring
check and after each coherent committed candidate; inspect the nonempty file inventory and review
whole changed files in the required criterion order. Record commands, logs, direct importers,
declaration-specific Q1–Q5, and all dispositions in this directory. Finish with only genuine
`TauCeti/` changes committed by the configured K3S0WA author.
