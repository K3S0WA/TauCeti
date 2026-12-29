# MC §6.2.2 implementation interface

Status: pre-proof interface, written after the required source/rubric reads and `reuse-initial.log`.
Base: `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`.
No inserter import or dependency is needed. No replacement naturality is assumed.

## Dependency and placement decisions

1. `CategoryTheory/Localization/HomotopyDerivedLimits.lean` (new), in
   `CategoryTheory.Localization`, is the exact right-adjoint/cone counterpart of
   `HomotopyDerivedColimits.lean`. It publicly imports `HomotopyColimits`, Mathlib's derived
   adjunction, `Limits.HasLimits`, and `Yoneda`.
2. `AlgebraicTopology/ModelCategory/DerivedLimits.lean` (new), in
   `HomotopicalAlgebra.Quillen`, is the canonical direct dual development, not an opposite-category
   equality transport. It publicly imports `DerivedAdjunction`, `ModelCategory.Localization`,
   `HomotopyDerivedLimits`, and `FibrantObjectHomotopy`. It preserves the original `L` and `LJ`.
3. Move the unchanged `Quillen.isLocalization_diagram_of_levelwise` from `DerivedColimits.lean`
   to `DerivedAdjunction.lean`. This avoids a false `DerivedLimits -> DerivedColimits` dependency;
   both derived directions use the same transport theorem. No signature or proof change is planned.
4. Add the standard cofibrant comparison isomorphism to `DerivedColimits.lean`; put the dual
   standard fibrant comparison in `DerivedLimits.lean`.
5. Extend only `AccessibleDiagram.lean` with the accessible instantiations. No
   `AccessibleDiagram*.lean` sibling, Consumer file, Check file, or §6.2.3 declaration is added.
6. External consumers and the concrete counterexample live under
   `.scratch/mc-6.2.2/`, never in the library.

## Common universes and variables

Generic files use the existing `DerivedColimits.lean` convention:

```lean
universe vJ uJ vC uC vD uD vDJ uDJ
variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C]
  [ModelCategory (J ⥤ C)]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]
```

The colimit development has `[HasColimitsOfShape J C]`; the limit development has
`[HasLimitsOfShape J C]`. The accessible file retains `D : Type w`, `M : Type u`, and
`[IsAccessibleModel.{w} M]`, whose local presentability supplies the required small (co)limits.
Localized targets there are `H : Type uH`, `HJ : Type uHJ` with independent hom universes.

## Public generic right-derived API

### `HomotopyDerivedLimits.lean`

For `Rlim : DJ ⥤ D` and `β : lim ⋙ L ⟶ LJ ⋙ Rlim`, the comparison has the following
exact orientation and formula:

```lean
def derivedLimitComparison (β : lim ⋙ L ⟶ LJ ⋙ Rlim) {F : J ⥤ C} (c : Cone F) :
  L.obj c.pt ⟶ Rlim.obj (LJ.obj F) :=
  L.map (limit.lift F c) ≫ β.app F
```

Declarations (all public and documented):

- `derivedLimitComparison_eq`: the displayed defining equation.
- `constLimAdj_const_map_lift_comp_counit`:
  `(Functor.const J).map (limit.lift F c) ≫ (constLimAdj).counit.app F = c.π`.
- `homEquiv_derivedLimitComparison`: for `adj : homotopyConst W L LJ ⊣ Rlim`, the derived
  adjunction sends `homotopyLimitConeπ W L LJ c` to `derivedLimitComparison L LJ β c`.
- `homEquiv_homotopyLimitMap`: it sends `homotopyLimitMap W L LJ c f` to
  `f ≫ derivedLimitComparison L LJ β c`.
- `bijective_comp_derivedLimitComparison_iff`: postcomposition by the comparison is bijective
  exactly when the cone's homotopy-limit Hom map is bijective.
- `isHomotopyLimitCone_iff_isIso_derivedLimitComparison`: under
  `Rlim.IsRightDerivedFunctor β (W.functorCategory J)`, the cone exhibits a homotopy limit iff
  the comparison is an isomorphism.

The compatibility argument uses `Adjunction.homEquiv_counit` and `Adjunction.derivedε_fac_app`;
there is no `eqToHom`, `HEq`, opposite transport, or case-split equality repair.

### `DerivedLimits.lean`

```lean
noncomputable def derivedLimit
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(constLimAdj (J := J) (C := C)).IsQuillen] : DJ ⥤ D

noncomputable def derivedLimitUnit (hW : ...) :
  lim ⋙ L ⟶ LJ ⋙ derivedLimit L LJ hW

theorem derivedLimit_isRightDerivedFunctor (hW : ...) :
  (derivedLimit L LJ hW).IsRightDerivedFunctor
    (derivedLimitUnit L LJ hW) ((weakEquivalences C).functorCategory J)

noncomputable def derivedLimitAdjunction (hW : ...) :
  homotopyConst (weakEquivalences C) L LJ ⊣ derivedLimit L LJ hW
```

The underlying definitions are respectively `Quillen.totalRightDerived L LJ constLimAdj` and
`Quillen.totalRightDerivedUnit L LJ constLimAdj`. `Ho(const)` is left derived by
`homotopyConstFac.hom`; the two absolute-composition instances use the existing Quillen
composition theorems.

`derivedLimitAdjunction_counit_compatibility` has exactly the equation

```lean
(homotopyConst (weakEquivalences C) L LJ).map ((derivedLimitUnit L LJ hW).app F) ≫
    (derivedLimitAdjunction L LJ hW).counit.app (LJ.obj F) =
  (homotopyConstFac (weakEquivalences C) L LJ).hom.app (limit F) ≫
    LJ.map ((constLimAdj (J := J) (C := C)).counit.app F)
```

The standard replacement is the existing `FibrantObject.HoCat.resolutionObj F` and
`FibrantObject.HoCat.iResolutionObj F`; there is no renaming definition.

```lean
noncomputable def derivedLimitResolutionIso (hW : ...) (F : J ⥤ C) :
  (derivedLimit L LJ hW).obj (LJ.obj F) ≅
    L.obj (limit (FibrantObject.HoCat.resolutionObj F))
```

Its hom is `derivedLimit.map (LJ.map iResolutionObj) ≫ inv (derivedLimitUnit.app resolution)`;
`derivedLimitResolutionIso_hom` states this characteristic equation. Invertibility follows from
localization of the resolution weak equivalence and the generic fibrant-object right-derived
criterion, not from an asserted comparison.

Further public generic duals, matching the existing left API:

- `derivedLimitComparison_postcompose`:
  `derivedLimitComparison c ≫ derivedLimit.map (LJ.map τ) =
    L.map (limit.lift F c ≫ limMap τ) ≫ derivedLimitUnit.app F'`.
- `isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap`: for
  `τ : F ⟶ F'`, `WeakEquivalence τ`, and `IsFibrant F'`, a cone `c` is a homotopy limit iff
  `limit.lift F c ≫ limMap τ` is a weak equivalence.
- `weakEquivalence_limit_lift_comp_limMap_fibrant_resolution`: the standard-resolution forward
  implication.
- `isHomotopyLimitCone_iff_forall_fibrant_resolution` and
  `isHomotopyLimitCone_iff_exists_fibrant_resolution`: every/some resolution criteria.
- `exists_fibrant_resolution_iff_forall_fibrant_resolution`: their direct equivalence.

## Public generic left addition

`DerivedColimits.lean` retains all existing declarations and adds only:

```lean
noncomputable def derivedColimitResolutionIso (hW : ...) (F : J ⥤ C) :
  (derivedColimit L LJ hW).obj (LJ.obj F) ≅
    L.obj (colimit (CofibrantObject.HoCat.resolutionObj F))
```

Its hom is the inverse derived image of `LJ.map pResolutionObj` followed by the derived-colimit
counit at the cofibrant resolution; `derivedColimitResolutionIso_hom` states that equation.
The proof uses `isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant` and localization inversion.

## Public accessible instantiations (`HomotopicalAlgebra`)

`AccessibleDiagram.lean` installs local projective/injective model structures separately in each
proof, so no competing global diagram instance is introduced.

- `isQuillen_colimConstAdj_accessibleProjectiveModelCategory`: the explicit
  `@Adjunction.IsQuillen ...` statement for `colim ⊣ const` under
  `accessibleProjectiveModelCategory D M`. The proof is right-Quillen preservation from
  `fibrations_accessibleProjectiveModelCategory` and
  `trivialFibrations_accessibleProjectiveModelCategory`.
- `isQuillen_constLimAdj_accessibleInjectiveModelCategory`: the corresponding explicit statement
  for `const ⊣ lim` under `accessibleInjectiveModelCategory D M`. The proof is left-Quillen
  preservation from the two injective cofibration class equations.
- `isHomotopyColimitCocone_colimitCocone_of_isCofibrant_accessibleProjectiveModelCategory`:
  for localizations `L`, `LJ` and `{F : D ⥤ M}`, a projectively cofibrant `F` has homotopy-colimit
  cocone `colimit.cocone F`. The proof specializes the generic identity-resolution criterion and
  reduces its map to `𝟙 (colimit F)`.
- `isHomotopyLimitCone_limitCone_of_isFibrant_accessibleInjectiveModelCategory`: the dual statement
  for `limit.cone F`, using `limit.lift_cone` and `limMap_id`.
- `pResolutionObj_trivialFibration_accessibleProjectiveModelCategory (F : D ⥤ M)`:
  `(trivialFibrations M).functorCategory D (CofibrantObject.HoCat.pResolutionObj F)`.
- `iResolutionObj_trivialCofibration_accessibleInjectiveModelCategory (F : D ⥤ M)`:
  `(trivialCofibrations M).functorCategory D (FibrantObject.HoCat.iResolutionObj F)`.

The replacement objects and maps in these two statements use the respective local diagram model
structure. Component equations are simply application of these levelwise propositions.

## External consumers and counterexample

`DerivedDiagramConsumer.lean` imports only the completed public modules. It:

1. Uses a small finite `Discrete.{w} PUnit` index and `Type w`, instantiating both derived
   adjunctions, unit/counit compatibility, both comparison isomorphisms and their hom equations,
   both exhibited-cone theorems, both levelwise replacement statements, and every/some resolution
   criteria. Empty-index instances are included where meaningful.
2. Constructs the discrete accessible model structure on `Type w`: cofibrations and fibrations are
   all maps and weak equivalences are isomorphisms. The two WFS are `(⊤, isomorphisms)` and
   `(isomorphisms, ⊤)`, with identity-right and identity-left factorizations; accessibility follows
   from locally presentable `Type w` and accessible source/target arrow functors.
3. On `J = Discrete.{w} PEmpty`, uses `F = Functor.empty.{w} (Type w)` and
   `c = asEmptyCocone (ULift.{w} PUnit)`. It installs all generic hypotheses and proves `F`
   projectively cofibrant. The generic identity-resolution criterion reduces the conclusion to
   invertibility of `colimit.desc F c`. If that map were an isomorphism, the initial empty type
   would be isomorphic to the nonempty lifted `PUnit`; evaluating the inverse at
   `ULift.up PUnit.unit` yields `PEmpty`. Thus all other Check hypotheses hold while the cocone is
   not a homotopy colimit.

No discrete-model or counterexample scaffolding is committed to the library.

## Focused verification scope

Changed-module builds and warning-as-error replays cover the four new/changed generic/accessible
modules. Direct importers are recomputed after import edits, including the existing direct
importers of `DerivedAdjunction` and `DerivedColimits`. External consumer compilation is separate.
Review runs use exact base `1d7cd117...`; initial wiring output is already in
`review-initial.log`. Later rounds cover every changed file once per official criterion and refresh
Q1–Q5 for every added/changed declaration, including private helpers.


## Final interface amendments

* `HomotopyColimits.lean` also supplies the characteristic equations `homotopyLimitConeπ_eq` and
  `homotopyLimitMap_eq`, and the introduction/elimination lemmas `IsHomotopyLimitCone.bijective`
  and `IsHomotopyLimitCone.of_bijective`. These are required by the new criterion without exposing
  the underlying definitions.
* The final accessible signatures use `accessibleProjectiveModelCategory` and
  `accessibleInjectiveModelCategory` directly, including explicit model-structure arguments in the
  replacement and cone statements. The intermediate local aliases were removed; local instances
  remain only inside proofs.
* Final candidate: `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`. There are 39 changed/new
  declarations, with maximum declaration span 35.
