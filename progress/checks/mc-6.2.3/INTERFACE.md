# MC §6.2.3 implementation interface

Status: pre-proof interface, written after the required source/API/rubric reads and the initial
reuse search. Base: `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`.
No inserter dependency is needed. No replacement-naturality hypothesis is used.

## Files and namespaces

1. New `TauCeti/CategoryTheory/Localization/HomotopyKanExtensions.lean`, entirely in
   `CategoryTheory.Localization`. It contains the generic localized-restriction universal
   properties, both duals, localization independence, invariance/comparison, and the two
   derived-adjunction criteria. It publicly imports Mathlib's structured-arrow, localization
   `HomEquiv`, derived-adjunction, and Yoneda APIs. It does not import model categories.
2. New `TauCeti/AlgebraicTopology/ModelCategory/DerivedKan.lean`, in
   `HomotopicalAlgebra.Quillen`. It constructs the derived adjunction to a localized right (left)
   adjoint and proves the generic Quillen-adjunction replacement criteria, standard-resolution
   isomorphisms, and some/every consequences. It imports `DerivedAdjunction`, the two derived
   object-replacement APIs, and `HomotopyKanExtensions`.
3. Extend `AccessibleDiagram.lean` only with the projective/injective Kan instances of those
   generic theorems. No `AccessibleDiagram*.lean` sibling, Consumer file, Checks file, or §6.2.4
   declaration is added.
4. External consumers live in `.scratch/mc-6.2.3/`; they are not library modules.

The older homotopy-(co)limit modules remain unchanged. The new generic statements use the same
localized Hom-bijection universal property, but use `LocalizerMorphism` and `CatCommSq.iso`
instead of duplicating `homotopyConst` or its transport proof. `StructuredArrow.IsUniversal` and
`CostructuredArrow.IsUniversal` supply introduction/elimination and canonical comparisons.

## Generic universes and localization data

For the left development, `A`, `B`, `HA`, `HB` have independent object and hom universes,
`WA : MorphismProperty A`, `WB : MorphismProperty B`, and
`Φ : LocalizerMorphism WB WA`. The localizations are
`LA : A ⥤ HA` at `WA` and `LB : B ⥤ HB` at `WB`. Thus
`H := Φ.localizedFunctor LB LA : HB ⥤ HA`, and the factorization is

```lean
fac := CatCommSq.iso Φ.functor LB LA H : Φ.functor ⋙ LA ≅ LB ⋙ H
```

For the diagram application, `D`, `D'` are small with independent universes,
`f : D ⥤ D'`, `W : MorphismProperty M`, `LD : (D ⥤ M) ⥤ HD`, and
`LD' : (D' ⥤ M) ⥤ HD'` at the two levelwise classes. The public definition

```lean
def restrictionLocalizerMorphism (W : MorphismProperty M) (f : D ⥤ D') :
    LocalizerMorphism (W.functorCategory D') (W.functorCategory D) :=
  ⟨((Functor.whiskeringLeft D D' M).obj f), fun _ _ _ hτ d => hτ (f.obj d)⟩
```

is used directly, so `Ho(f^*)` is `(restrictionLocalizerMorphism W f).localizedFunctor LD' LD`;
there is no renaming wrapper for `localizedFunctor`.

For the right development, `Φ : LocalizerMorphism WA WB`, `LA : A ⥤ HA`, `LB : B ⥤ HB`, and
`H := Φ.localizedFunctor LA LB : HA ⥤ HB`, with
`fac := CatCommSq.iso Φ.functor LA LB H : Φ.functor ⋙ LB ≅ LA ⋙ H`.

## Universal properties and characteristic maps (public)

For `F : A`, `G : B`, and `η : F ⟶ Φ.functor.obj G`, define

```lean
def homotopyLeftKanMap (η) {Z : HB} (g : LB.obj G ⟶ Z) : LA.obj F ⟶ H.obj Z :=
  LA.map η ≫ fac.hom.app G ≫ H.map g

def IsHomotopyLeftKanExtension (η) : Prop :=
  StructuredArrow.IsUniversal (StructuredArrow.mk (LA.map η ≫ fac.hom.app G))
```

For every `Z`, the eliminated function is exactly
`(LB.obj G ⟶ Z) → (LA.obj F ⟶ H.obj Z)`, i.e. maps `G ⟶ Z` to maps `F ⟶ Ho(f^*) Z`.
The public API is `homotopyLeftKanMap_eq`, `IsHomotopyLeftKanExtension.bijective`,
`.of_bijective`, `.desc`, `.desc_spec`, `homotopyLeftKanMap_id`, and
`homotopyLeftKanMap_comp`. The last two check the identity and composite cancellation laws.

For `G : A`, `F : B`, and `η : Φ.functor.obj G ⟶ F`, the right duals are

```lean
def homotopyRightKanMap (η) {Z : HA} (g : Z ⟶ LA.obj G) : H.obj Z ⟶ LB.obj F :=
  H.map g ≫ fac.inv.app G ≫ LB.map η

def IsHomotopyRightKanExtension (η) : Prop :=
  CostructuredArrow.IsUniversal (CostructuredArrow.mk (fac.inv.app G ≫ LB.map η))
```

with the corresponding `.bijective`, `.of_bijective`, `.lift`, `.lift_spec`, map equation, and
identity/composition lemmas. Quantification is over every object of the target localized diagram
category, not merely objects in the image of localization.

`localizedFunctorTransportIso` publicly identifies
`H₁ ⋙ (Localization.uniq LA₁ LA₂ WA).functor` with
`(Localization.uniq LB₁ LB₂ WB).functor ⋙ H₂`. It is built with `Localization.liftNatIso` and the
`CatCommSq` squares. Theorems `.transport` and `isHomotopyLeftKanExtension_iff` (and right duals)
transport the universal structured/costructured arrows along the induced equivalences. No new
Hom-equivalence transport hierarchy is exported.

## Invariance and comparison (public, both duals)

For `τ : F' ⟶ F` with `WA τ`, left replacement and its characteristic equation are

```lean
homotopyLeftKanMap_precompose : homotopyLeftKanMap Φ LB LA (τ ≫ η) g =
  LA.map τ ≫ homotopyLeftKanMap Φ LB LA η g
isHomotopyLeftKanExtension_precompose_iff :
  IsHomotopyLeftKanExtension Φ LB LA (τ ≫ η) ↔ IsHomotopyLeftKanExtension Φ LB LA η
```

For `w : G ⟶ G'` with `WB w`, candidate replacement uses `η ≫ Φ.functor.map w` and is named
`isHomotopyLeftKanExtension_postcompose_iff`. The right source replacement is
`isHomotopyRightKanExtension_postcompose_iff` for `τ : F ⟶ F'`, and candidate replacement is
`isHomotopyRightKanExtension_precompose_iff` for `w : G' ⟶ G`.

For `h : IsHomotopyLeftKanExtension Φ LB LA η` and
`h' : IsHomotopyLeftKanExtension Φ LB LA η'`, public
`IsHomotopyLeftKanExtension.comparisonIso h h' : LB.obj G ≅ LB.obj G'` is the right-object image
of `h.uniqueUpToIso h'`. Its hom/inv compatibility and uniqueness lemmas state
`homotopyLeftKanMap Φ LB LA η e.hom = localized(η')` and the inverse/uniqueness forms. The
right construction uses `CostructuredArrow.proj`; its forward equation is
`H.map e.hom ≫ localized(η') = localized(η)`. No separately chosen comparison map is exposed.

## Derived comparison types and criteria (public)

For an ordinary adjunction `adj : K ⊣ Φ.functor`, a candidate left-derived functor
`LK : HA ⥤ HB`, and `α : LA ⋙ LK ⟶ K ⋙ LB`, the explicit comparison is

```lean
def derivedLeftKanComparison (η : F ⟶ Φ.functor.obj G) :
    LK.obj (LA.obj F) ⟶ LB.obj G :=
  α.app F ≫ LB.map ((adj.homEquiv F G).symm η)
```

With `dadj : LK ⊣ H`, unit compatibility is exactly

```lean
dadj.unit.app (LA.obj F) ≫ H.map (α.app F) =
  LA.map (adj.unit.app F) ≫ fac.hom.app (K.obj F)
```

`homEquiv_derivedLeftKanComparison`, the transported-map and bijective-Hom lemmas, and
`isHomotopyLeftKanExtension_iff_isIso_derivedLeftKanComparison` prove the required criterion
under `LK.IsLeftDerivedFunctor α WA`. Naturality is
`derivedLeftKanComparison_precompose`.

For the right direction, `adj : Φ.functor ⊣ K`, `RK : HB ⥤ HA`, and
`β : K ⋙ LA ⟶ LB ⋙ RK`, define

```lean
def derivedRightKanComparison (η : Φ.functor.obj G ⟶ F) :
    LA.obj G ⟶ RK.obj (LB.obj F) :=
  LA.map (adj.homEquiv G F η) ≫ β.app F
```

With `dadj : H ⊣ RK`, counit compatibility is exactly

```lean
H.map (β.app F) ≫ dadj.counit.app (LB.obj F) =
  fac.inv.app (K.obj F) ≫ LB.map (adj.counit.app F)
```

The right `homEquiv`, bijective-Hom, criterion under `RK.IsRightDerivedFunctor β WB`, and
`derivedRightKanComparison_postcompose` are the direct duals. These formulas use the actual
derived functors `LK`/`RK`, never the ordinary Kan functors in their place.

## Generic model-category API in `DerivedKan.lean`

`derivedLeftAdjunction LA LB Φ adj` is the canonical
`totalLeftDerived LA LB K ⊣ Φ.localizedFunctor LB LA`, using `adj.derived` with the right-derived
localized restriction and `CatCommSq.iso.hom`. `derivedRightAdjunction LA LB Φ adj` is the dual
`Φ.localizedFunctor LA LB ⊣ totalRightDerived LB LA adj`. Public unit/counit compatibility lemmas
specialize `Adjunction.derivedη_fac_app`/`derivedε_fac_app`.

For a Quillen `adj : K ⊣ Φ.functor`, `τ : F' ⟶ F`, `WeakEquivalence τ`, and `IsCofibrant F'`:

```lean
isHomotopyLeftKanExtension_iff_weakEquivalence :
  IsHomotopyLeftKanExtension Φ LB LA η ↔
    WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η)
```

The right statement for `adj : Φ.functor ⊣ K`, `τ : F ⟶ F'`, and `IsFibrant F'` concludes
`WeakEquivalence (adj.homEquiv G F η ≫ K.map τ)`. Each direction has its standard-resolution
forward theorem, `..._iff_forall_...resolution`, `..._iff_exists_...resolution`, and the direct
`exists_..._iff_forall_...` equivalence. The standard resolutions are the existing
`CofibrantObject.HoCat.resolutionObj`/`pResolutionObj` and
`FibrantObject.HoCat.resolutionObj`/`iResolutionObj`; there are no new replacement definitions.

`derivedLeftKanResolutionIso` and `derivedRightKanResolutionIso` identify the derived values with
the localized ordinary Kan extension of the standard replacement, with explicit `_hom` equations.
`isHomotopyLeftKanExtension_unit_of_isCofibrant` and
`isHomotopyRightKanExtension_counit_of_isFibrant` cover the identity replacement. All generic
proofs are below 50 lines; any needed helper will be public if mathematically independent, or be
recorded here as a private proof-specific amendment before use.

## Accessible instantiations and direct consumers

`AccessibleDiagram.lean` adds public left/right specializations for
`f.lanAdjunction M` under `accessibleProjectiveModelCategory` and `f.ranAdjunction M` under
`accessibleInjectiveModelCategory`, with the explicit `hM`/`hM'` arguments used by the accepted
§6.2.1 statements. Names begin `isHomotopyLeftKanExtension_..._accessibleProjectiveModelCategory`
and `isHomotopyRightKanExtension_..._accessibleInjectiveModelCategory`. They cover one specified
replacement, every/some replacement, standard replacement, and cofibrant-unit/fibrant-counit.
Existing levelwise trivial-fibration/trivial-cofibration replacement theorems are reused.

An external consumer uses a small finite nonidentity `f` and `Type w` with the discrete accessible
model structure already exercised by the accepted §6.2.2 external development. It exercises both
predicates, localization independence with a second pair of localizations, both derived criteria,
both specified/every/some replacement criteria, and standard replacement consequences. An empty
source index checks the meaningful degenerate case. Another consumer checks declaration signatures
and axiom allowlists. No consumer is committed to `TauCeti/`.

## Focused verification

Changed-module builds and warning-as-error source replays cover the three modules above and every
actual direct importer, recomputed after import edits. External artifacts are compiled separately.
Review runs use the exact base above; `review-initial.log` is base-only wiring evidence, never a
candidate verdict. Every committed candidate receives a fresh review-script run and complete
criterion-by-criterion review of every whole changed file, followed by fresh declaration-specific
Q1–Q5 and disposition reports. No full-library build or verifier is run.

## Candidate-round amendments

* The right comparison is `LA.map (adj.homEquiv G F η) ≫ β.app F`; its source is `LA.obj G`.
  The derived properties are on the source localizations: `WA` for left and `WB` for right.
* `restrictionLocalizerMorphism` is exposed, with the explicit justification that ordinary Kan
  adjunctions and candidate arrows must use its functor value. The four localization Hom
  equivalences and their two explicit transport squares are public, matching the older
  homotopy-(co)limit transport API.
* Generic replacement criteria take `adj.IsQuillen` and derive the directional instances in their
  proofs. Only the derived-adjunction constructors and resolution declarations carry the
  directional instances their signatures require.
* The accessible names use the shorter `_projective`/`_injective` suffixes to satisfy the
  100-character limit. Accepted declarations retain their original names. The invalid proposed
  pre/postcomposed standard-unit existence statements were removed; the valid identity-replacement
  unit/counit theorems, standard weak-equivalence consequences, and resolution isomorphisms remain.
* New local model-structure/localization instances are named so declaration-span measurements are
  accurate. New declaration spans are at most 34; the over-50 `injective_acyclicity` span is
  present identically in the exact base.
* Final representation detail: both predicates use `Nonempty` of the structured/costructured
  universal-arrow witness, so the public predicates are genuinely in `Prop` while `desc`/`lift`
  still expose the chosen universal maps. The final right derived adjunction is
  `Φ.localizedFunctor LA LB ⊣ totalRightDerived LA LB adj`; the reversed `LB LA` notation in the
  pre-proof planning paragraph was only a transposition typo and was never the implemented type.
