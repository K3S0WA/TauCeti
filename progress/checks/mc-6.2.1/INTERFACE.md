# MC §6.2.1 interface and pre-proof plan

## Scope, placement, and notation

The complete change is planned for the existing
`TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`, in
`namespace HomotopicalAlgebra`. No sibling diagram module, global model-structure instance,
new predicate, or new preservation hypothesis is planned. The four results are theorems rather
than global instances because each diagram category has both a projective and an injective
structure. Source and target structures are always explicit terms.

For this document only, write
```lean
P := accessibleProjectiveModelCategory D M
P' := accessibleProjectiveModelCategory D' M
I := accessibleInjectiveModelCategory D M
I' := accessibleInjectiveModelCategory D' M
P₀ := accessibleProjectiveModelCategory D M
P₁ := accessibleProjectiveModelCategory D M'
I₀ := accessibleInjectiveModelCategory D M
I₁ := accessibleInjectiveModelCategory D M'
```
These are not proposed Lean abbreviations.

The module docstring will add the four Quillen adjunctions to its main-result list and cite
HTT Proposition A.2.8.7 and Remark A.2.8.6. The proof uses the existing adjunctions and class
equations; no declaration independent of accessible model structures is needed, so there is no
material to move to `Quillen.lean` or another earlier home. The module gains the public
import `Mathlib.CategoryTheory.Adjunction.Whiskering` for `adj.whiskerRight D`. No inserter
import or dependency is needed.

## Universe treatment

Use independent levels
```lean
universe w w' v v' u u'
```
for the Kan statements:
```lean
(D : Type w) [SmallCategory D] (D' : Type w') [SmallCategory D']
(M : Type u) [Category.{v} M] [ModelCategory M]
[IsAccessibleModel.{w} M] [IsAccessibleModel.{w'} M]
```
Thus `D` and `D'` are not forced into one type universe. Each fixed §6.1.2 construction receives
the accessibility instance at its own index universe. The two instances are not silently
identified or transported through an unsupported universe-change theorem.

The source signatures of Mathlib's adjunctions were read in
`Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean`:
```lean
noncomputable def Functor.lanAdjunction (L : C ⥤ D) (H : Type*)
    [∀ F : C ⥤ H, L.HasLeftKanExtension F] :
    L.lan ⊣ (Functor.whiskeringLeft C D H).obj L

noncomputable def Functor.ranAdjunction (L : C ⥤ D) (H : Type*)
    [∀ F : C ⥤ H, L.HasRightKanExtension F] :
    (Functor.whiskeringLeft C D H).obj L ⊣ L.ran
```
Accordingly the projective Kan theorem has exactly the instance argument
`[∀ X : D ⥤ M, f.HasLeftKanExtension X]`, and the injective Kan theorem has exactly
`[∀ X : D ⥤ M, f.HasRightKanExtension X]`. These are the existence arguments of the adjunction
being proved Quillen, not added conditions that a map preserve a morphism class. In the
mathematical applications they come from the usual colimits/limits; no separate pointwise Kan
assumption is added.

For base postcomposition use one index level `w` and independent base levels:
```lean
(D : Type w) [SmallCategory D]
(M : Type u) [Category.{v} M] [ModelCategory M] [IsAccessibleModel.{w} M]
(M' : Type u') [Category.{v'} M'] [ModelCategory M'] [IsAccessibleModel.{w} M']
```
There is no accessibility assumption on `M'` beyond the one required by its named target diagram
construction. The independent universe `w'` belongs only to the second Kan index category; it is
not an accessibility level in these two postcomposition statements.

## Public declarations

### 1. Projective Kan restriction

Name: `HomotopicalAlgebra.isQuillen_lanAdjunction_accessibleProjectiveModelCategory`.

With the variables above and `(f : D ⥤ D')` plus the left Kan existence instance:
```lean
theorem isQuillen_lanAdjunction_accessibleProjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      P.categoryWithCofibrations P.categoryWithWeakEquivalences (D' ⥤ M) _
      P'.categoryWithCofibrations P'.categoryWithWeakEquivalences
      f.lan ((Functor.whiskeringLeft D D' M).obj f) (f.lanAdjunction M)
```
The left adjoint is `f.lan`, the right adjoint is restriction. The proof uses
`Adjunction.isQuillen_iff_isRightQuillen` and the projective fibration and trivial-fibration
equations. If `p` is levelwise in either class, then
`(((whiskeringLeft D D' M).obj f).map p).app d = p.app (f.obj d)` is in the same class. No
preservation property of `f.lan` is assumed or proved by hand.

### 2. Injective Kan restriction

Name: `HomotopicalAlgebra.isQuillen_ranAdjunction_accessibleInjectiveModelCategory`.

With the right Kan existence instance:
```lean
theorem isQuillen_ranAdjunction_accessibleInjectiveModelCategory :
    @Adjunction.IsQuillen (D' ⥤ M) _
      I'.categoryWithCofibrations I'.categoryWithWeakEquivalences (D ⥤ M) _
      I.categoryWithCofibrations I.categoryWithWeakEquivalences
      ((Functor.whiskeringLeft D D' M).obj f) f.ran (f.ranAdjunction M)
```
The source is the diagram category on `D'` and the target is the one on `D`. The proof uses
`Adjunction.isQuillen_iff_isLeftQuillen` and the injective cofibration and trivial-cofibration
equations. Restriction preserves both because their components are again components of the
original natural transformation. No property of `f.ran` is needed.

### 3. Projective base postcomposition

Name: `HomotopicalAlgebra.isQuillen_whiskerRight_accessibleProjectiveModelCategory`.

For `(F : M ⥤ M') (G : M' ⥤ M) (adj : F ⊣ G) [adj.IsQuillen]`:
```lean
theorem isQuillen_whiskerRight_accessibleProjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      P₀.categoryWithCofibrations P₀.categoryWithWeakEquivalences (D ⥤ M') _
      P₁.categoryWithCofibrations P₁.categoryWithWeakEquivalences
      ((Functor.whiskeringRight D M M').obj F)
      ((Functor.whiskeringRight D M' M).obj G) (adj.whiskerRight D)
```
The actual combinator is Mathlib's `Adjunction.whiskerRight` from
`Mathlib/CategoryTheory/Adjunction/Whiskering.lean`; its unit and counit are not rebuilt. The proof
uses the right-Quillen criterion. `adj.isRightQuillen` supplies preservation of fibrations and
trivial fibrations by `G`; the two projective class equations reduce the diagram goals to
componentwise goals solved by those fields.

### 4. Injective base postcomposition

Name: `HomotopicalAlgebra.isQuillen_whiskerRight_accessibleInjectiveModelCategory`.

With the same base adjunction:
```lean
theorem isQuillen_whiskerRight_accessibleInjectiveModelCategory :
    @Adjunction.IsQuillen (D ⥤ M) _
      I₀.categoryWithCofibrations I₀.categoryWithWeakEquivalences (D ⥤ M') _
      I₁.categoryWithCofibrations I₁.categoryWithWeakEquivalences
      ((Functor.whiskeringRight D M M').obj F)
      ((Functor.whiskeringRight D M' M).obj G) (adj.whiskerRight D)
```
The proof uses `Adjunction.isQuillen_iff_isLeftQuillen`. The existing
`Adjunction.IsQuillen.isLeftQuillen` projection supplies preservation of cofibrations and trivial
cofibrations by `F`, and the injective class equations make the diagram conditions componentwise.

## Characteristic API and proof shape

The target consists only of propositions about existing adjunctions and named model structures;
no new definition needs a characteristic or computation API. The existing ten class equations
are the complete API used. Each proof will locally install the two explicit model structures only
to obtain their WFS instances for the current Quillen criterion. Rewrites will name the relevant
class equations. Whiskering components will use `Functor.whiskeringLeft_obj_map`,
`Functor.whiskeringRight_obj_map`, `Functor.whiskerLeft_app`, and `Functor.whiskerRight_app` as
needed rather than undocumented unfolding. No proof is expected to approach 50 lines.

The initial full-text search log is `reuse-initial.log`. It found no existing Quillen result for
`lanAdjunction`, `ranAdjunction`, or `Adjunction.whiskerRight`. It located the exact three
adjunction constructors, both left/right Quillen criteria, all ten class equations, and the
evaluation/lifting API. The direct componentwise route therefore reuses existing terms rather
than adding a parallel general whiskering development.

## Direct consumers

External files under `$S/consumers/`, not library Consumer/Checks modules, will:

* use the existing `AccessibleModelConsumer.typeModelCategory` and `type_isAccessibleModel` on
  `Type w`;
* apply both Kan theorems to a nonidentity functor between small finite discrete categories and
  to a functor with empty source, checking that Kan existence is inferred ordinarily;
* apply both base-postcomposition theorems to the concrete identity Quillen adjunction on that
  `Type w` model structure;
* include a generic mixed-index-universe application to verify that `w` and `w'` remain
  independent in the public signatures.

All four public results will therefore be exercised by ordinary imports. `PublicAPI.lean` will
print the four signatures and their axioms. At the base there are no direct importers of
`AccessibleDiagram.lean`; this set will be recomputed after any import edit. Verification remains
focused on this module, any actual direct importers, and the external consumers.
