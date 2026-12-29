# MC §6.2.6 interface, fixed before Lean edits

## Orientation and hypotheses

`D : Type w` has `SmallCategory D`. The first diagram is `X : Dᵒᵖ ⥤ C₁`, the second is
`Y : D ⥤ C₂`, and the coend is over `D`. For `f : i ⟶ j` in `D`, `f.op : op j ⟶ op i`;
hence `X.map f.op : X.obj (op j) ⟶ X.obj (op i)`. The diagram is
`K(i,j) = (F.obj (X.obj i)).obj (Y.obj j)`, with cowedge condition
`(K.map f.op).app i ≫ ι i = (K.obj (op j)).map f ≫ ι j`.

The full two-variable input is `adjG : F ⊣₂ G` and `adjH : F.flip ⊣₂ H`, where
`G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂` and `H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁`. The first input model structure is
`accessibleProjectiveModelCategory Dᵒᵖ C₁`; the second is
`accessibleInjectiveModelCategory D C₂`. `adjH`, not `adjG`, is used in the three
pushout-product lifting tests, because it transposes them to lifting the projective map against a
levelwise class. `adjG` gives the other fixed-variable left adjoint used for initial preservation.

Universes are independent: `Cᵢ : Type uᵢ` with `Category.{vᵢ} Cᵢ`. Generic coend declarations use
`Category.{w} D` and an explicit `[∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]`. The model theorem uses
`[SmallCategory D]`, `[IsAccessibleModel.{w} C₁]`, `[IsAccessibleModel.{w} C₂]`, and
`[HasColimitsOfSize.{w,w} C₃]`; these are the hypotheses actually used. No cofibrant generation,
monoidal structure, terminal index, or inserter import is needed.

## Files and namespaces

1. New `TauCeti/CategoryTheory/Limits/Shapes/Coend/Tensor.lean`, in
   `CategoryTheory.Functor`, with `Limits` and `Opposite` open. Generic constructions are public;
   only the two `Adjunction.CoreHomEquiv` implementation terms are private.
2. Extend `TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctor.lean`, in
   `HomotopicalAlgebra.IsLeftQuillenBifunctor`, with the three general right-transpose class
   theorems. Add the public Mathlib `LiftingProperties.ParametrizedAdjunction` import.
3. New `TauCeti/AlgebraicTopology/ModelCategory/FunctorTensor.lean`, in
   `HomotopicalAlgebra`, containing only the model-specific main theorem. This is not an
   `AccessibleDiagram*.lean` sibling and contains no hidden generic coend implementation.
4. External, uncommitted consumers `$S/FiniteConsumer.lean` and `$S/EmptyConsumer.lean`.
   No library Consumer/Checks module is added.

## Generic public construction and characteristic equations

`coendTensorDiagram D F` is the composition of `CategoryTheory.prodFunctor`, postcomposition by
`Functor.uncurry.obj F`, and `Functor.curry`. Its public equation is

```
(((coendTensorDiagram D F).obj (X,Y)).obj i).obj j = (F.obj (X.obj i)).obj (Y.obj j)
```

with `coendTensorDiagram_obj_obj := (rfl)`. `coendTensorDiagram_map_app_app` computes the diagonal
map as `(F.map (α.app i)).app (Y.obj j) ≫ (F.obj (X'.obj i)).map (β.app j)`.

`coendTensor D F : (Dᵒᵖ ⥤ C₁) ⥤ (D ⥤ C₂) ⥤ C₃` is
`Functor.curryObj (coendTensorDiagram D F ⋙ coendFunctor D C₃)`.
`coendTensor_obj_obj` identifies its value with `coend ((coendTensorDiagram D F).obj (X,Y))`.

The named universal interface is:

* `coendTensorCowedge D F X Y : Cowedge ((coendTensorDiagram D F).obj (X,Y))`, with
  `coendTensorIsCoend D F X Y : IsColimit (coendTensorCowedge D F X Y)`;
* `coendTensor.ι D F X Y d : (F.obj (X.obj (op d))).obj (Y.obj d) ⟶
    ((coendTensor D F).obj X).obj Y`;
* `coendTensor.desc D F X Y f hf`, `coendTensor.map D F α β`, and
  `coendTensor.hom_ext`, `coendTensor_condition`, `coendTensor_ι_desc`,
  `coendTensor_ι_map`;
* `coendTensor_ι_map` has left side `ι d ≫ map α β` and right side
  `(F.map (α.app (op d))).app (Y.obj d) ≫ (F.obj (X'.obj (op d))).map (β.app d) ≫ ι' d`;
* `coendTensor_map_left` and `coendTensor_map_right` identify the actual curried-functor maps
  with the two specializations of `coendTensor.map`.

`isInitialCoend K h : IsInitial (coend K)` assumes `h : ∀ i j, IsInitial ((K.obj i).obj j)`.
It constructs maps by `coend.desc` and uniqueness by `coend.hom_ext`, and covers empty coends.

## Pointwise adjoints and hom formulas

`coendHom D G : (Dᵒᵖ ⥤ C₁)ᵒᵖ ⥤ C₃ ⥤ (D ⥤ C₂)` evaluates at `X,Z,d` to
`(G.obj (op (X.unop.obj (op d)))).obj Z`. Public object/map equations are
`coendHom_obj_obj_obj` and `coendHom_obj_obj_map`; the latter is
`(G.map (X.unop.map f.op).op).app Z`.

`coendFlipHom D H : (D ⥤ C₂)ᵒᵖ ⥤ C₃ ⥤ (Dᵒᵖ ⥤ C₁)` evaluates at `Y,Z,d` to
`(H.obj (op (Y.unop.obj d.unop))).obj Z`, with equations `coendFlipHom_obj_obj_obj` and
`coendFlipHom_obj_obj_map` (`(H.map (Y.unop.map d.unop).op).app Z`).

Two public general equivalences implement the coend universal property without duplicating it:

* `coendNatTransEquiv K P Q Z e h₁ h₂ : (coend K ⟶ Z) ≃ (P ⟶ Q)` for covariant `P,Q : D ⥤ C₂`.
  Here `e i j : (K.obj i).obj j ⟶ Z ≃ (P.obj j ⟶ Q.obj j)`, and `h₁/h₂` are the contravariant and
  covariant compatibility equations corresponding to the two coend maps.
* `coendNatTransEquivOp` is the parallel form for contravariant `P,Q : Dᵒᵖ ⥤ C₂`, with
  `e i j : (K.obj i).obj j ⟶ Z ≃ (P.obj i.unop ⟶ Q.obj j)`.

`coendTensorHomAdjunction D adjG : coendTensor D F ⊣₂ coendHom D G` and
`coendTensorFlipHomAdjunction D adjH : (coendTensor D F).flip ⊣₂ coendFlipHom D H`
use `ParametrizedAdjunction.mk'` and `Adjunction.mkOfHomEquiv`. The two CoreHomEquiv terms are
private proof scaffolding. Public formulas, for every `d`, are:

```
(coendTensorHomAdjunction D adjG).homEquiv h |>.app d =
  adjG.homEquiv (coendTensor.ι D F X Y d ≫ h)
coendTensor.ι D F X Y d ≫ (coendTensorHomAdjunction D adjG).homEquiv.symm k =
  adjG.homEquiv.symm (k.app d)
```

and the identical `coendTensorFlipHomAdjunction` formulas with `adjH`. Fixed-variable
`IsLeftAdjoint` instances are exposed from the `.adj` fields of these parametrized adjunctions.

`coendFlipHomPullbackObjObj P d` evaluates any `P : (coendFlipHom D H).PullbackObjObj g p` at `d`
to an ordinary `H.PullbackObjObj (g.app d) p`: its point, legs and `π` are the corresponding
components, and `P.isPullback.map ((evaluation _ _).obj d)` proves the pullback field.
`coendFlipHomPullbackObjObj_π := (rfl)` identifies the corner map with `P.π.app d`.

## General right-transpose theorems

In `IsLeftQuillenBifunctor`, for `adj₂ : F ⊣₂ G` and `sq : G.PullbackObjObj f₁ f₃`:

* `fibrations_pullbackObjObjπ adj₂ f₁ f₃ hf₁ hf₃ sq : fibrations C₂ sq.π` assumes
  `cofibrations C₁ f₁` and `fibrations C₃ f₃`;
* `trivialFibrations_pullbackObjObjπ_of_trivialFibrations ...` assumes a cofibration and a
  trivial fibration;
* `trivialFibrations_pullbackObjObjπ_of_trivialCofibrations ...` assumes a trivial cofibration
  and a fibration.

Each proof uses `ofHasPushout`, the corresponding existing pushout-product field of `F`, and
`adj₂.hasLiftingProperty_iff`; no parallel pushout API is introduced.

## Main result

```
theorem isLeftQuillenBifunctor_coendTensor
    (F : C₁ ⥤ C₂ ⥤ C₃) [IsLeftQuillenBifunctor F]
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G)
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) :
    @IsLeftQuillenBifunctor
      (Dᵒᵖ ⥤ C₁) _ (accessibleProjectiveModelCategory Dᵒᵖ C₁)
      (D ⥤ C₂) _ (accessibleInjectiveModelCategory D C₂)
      C₃ _ _ (coendTensor D F)
```

The two initial fields use the fixed-variable left-adjoint instances and
`IsInitial.isInitialObj`. Each corner field rewrites the two accepted class equations, chooses
`Functor.PullbackObjObj.ofHasPullback (coendFlipHom D H) g p`, transposes through `adjH`, and
finishes at `coendFlipHomPullbackObjObj P d` with one of the general class theorems. The actual
`IsLeftQuillenBifunctor` fields are the characteristic cofibration/trivial-cofibration consumer
API; no duplicate theorem aliases are added.

## Ordinary consumers

Both consumers install `AccessibleModelConsumer.typeModelCategory` and its accessibility proof on
`Type 0`, use `QuillenBifunctorConsumer.constantInitial`, and define a constant-terminal right
bifunctor. A concrete initial/terminal hom equivalence supplies both parametrized adjoints.

* `$S/FiniteConsumer.lean`: `D = Fin 2` (finite, nonempty), explicit projective/injective diagram
  instances, checks `coendTensor_ι_desc`, both hom-equivalence formulas, and the main left-Quillen
  theorem.
* `$S/EmptyConsumer.lean`: `D = PEmpty`, uses `isInitialCoend` for the empty tensor value, checks
  the universal property and the same main theorem.

The reports and consumers remain in `$S`; only `TauCeti/` changes are committed.

## As-built revisions through final candidate `7a2d5384fad`

The planned public signatures and orientation are unchanged. The implementation differs from the
initial plan in these details:

* `coendHom` and `coendFlipHom` are direct functor structures with explicit object and map fields;
  the `pointwiseHomUncurry` assembly was removed. Their object and map equations are now `(rfl)`.
* In addition to the two private `CoreHomEquiv` declarations, the objectwise equivalences are
  private `coendTensorHomEquiv` and `coendTensorFlipHomEquiv`. This removes the two long local
  bindings flagged in review. The covariant and contravariant general equivalences use shared
  variable sections to avoid repeated parameter blocks.
* `coendNatTransEquiv_apply_app`, `coendNatTransEquiv_symm_ι`, and their `Op` parallels expose the
  component equations used by the adjunction proofs.
* `hasLiftingProperty_coendFlipHomPullbackObjObjπ` packages levelwise lifting, and
  `hasLiftingProperty_coendTensor_of_levelwise` combines it with the flipped tensor adjunction.
  These general lemmas remove the three duplicated lifting proof blocks in `FunctorTensor.lean`.
* `IsLeftQuillenBifunctor.flip` is an explicit theorem, not a global instance, to prevent repeated
  flipping during instance search. It supplies the structure on `F.flip` required by the right
  transpose lemmas. The global pullback hypothesis on evaluated corners remains: an exact-instance
  weakening did not satisfy the `PreservesLimit` inference and was reverted without a candidate
  commit. It is marked `declined` in Q3.
* The flipped forward hom-equivalence formula has a direct tensor input type but no global `simp`
  attribute, because `flip_obj_obj` changes its hidden dependent type and triggers `simpNF`.
* Five lines in `QuillenBifunctor.lean` also repair pre-existing uses of nonexistent
  `IsLeftQuillen.of` and `IsLeftQuillen.map_trivialCofibration`. An external replay of the exact
  base file confirmed all four errors before any edit. The repairs use the actual constructor and
  `trivialCofibrations_le` field.
* The external consumers are ordinary `import` files rather than `module` files. They specialize
  the concrete initial/terminal adjoints to `Type 0`; full-transparency unfolding of the imported
  constant-initial construction is available there. The finite consumer checks all four hom
  formulas, while the empty consumer checks initiality and extensionality.
