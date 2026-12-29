/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Coend.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Tensor products of diagram functors formed by a coend

A bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` induces a tensor product of a contravariant diagram in `C₁` and
a covariant diagram in `C₂`, valued in `C₃`. Its value is the coend of the objectwise values of
`F`. The cowedge, descendants, induced maps and their characteristic equations are named so that
users do not need to unfold the construction.

A parametrized right adjoint of `F` gives a pointwise right adjoint of the tensor product. The two
parametrized adjoints in an adjunction of two variables therefore give right adjoints in each
variable. These adjunctions are used in the projective–injective Quillen theorem for coends.

## References

* J. Lurie, *Higher topos theory*, Remark A.2.9.27.
* The coend construction and free-diagram comparison in
  https://github.com/higher-category-formalization/higher-topos-theory/pull/1099.
* The product/currying assembly follows `TauCeti/Algebra/Category/Grp/Coend.lean`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type w} [Category.{w} D]
  {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]

/-- The objectwise diagram whose coend is the tensor product of two diagram functors. -/
-- The public map equations need the object values in their source and target types.
@[expose, implicit_reducible]
def coendTensorDiagram (D : Type w) [Category.{w} D] (F : C₁ ⥤ C₂ ⥤ C₃) :
    ((Dᵒᵖ ⥤ C₁) × (D ⥤ C₂)) ⥤ Dᵒᵖ ⥤ D ⥤ C₃ :=
  CategoryTheory.prodFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj (Functor.uncurry.obj F) ⋙ Functor.curry

/-- At `(i,j)`, the tensor diagram is the value of the input bifunctor. -/
lemma coendTensorDiagram_obj_obj {F : C₁ ⥤ C₂ ⥤ C₃}
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) (i : Dᵒᵖ) (j : D) :
    (((coendTensorDiagram D F).obj (X, Y)).obj i).obj j = (F.obj (X.obj i)).obj (Y.obj j) :=
  (rfl)

/-- A map of input diagrams acts componentwise through the input bifunctor. -/
lemma coendTensorDiagram_map_app_app {F : C₁ ⥤ C₂ ⥤ C₃}
    {X X' : Dᵒᵖ ⥤ C₁} (α : X ⟶ X') {Y Y' : D ⥤ C₂} (β : Y ⟶ Y')
    (i : Dᵒᵖ) (j : D) :
    (((coendTensorDiagram D F).map (X := (X, Y)) (Y := (X', Y')) (no_index (α, β))).app i).app j =
      (F.map (α.app i)).app (Y.obj j) ≫ (F.obj (X'.obj i)).map (β.app j) := by
  simp [coendTensorDiagram]

/-- In the first index variable, only the first input of the bifunctor changes. -/
lemma coendTensorDiagram_obj_map_app {F : C₁ ⥤ C₂ ⥤ C₃}
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) {i i' : Dᵒᵖ} (f : i ⟶ i') (j : D) :
    (((coendTensorDiagram D F).obj (X, Y)).map f).app j =
      (F.map (X.map f)).app (Y.obj j) ≫ (F.obj (X.obj i')).map (𝟙 (Y.obj j)) := by
  simp [coendTensorDiagram]

/-- In the second index variable, only the second input of the bifunctor changes. -/
lemma coendTensorDiagram_obj_obj_map {F : C₁ ⥤ C₂ ⥤ C₃}
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) (i : Dᵒᵖ) {j j' : D} (f : j ⟶ j') :
    (((coendTensorDiagram D F).obj (X, Y)).obj i).map f =
      (F.map (𝟙 (X.obj i))).app (Y.obj j) ≫ (F.obj (X.obj i)).map (Y.map f) := by
  simp [coendTensorDiagram]

/-- The coend tensor product of a contravariant and a covariant diagram functor. -/
-- The coend value is exposed so that the public leg and descendant statements typecheck.
@[expose, implicit_reducible]
noncomputable def coendTensor (D : Type w) [Category.{w} D] (F : C₁ ⥤ C₂ ⥤ C₃)
    [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K] : (Dᵒᵖ ⥤ C₁) ⥤ (D ⥤ C₂) ⥤ C₃ :=
  Functor.curryObj (coendTensorDiagram D F ⋙ coendFunctor D C₃)

/-- The value of the coend tensor product is the coend of its objectwise diagram. -/
lemma coendTensor_obj_obj {F : C₁ ⥤ C₂ ⥤ C₃} [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) :
    ((coendTensor D F).obj X).obj Y = coend (C := C₃) ((coendTensorDiagram D F).obj (X, Y)) :=
  (rfl)

/-- The universal cowedge of the coend tensor product. -/
noncomputable def coendTensorCowedge (F : C₁ ⥤ C₂ ⥤ C₃) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) : Cowedge ((coendTensorDiagram D F).obj (X, Y)) :=
  colimit.cocone _

/-- The cowedge of the coend tensor product is colimiting. -/
noncomputable def coendTensorIsCoend (F : C₁ ⥤ C₂ ⥤ C₃) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) : IsColimit (coendTensorCowedge F X Y) :=
  colimit.isColimit _

namespace coendTensor

variable (F : C₁ ⥤ C₂ ⥤ C₃) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]

/-- The leg of the coend tensor cowedge at an index. -/
noncomputable def ι (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) (d : D) :
    (F.obj (X.obj (op d))).obj (Y.obj d) ⟶ ((coendTensor D F).obj X).obj Y :=
  (coendTensorCowedge F X Y).π d

/-- The tensor leg is the coend leg of the objectwise diagram. -/
lemma ι_def (X : Dᵒᵖ ⥤ C₁) (Y : D ⥤ C₂) (d : D) :
    ι F X Y d = coend.ι ((coendTensorDiagram D F).obj (X, Y)) d :=
  (rfl)

/-- The two ways of mapping an index morphism into a tensor leg agree. -/
@[reassoc]
lemma condition {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {i j : D} (f : i ⟶ j) :
    (F.map (X.map f.op)).app (Y.obj i) ≫ ι F X Y i =
      (F.obj (X.obj (op j))).map (Y.map f) ≫ ι F X Y j := by
  convert coend.condition ((coendTensorDiagram D F).obj (X, Y)) f using 1 <;>
    simp [coendTensorDiagram_obj_obj, coendTensorDiagram_obj_map_app,
      coendTensorDiagram_obj_obj_map, coendTensor_obj_obj, ι_def] <;> rfl

/-- Maps out of a coend tensor product are determined by their composites with the legs. -/
@[ext]
lemma hom_ext {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {Z : C₃}
    {f g : ((coendTensor D F).obj X).obj Y ⟶ Z}
    (h : ∀ d, ι F X Y d ≫ f = ι F X Y d ≫ g) : f = g := by
  apply coend.hom_ext
  exact h

/-- Construct a map out of a coend tensor product from a cowedge. -/
noncomputable def desc {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {Z : C₃}
    (f : ∀ d, (F.obj (X.obj (op d))).obj (Y.obj d) ⟶ Z)
    (hf : ∀ ⦃i j : D⦄ (g : i ⟶ j),
      (F.map (X.map g.op)).app (Y.obj i) ≫ f i =
        (F.obj (X.obj (op j))).map (Y.map g) ≫ f j) :
    ((coendTensor D F).obj X).obj Y ⟶ Z :=
  coend.desc f (fun _ _ g ↦ by
    simpa only [coendTensorDiagram_obj_map_app, coendTensorDiagram_obj_obj_map,
      Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] using hf g)

/-- A tensor leg followed by the descendant is the supplied cowedge component. -/
@[reassoc (attr := simp)]
lemma ι_desc {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {Z : C₃}
    (f : ∀ d, (F.obj (X.obj (op d))).obj (Y.obj d) ⟶ Z)
    (hf : ∀ ⦃i j : D⦄ (g : i ⟶ j),
      (F.map (X.map g.op)).app (Y.obj i) ≫ f i =
        (F.obj (X.obj (op j))).map (Y.map g) ≫ f j) (d : D) :
    ι F X Y d ≫ desc F f hf = f d := by
  apply coend.ι_desc

/-- The map of coend tensor products induced by maps of both input diagrams. -/
noncomputable def map {X X' : Dᵒᵖ ⥤ C₁} (α : X ⟶ X') {Y Y' : D ⥤ C₂} (β : Y ⟶ Y') :
    ((coendTensor D F).obj X).obj Y ⟶ ((coendTensor D F).obj X').obj Y' :=
  coend.map ((coendTensorDiagram D F).map (X := (X, Y)) (Y := (X', Y')) (no_index (α, β)))

/-- The induced tensor map is computed on coend legs by both input components. -/
@[reassoc (attr := simp)]
lemma ι_map {X X' : Dᵒᵖ ⥤ C₁} (α : X ⟶ X') {Y Y' : D ⥤ C₂} (β : Y ⟶ Y') (d : D) :
    ι F X Y d ≫ map F α β =
      (F.map (α.app (op d))).app (Y.obj d) ≫
        (F.obj (X'.obj (op d))).map (β.app d) ≫ ι F X' Y' d := by
  -- The public object equations turn the goal into the coend map formula.
  change coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫
    coend.map ((coendTensorDiagram D F).map (X := (X, Y)) (Y := (X', Y'))
      (no_index (α, β))) =
    (F.map (α.app (op d))).app (Y.obj d) ≫ (F.obj (X'.obj (op d))).map (β.app d) ≫
      coend.ι ((coendTensorDiagram D F).obj (X', Y')) d
  simpa only [coendTensorDiagram_map_app_app, Category.assoc] using
    coend.ι_map ((coendTensorDiagram D F).map (X := (X, Y)) (Y := (X', Y'))
      (no_index (α, β))) d

/-- The map in the first tensor variable is the induced map with the identity in the second. -/
lemma map_left {X X' : Dᵒᵖ ⥤ C₁} (α : X ⟶ X') (Y : D ⥤ C₂) :
    ((coendTensor D F).map α).app Y = map F α (𝟙 Y) := by
  apply coend.hom_ext
  intro d
  simp [coendTensor, map, coendFunctor, Functor.curryObj]

/-- The map in the second tensor variable is the induced map with the identity in the first. -/
lemma map_right (X : Dᵒᵖ ⥤ C₁) {Y Y' : D ⥤ C₂} (β : Y ⟶ Y') :
    ((coendTensor D F).obj X).map β = map F (𝟙 X) β := by
  apply coend.hom_ext
  intro d
  simp [coendTensor, map, coendFunctor, Functor.curryObj]

end coendTensor

/-- A coend is initial when all objects of its defining bifunctor are initial. -/
noncomputable def isInitialCoend {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (h : ∀ i j, IsInitial ((K.obj i).obj j)) : IsInitial (coend K) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ coend.desc (fun j ↦ (h (op j) j).to Z)
      (fun _ _ _ ↦ (h _ _).hom_ext _ _))
    (fun _Z m ↦ coend.hom_ext (f := m) fun j ↦ (h (op j) j).hom_ext _ _)


/-- The pointwise right adjoint of a coend tensor product in its covariant variable. -/
-- Map statements mention the direct objectwise values of this functor.
@[expose, implicit_reducible]
def coendHom (D : Type w) [Category.{w} D] (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) :
    (Dᵒᵖ ⥤ C₁)ᵒᵖ ⥤ C₃ ⥤ (D ⥤ C₂) where
  obj X :=
    { obj Z :=
        { obj d := (G.obj (op (X.unop.obj (op d)))).obj Z
          map f := (G.map (X.unop.map f.op).op).app Z
          map_id d := by simp
          map_comp f g := by simp }
      map g :=
        { app d := (G.obj (op (X.unop.obj (op d)))).map g
          naturality i j f := ((G.map (X.unop.map f.op).op).naturality g).symm }
      map_id Z := by ext d; simp
      map_comp g h := by ext d; simp }
  map α :=
    { app Z :=
        { app d := (G.map (α.unop.app (op d)).op).app Z
          naturality i j f := by
            have h := congrArg (fun q ↦ (G.map q).app Z)
              (congrArg Quiver.Hom.op (α.unop.naturality f.op).symm)
            simpa only [Functor.map_comp, NatTrans.comp_app, op_comp] using h }
      naturality Z Z' g := by
        ext d
        exact (G.map (α.unop.app (op d)).op).naturality g }
  map_id X := by ext Z d; simp
  map_comp α β := by ext Z d; simp

/-- The pointwise right adjoint of a flipped coend tensor product in its contravariant variable. -/
-- Map statements mention the direct objectwise values of this functor.
@[expose, implicit_reducible]
def coendFlipHom (D : Type w) [Category.{w} D] (H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁) :
    (D ⥤ C₂)ᵒᵖ ⥤ C₃ ⥤ (Dᵒᵖ ⥤ C₁) where
  obj Y :=
    { obj Z :=
        { obj d := (H.obj (op (Y.unop.obj d.unop))).obj Z
          map f := (H.map (Y.unop.map f.unop).op).app Z
          map_id d := by simp
          map_comp f g := by simp }
      map g :=
        { app d := (H.obj (op (Y.unop.obj d.unop))).map g
          naturality i j f := ((H.map (Y.unop.map f.unop).op).naturality g).symm }
      map_id Z := by ext d; simp
      map_comp g h := by ext d; simp }
  map α :=
    { app Z :=
        { app d := (H.map (α.unop.app d.unop).op).app Z
          naturality i j f := by
            have h := congrArg (fun q ↦ (H.map q).app Z)
              (congrArg Quiver.Hom.op (α.unop.naturality f.unop).symm)
            simpa only [Functor.map_comp, NatTrans.comp_app, op_comp] using h }
      naturality Z Z' g := by
        ext d
        exact (H.map (α.unop.app d.unop).op).naturality g }
  map_id Y := by ext Z d; simp
  map_comp α β := by ext Z d; simp

/-- At an index, `coendHom` applies the input right adjoint to the contravariant diagram value. -/
lemma coendHom_obj_obj_obj {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (X : (Dᵒᵖ ⥤ C₁)ᵒᵖ) (Z : C₃) (d : D) :
    (((coendHom D G).obj X).obj Z).obj d = (G.obj (op (X.unop.obj (op d)))).obj Z :=
  (rfl)

/-- The index map of `coendHom` is induced contravariantly by the first diagram. -/
lemma coendHom_obj_obj_map {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (X : (Dᵒᵖ ⥤ C₁)ᵒᵖ) (Z : C₃) {i j : D} (f : i ⟶ j) :
    (((coendHom D G).obj X).obj Z).map f = (G.map (X.unop.map f.op).op).app Z :=
  (rfl)

/-- At an index, `coendFlipHom` applies the other right adjoint to the covariant diagram value. -/
lemma coendFlipHom_obj_obj_obj {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (Y : (D ⥤ C₂)ᵒᵖ) (Z : C₃) (d : Dᵒᵖ) :
    (((coendFlipHom D H).obj Y).obj Z).obj d = (H.obj (op (Y.unop.obj d.unop))).obj Z :=
  (rfl)

/-- The index map of `coendFlipHom` is induced contravariantly by the second diagram. -/
lemma coendFlipHom_obj_obj_map {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (Y : (D ⥤ C₂)ᵒᵖ) (Z : C₃) {i j : Dᵒᵖ} (f : i ⟶ j) :
    (((coendFlipHom D H).obj Y).obj Z).map f = (H.map (Y.unop.map f.unop).op).app Z :=
  (rfl)

/-- The target map of `coendHom` acts through the right adjoint at each index. -/
lemma coendHom_obj_map_app {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (X : (Dᵒᵖ ⥤ C₁)ᵒᵖ) {Z Z' : C₃} (g : Z ⟶ Z') (d : D) :
    (((coendHom D G).obj X).map g).app d = (G.obj (op (X.unop.obj (op d)))).map g :=
  (rfl)

/-- A map of contravariant input diagrams acts contravariantly through `coendHom`. -/
lemma coendHom_map_app_app {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {X X' : (Dᵒᵖ ⥤ C₁)ᵒᵖ} (α : X ⟶ X') (Z : C₃) (d : D) :
    (((coendHom D G).map α).app Z).app d = (G.map (α.unop.app (op d)).op).app Z :=
  (rfl)

/-- The target map of `coendFlipHom` acts through the right adjoint at each index. -/
lemma coendFlipHom_obj_map_app {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (Y : (D ⥤ C₂)ᵒᵖ) {Z Z' : C₃} (g : Z ⟶ Z') (d : Dᵒᵖ) :
    (((coendFlipHom D H).obj Y).map g).app d = (H.obj (op (Y.unop.obj d.unop))).map g :=
  (rfl)

/-- A map of covariant input diagrams acts contravariantly through `coendFlipHom`. -/
lemma coendFlipHom_map_app_app {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    {Y Y' : (D ⥤ C₂)ᵒᵖ} (α : Y ⟶ Y') (Z : C₃) (d : Dᵒᵖ) :
    (((coendFlipHom D H).map α).app Z).app d = (H.map (α.unop.app d.unop).op).app Z :=
  (rfl)

/-- Maps out of a coend correspond to natural transformations when each objectwise hom set has a
compatible equivalence. This is the covariant form. -/
noncomputable def coendNatTransEquiv {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : D ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj j ⟶ Q.obj i.unop))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = e (op i) i h ≫ Q.map f)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = P.map f ≫ e (op j) j h) :
    (coend K ⟶ Z) ≃ (P ⟶ Q) where
  toFun h :=
    { app := fun d ↦ e (op d) d (coend.ι K d ≫ h)
      naturality := by
        intro i j f
        rw [← he₂ f, ← he₁ f]
        simp only [← Category.assoc, coend.condition] }
  invFun k := coend.desc (fun d ↦ (e (op d) d).symm (k.app d)) (by
    intro i j f
    apply (e (op j) i).injective
    simpa only [Equiv.apply_symm_apply, he₁, he₂] using (k.naturality f).symm)
  left_inv h := coend.hom_ext fun d ↦ by simp
  right_inv k := by ext d; simp

/-- The covariant coend equivalence computes on each coend leg. -/
@[simp]
lemma coendNatTransEquiv_apply_app {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : D ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj j ⟶ Q.obj i.unop))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = e (op i) i h ≫ Q.map f)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = P.map f ≫ e (op j) j h)
    (h : coend K ⟶ Z) (d : D) :
    ((coendNatTransEquiv P Q Z e he₁ he₂) h).app d =
      e (op d) d (coend.ι K d ≫ h) :=
  (rfl)

/-- The inverse covariant coend equivalence computes on each coend leg. -/
lemma coendNatTransEquiv_symm_ι {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : D ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj j ⟶ Q.obj i.unop))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = e (op i) i h ≫ Q.map f)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = P.map f ≫ e (op j) j h)
    (k : P ⟶ Q) (d : D) :
    coend.ι K d ≫ (coendNatTransEquiv P Q Z e he₁ he₂).symm k =
      (e (op d) d).symm (k.app d) := by
  exact coend.ι_desc (fun d ↦ (e (op d) d).symm (k.app d)) (by
    intro i j f
    apply (e (op j) i).injective
    simpa only [Equiv.apply_symm_apply, he₁, he₂] using (k.naturality f).symm) d

/-- The contravariant parallel of `coendNatTransEquiv`. -/
noncomputable def coendNatTransEquivOp {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : Dᵒᵖ ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj i ⟶ Q.obj (op j)))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = P.map f.op ≫ e (op i) i h)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = e (op j) j h ≫ Q.map f.op) :
    (coend K ⟶ Z) ≃ (P ⟶ Q) where
  toFun h :=
    { app := fun d ↦ e d d.unop (coend.ι K d.unop ≫ h)
      naturality := by
        intro i j f
        calc
          P.map f ≫ e j j.unop (coend.ι K j.unop ≫ h) =
              e i j.unop ((K.map f.unop.op).app j.unop ≫ coend.ι K j.unop ≫ h) := by
            simpa only [Quiver.Hom.op_unop] using (he₁ f.unop (coend.ι K j.unop ≫ h)).symm
          _ = e i j.unop (((K.obj (op i.unop)).map f.unop) ≫ coend.ι K i.unop ≫ h) := by
            simp only [← Category.assoc, coend.condition]
          _ = _ := by
            simpa only [Quiver.Hom.op_unop] using he₂ f.unop (coend.ι K i.unop ≫ h) }
  invFun k := coend.desc (fun d ↦ (e (op d) d).symm (k.app (op d))) (by
    intro i j f
    apply (e (op j) i).injective
    simpa only [Equiv.apply_symm_apply, he₁, he₂] using k.naturality f.op)
  left_inv h := coend.hom_ext fun d ↦ by simp
  right_inv k := by ext d; simp

/-- The contravariant coend equivalence computes on each coend leg. -/
@[simp]
lemma coendNatTransEquivOp_apply_app {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : Dᵒᵖ ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj i ⟶ Q.obj (op j)))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = P.map f.op ≫ e (op i) i h)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = e (op j) j h ≫ Q.map f.op)
    (h : coend K ⟶ Z) (d : Dᵒᵖ) :
    ((coendNatTransEquivOp P Q Z e he₁ he₂) h).app d =
      e d d.unop (coend.ι K d.unop ≫ h) :=
  (rfl)

/-- The inverse contravariant coend equivalence computes on each coend leg. -/
lemma coendNatTransEquivOp_symm_ι {K : Dᵒᵖ ⥤ D ⥤ C₃} [HasCoend K]
    (P Q : Dᵒᵖ ⥤ C₂) (Z : C₃)
    (e : ∀ (i : Dᵒᵖ) (j : D), ((K.obj i).obj j ⟶ Z) ≃ (P.obj i ⟶ Q.obj (op j)))
    (he₁ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op i)).obj i ⟶ Z),
      e (op j) i ((K.map f.op).app i ≫ h) = P.map f.op ≫ e (op i) i h)
    (he₂ : ∀ {i j : D} (f : i ⟶ j) (h : (K.obj (op j)).obj j ⟶ Z),
      e (op j) i (((K.obj (op j)).map f) ≫ h) = e (op j) j h ≫ Q.map f.op)
    (k : P ⟶ Q) (d : D) :
    coend.ι K d ≫ (coendNatTransEquivOp P Q Z e he₁ he₂).symm k =
      (e (op d) d).symm (k.app (op d)) := by
  exact coend.ι_desc (fun d ↦ (e (op d) d).symm (k.app (op d))) (by
    intro i j f
    apply (e (op j) i).injective
    simpa only [Equiv.apply_symm_apply, he₁, he₂] using k.naturality f.op) d


/-- The core hom equivalence of the coend tensor-hom adjunction. -/
private noncomputable def coendTensorHomCore (D : Type w) [Category.{w} D] {F : C₁ ⥤ C₂ ⥤ C₃}
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (X : Dᵒᵖ ⥤ C₁) : Adjunction.CoreHomEquiv ((coendTensor D F).obj X)
      ((coendHom D G).obj (op X)) :=
  let E : ∀ (Y : D ⥤ C₂) (Z : C₃),
      (((coendTensor D F).obj X).obj Y ⟶ Z) ≃ (Y ⟶ ((coendHom D G).obj (op X)).obj Z) :=
    fun Y Z ↦ coendNatTransEquiv (K := (coendTensorDiagram D F).obj (X, Y)) Y
      (((coendHom D G).obj (op X)).obj Z) Z
      (fun i j ↦ adjG.homEquiv (X₁ := X.obj i) (X₂ := Y.obj j) (X₃ := Z))
      (fun {i j} f h ↦ by
        simp only [coendTensorDiagram_obj_map_app, coendHom_obj_obj_map,
          Functor.map_id, Category.comp_id]
        exact adjG.homEquiv_naturality_one (X.map (f : i ⟶ j).op) h)
      (fun {i j} f h ↦ by
        simp only [coendTensorDiagram_obj_obj_map, Functor.map_id, NatTrans.id_app,
          Category.id_comp]
        exact adjG.homEquiv_naturality_two (Y.map (f : i ⟶ j)) h)
  { homEquiv := E
    homEquiv_naturality_left_symm {Y' Y Z} f h := by
      apply (E Y' Z).injective
      ext d
      simp only [Equiv.apply_symm_apply, NatTrans.comp_app]
      let k : coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z := (E Y Z).symm h
      change f.app d ≫ h.app d = adjG.homEquiv
        (coend.ι ((coendTensorDiagram D F).obj (X, Y')) d ≫
          (coend.map ((coendTensorDiagram D F).map
            (X := (X, Y')) (Y := (X, Y)) (no_index (𝟙 X, f))) ≫
            k))
      rw [← Category.assoc, coend.ι_map]
      simp only [coendTensorDiagram_map_app_app, Functor.map_id, NatTrans.id_app,
        Category.id_comp]
      have hh : adjG.homEquiv
          (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫ k) = h.app d :=
        NatTrans.congr_app ((E Y Z).apply_symm_apply h) d
      rw [Category.assoc, ← hh]
      exact (adjG.homEquiv_naturality_two (f.app d)
        (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫ k)).symm
    homEquiv_naturality_right {Y Z Z'} f g := by
      ext d
      dsimp only [E]
      change adjG.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫
        ((show coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z from f) ≫ g)) =
        adjG.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫
          (show coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z from f)) ≫
            (G.obj (op (X.obj (op d)))).map g
      rw [← Category.assoc, adjG.homEquiv_naturality_three]
      rfl }

/-- The coend tensor product is left adjoint to the pointwise hom in its covariant variable. -/
noncomputable def coendTensorHomAdjunction (D : Type w) [Category.{w} D]
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G)
    [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K] : coendTensor D F ⊣₂ coendHom D G :=
  ParametrizedAdjunction.mk' (fun X ↦ Adjunction.mkOfHomEquiv (coendTensorHomCore D adjG X))
    (fun {X X'} f {Y Z} h ↦ by
      simp only [Adjunction.mkOfHomEquiv_homEquiv]
      ext d
      let k : coend ((coendTensorDiagram D F).obj (X', Y)) ⟶ Z := h
      change adjG.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d ≫
        (coend.map ((coendTensorDiagram D F).map
          (X := (X, Y)) (Y := (X', Y)) (no_index (f, 𝟙 Y))) ≫ k)) = adjG.homEquiv
        (coend.ι ((coendTensorDiagram D F).obj (X', Y)) d ≫ k) ≫
          (G.map (f.app (op d)).op).app Z
      rw [← Category.assoc, coend.ι_map]
      simp only [coendTensorDiagram_map_app_app, Functor.map_id, NatTrans.id_app,
        Category.comp_id, Category.assoc]
      exact adjG.homEquiv_naturality_one (f.app (op d))
        (coend.ι ((coendTensorDiagram D F).obj (X', Y)) d ≫ k))

/-- Currying the tensor-hom adjunction evaluates on a coend leg. -/
@[simp]
lemma coendTensorHomAdjunction_homEquiv_app {F : C₁ ⥤ C₂ ⥤ C₃}
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {Z : C₃}
    (h : ((coendTensor D F).obj X).obj Y ⟶ Z) (d : D) :
    ((coendTensorHomAdjunction D adjG).homEquiv h).app d =
      adjG.homEquiv (coendTensor.ι F X Y d ≫ h) := by
  simp only [ParametrizedAdjunction.homEquiv_eq, coendTensorHomAdjunction,
    coendTensorHomCore, ParametrizedAdjunction.mk'_adj,
    Adjunction.mkOfHomEquiv_homEquiv, coendTensor.ι_def]
  rfl

/-- Uncurrying the tensor-hom adjunction is computed on a coend leg. -/
@[simp↓]
lemma coendTensorHomAdjunction_homEquiv_symm_ι {F : C₁ ⥤ C₂ ⥤ C₃}
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    {X : Dᵒᵖ ⥤ C₁} {Y : D ⥤ C₂} {Z : C₃}
    (k : Y ⟶ ((coendHom D G).obj (op X)).obj Z) (d : D) :
    coendTensor.ι F X Y d ≫ (coendTensorHomAdjunction D adjG).homEquiv.symm k =
      adjG.homEquiv.symm (k.app d) := by
  apply adjG.homEquiv.injective
  have hh := coendTensorHomAdjunction_homEquiv_app adjG
    ((coendTensorHomAdjunction D adjG).homEquiv.symm k) d
  simpa only [ParametrizedAdjunction.homEquiv_eq, Equiv.apply_symm_apply] using hh.symm

/-- Fixing the contravariant input gives a left adjoint. -/
theorem coendTensor_isLeftAdjoint_obj {F : C₁ ⥤ C₂ ⥤ C₃}
    {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adjG : F ⊣₂ G) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (X : Dᵒᵖ ⥤ C₁) : ((coendTensor D F).obj X).IsLeftAdjoint :=
  (coendTensorHomAdjunction D adjG).adj X |>.isLeftAdjoint

/-- The core hom equivalence of the flipped coend tensor-hom adjunction. -/
private noncomputable def coendTensorFlipHomCore (D : Type w) [Category.{w} D] {F : C₁ ⥤ C₂ ⥤ C₃}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (Y : D ⥤ C₂) : Adjunction.CoreHomEquiv ((coendTensor D F).flip.obj Y)
      ((coendFlipHom D H).obj (op Y)) :=
  let E : ∀ (X : Dᵒᵖ ⥤ C₁) (Z : C₃),
      (((coendTensor D F).flip.obj Y).obj X ⟶ Z) ≃
        (X ⟶ ((coendFlipHom D H).obj (op Y)).obj Z) :=
    fun X Z ↦ coendNatTransEquivOp (K := (coendTensorDiagram D F).obj (X, Y)) X
      (((coendFlipHom D H).obj (op Y)).obj Z) Z
      (fun i j ↦ adjH.homEquiv (X₁ := Y.obj j) (X₂ := X.obj i) (X₃ := Z))
      (fun {i j} f h ↦ by
        simp only [coendTensorDiagram_obj_map_app, Functor.map_id, Category.comp_id]
        exact adjH.homEquiv_naturality_two (X.map (f : i ⟶ j).op) h)
      (fun {i j} f h ↦ by
        simp only [coendTensorDiagram_obj_obj_map, coendFlipHom_obj_obj_map,
          Functor.map_id, NatTrans.id_app, Category.id_comp]
        exact adjH.homEquiv_naturality_one (Y.map (f : i ⟶ j)) h)
  { homEquiv := E
    homEquiv_naturality_left_symm {X' X Z} f h := by
      apply (E X' Z).injective
      ext d
      simp only [Equiv.apply_symm_apply, NatTrans.comp_app]
      let k : coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z := (E X Z).symm h
      change f.app d ≫ h.app d = adjH.homEquiv
        (coend.ι ((coendTensorDiagram D F).obj (X', Y)) d.unop ≫
          (coend.map ((coendTensorDiagram D F).map
            (X := (X', Y)) (Y := (X, Y)) (no_index (f, 𝟙 Y))) ≫
            k))
      rw [← Category.assoc, coend.ι_map]
      simp only [coendTensorDiagram_map_app_app, Functor.map_id, NatTrans.id_app,
        Category.comp_id]
      have hh : adjH.homEquiv
          (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d.unop ≫ k) = h.app d :=
        NatTrans.congr_app ((E X Z).apply_symm_apply h) d
      rw [Category.assoc, ← hh]
      exact (adjH.homEquiv_naturality_two (f.app d)
        (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d.unop ≫ k)).symm
    homEquiv_naturality_right {X Z Z'} f g := by
      ext d
      dsimp only [E]
      change adjH.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d.unop ≫
        ((show coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z from f) ≫ g)) =
        adjH.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d.unop ≫
          (show coend ((coendTensorDiagram D F).obj (X, Y)) ⟶ Z from f)) ≫
            (H.obj (op (Y.obj d.unop))).map g
      rw [← Category.assoc, adjH.homEquiv_naturality_three]
      rfl }

/-- The flipped coend tensor product is left adjoint to the pointwise hom in its other variable. -/
noncomputable def coendTensorFlipHomAdjunction (D : Type w) [Category.{w} D]
    {F : C₁ ⥤ C₂ ⥤ C₃} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H)
    [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K] : (coendTensor D F).flip ⊣₂ coendFlipHom D H :=
  ParametrizedAdjunction.mk' (fun Y ↦ Adjunction.mkOfHomEquiv (coendTensorFlipHomCore D adjH Y))
    (fun {Y Y'} f {X Z} h ↦ by
      simp only [Adjunction.mkOfHomEquiv_homEquiv]
      ext d
      let k : coend ((coendTensorDiagram D F).obj (X, Y')) ⟶ Z := h
      change adjH.homEquiv (coend.ι ((coendTensorDiagram D F).obj (X, Y)) d.unop ≫
        (coend.map ((coendTensorDiagram D F).map
          (X := (X, Y)) (Y := (X, Y')) (no_index (𝟙 X, f))) ≫ k)) = adjH.homEquiv
        (coend.ι ((coendTensorDiagram D F).obj (X, Y')) d.unop ≫ k) ≫
          (H.map (f.app d.unop).op).app Z
      rw [← Category.assoc, coend.ι_map]
      simp only [coendTensorDiagram_map_app_app, Functor.map_id, NatTrans.id_app,
        Category.id_comp, Category.assoc]
      exact adjH.homEquiv_naturality_one (f.app d.unop)
        (coend.ι ((coendTensorDiagram D F).obj (X, Y')) d.unop ≫ k))

/-- Currying the flipped tensor-hom adjunction evaluates on a coend leg. -/
-- This is not a global simp lemma: `flip_obj_obj` changes its dependent input type.
lemma coendTensorFlipHomAdjunction_homEquiv_app {F : C₁ ⥤ C₂ ⥤ C₃}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    {Y : D ⥤ C₂} {X : Dᵒᵖ ⥤ C₁} {Z : C₃}
    (h : ((coendTensor D F).obj X).obj Y ⟶ Z) (d : D) :
    ((coendTensorFlipHomAdjunction D adjH).homEquiv h).app (op d) =
      adjH.homEquiv (coendTensor.ι F X Y d ≫ h) := by
  simp only [ParametrizedAdjunction.homEquiv_eq, coendTensorFlipHomAdjunction,
    coendTensorFlipHomCore, ParametrizedAdjunction.mk'_adj,
    Adjunction.mkOfHomEquiv_homEquiv, coendTensor.ι_def]
  rfl

/-- Uncurrying the flipped tensor-hom adjunction is computed on a coend leg. -/
@[simp↓]
lemma coendTensorFlipHomAdjunction_homEquiv_symm_ι {F : C₁ ⥤ C₂ ⥤ C₃}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    {Y : D ⥤ C₂} {X : Dᵒᵖ ⥤ C₁} {Z : C₃}
    (k : X ⟶ ((coendFlipHom D H).obj (op Y)).obj Z) (d : D) :
    coendTensor.ι F X Y d ≫ (coendTensorFlipHomAdjunction D adjH).homEquiv.symm k =
      adjH.homEquiv.symm (k.app (op d)) := by
  apply adjH.homEquiv.injective
  have hh := coendTensorFlipHomAdjunction_homEquiv_app adjH
    ((coendTensorFlipHomAdjunction D adjH).homEquiv.symm k) d
  simpa only [ParametrizedAdjunction.homEquiv_eq, Equiv.apply_symm_apply] using hh.symm

/-- Fixing the covariant input gives a left adjoint. -/
theorem coendTensor_isLeftAdjoint_flip_obj {F : C₁ ⥤ C₂ ⥤ C₃}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    (Y : D ⥤ C₂) : ((coendTensor D F).flip.obj Y).IsLeftAdjoint :=
  (coendTensorFlipHomAdjunction D adjH).adj Y |>.isLeftAdjoint

/-- Evaluate a pullback-hom corner of `coendFlipHom` at an index. -/
-- The corner-map equation mentions the evaluated point and legs.
@[expose, implicit_reducible]
def coendFlipHomPullbackObjObj [HasPullbacks C₁] {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    {Y Y' : D ⥤ C₂} (g : Y ⟶ Y') {Z Z' : C₃} (p : Z ⟶ Z')
    (P : (coendFlipHom D H).PullbackObjObj g p) (d : Dᵒᵖ) :
    H.PullbackObjObj (g.app d.unop) p where
  pt := P.pt.obj d
  fst := P.fst.app d
  snd := P.snd.app d
  isPullback := P.isPullback.map ((evaluation Dᵒᵖ C₁).obj d)
  π := P.π.app d
  π_fst := NatTrans.congr_app P.π_fst d
  π_snd := NatTrans.congr_app P.π_snd d

/-- Evaluation preserves the corner map of a pullback-hom. -/
lemma coendFlipHomPullbackObjObj_π [HasPullbacks C₁] {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    {Y Y' : D ⥤ C₂} (g : Y ⟶ Y') {Z Z' : C₃} (p : Z ⟶ Z')
    (P : (coendFlipHom D H).PullbackObjObj g p) (d : Dᵒᵖ) :
    (coendFlipHomPullbackObjObj g p P d).π = P.π.app d :=
  (rfl)

/-- Levelwise membership in a morphism property gives lifting against an evaluated
pullback-hom corner. -/
lemma hasLiftingProperty_coendFlipHomPullbackObjObjπ [HasPullbacks C₁]
    {A : MorphismProperty C₁} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    {X X' : Dᵒᵖ ⥤ C₁} (f : X ⟶ X') {Y Y' : D ⥤ C₂} (g : Y ⟶ Y')
    {Z Z' : C₃} (p : Z ⟶ Z') (P : (coendFlipHom D H).PullbackObjObj g p)
    (hf : (A.functorCategory Dᵒᵖ).llp f)
    (h : ∀ d, A ((coendFlipHomPullbackObjObj g p P d).π)) :
    HasLiftingProperty f P.π := by
  apply hf
  intro d
  simpa only [← coendFlipHomPullbackObjObj_π g p P d] using h d

/-- The flipped tensor adjunction reduces lifting a corner to a levelwise lifting problem. -/
lemma hasLiftingProperty_coendTensor_of_levelwise [HasPullbacks C₁]
    {A : MorphismProperty C₁} {F : C₁ ⥤ C₂ ⥤ C₃}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adjH : F.flip ⊣₂ H) [∀ K : Dᵒᵖ ⥤ D ⥤ C₃, HasCoend K]
    {X X' : Dᵒᵖ ⥤ C₁} (f : X ⟶ X') {Y Y' : D ⥤ C₂} (g : Y ⟶ Y')
    (sq : (coendTensor D F).PushoutObjObj f g) {Z Z' : C₃} (p : Z ⟶ Z')
    (P : (coendFlipHom D H).PullbackObjObj g p)
    (hf : (A.functorCategory Dᵒᵖ).llp f)
    (h : ∀ d, A ((coendFlipHomPullbackObjObj g p P d).π)) :
    HasLiftingProperty sq.ι p :=
  ((coendTensorFlipHomAdjunction D adjH).hasLiftingProperty_iff sq.flip P).2
    (hasLiftingProperty_coendFlipHomPullbackObjObjπ f g p P hf h)

end CategoryTheory.Functor
