/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Smash
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Sphere
public import TauCeti.Topology.Category.BasedTopologicalSpace.SmashSuspension
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal structure of the pointed homotopy category

The smash product, formed in the compactly generated topology, makes the pointed homotopy category
of pointed CW complexes (`TauCeti.PointedCWHomotopyCat`) a symmetric monoidal category. The tensor
product of the classes of two based maps is the class of their smash product, and the associator,
the unitors and the braiding are the classes of the maps
`(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`, `e ∧ x ↦ x`, `x ∧ e ↦ x` and `x ∧ y ↦ y ∧ x`. The unit is the
pointed `0`-sphere `TauCeti.PointedCWHomotopyCat.sphere 0`, whose value under a reduced cohomology
theory is the group of coefficients, and `e` is its point other than the basepoint
(`TauCeti.BasedTopologicalSpace.sphereZeroPoint`).

The reduced diagonal `X → X ∧ X` (`TauCeti.PointedCWHomotopyCat.diagonal`) is natural,
cocommutative and coassociative. Pulling external products back along it gives internal products.

The suspension coordinate moves out of either factor, by natural isomorphisms `ΣX ∧ Y ≅ Σ(X ∧ Y)`
(`TauCeti.PointedCWHomotopyCat.suspTensorIso`) and `X ∧ ΣY ≅ Σ(X ∧ Y)`
(`TauCeti.PointedCWHomotopyCat.tensorSuspIso`). Moving both coordinates out of `ΣX ∧ ΣY` in the
two possible orders gives maps to `ΣΣ(X ∧ Y)` which differ by the exchange of the two coordinates
(`TauCeti.PointedCWHomotopyCat.suspTensorIso_hom_comp_map_tensorSuspIso_hom`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (smash products).
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Set Topology

namespace TauCeti

namespace BasedTopologicalSpace

/-! ### The zero-sphere is a unit for the smash product -/

/-- The point of the pointed `0`-sphere that is not the basepoint, the south pole. -/
def sphereZeroPoint : (sphere.{u} 0).carrier := (sphereHomeomorph 0).symm (-sphereNorthPole 0)

lemma sphereZeroPoint_ne_basepoint : sphereZeroPoint.{u} ≠ (sphere 0).basepoint := by
  rw [sphereZeroPoint, Ne, Homeomorph.symm_apply_eq, sphereHomeomorph_basepoint]
  exact fun h ↦ ne_neg_of_mem_unit_sphere ℝ _ h.symm

lemma eq_sphereZeroPoint_or_eq_basepoint (s : (sphere.{u} 0).carrier) :
    s = sphereZeroPoint ∨ s = (sphere 0).basepoint := by
  have hs := (sphere_eq_pair_of_finrank_eq_one finrank_euclideanSpace_fin
    (sphereNorthPole 0).property).subset (sphereHomeomorph 0 s).property
  refine hs.symm.imp (fun h ↦ ?_) fun h ↦ ?_
  · exact (Homeomorph.eq_symm_apply _).2 (Subtype.ext h)
  · exact (sphereHomeomorph 0).injective ((Subtype.ext h).trans (sphereHomeomorph_basepoint 0).symm)

private instance : DiscreteTopology (sphere.{u} 0).carrier := by
  have : Finite (sphere.{u} 0).carrier := Set.finite_univ_iff.1
    ((Set.toFinite {sphereZeroPoint, (sphere 0).basepoint}).subset
      fun s _ ↦ eq_sphereZeroPoint_or_eq_basepoint s)
  have : T2Space (sphere.{u} 0).carrier := (sphereHomeomorph 0).symm.t2Space
  infer_instance

variable {X Y Z : BasedTopologicalSpace.{u}}

open scoped Classical in
/-- The map `S⁰ ∧ X → X`, `e ∧ x ↦ x`, for the point `e` of `S⁰` other than the basepoint. -/
def smash.sphereZeroLeft (X : BasedTopologicalSpace.{u}) : Hom (smash (sphere 0) X) X :=
  smash.lift (fun s x ↦ if s = (sphere 0).basepoint then X.basepoint else x)
    (Continuous.if (fun p hp ↦ by
      have h : IsClopen {p : KelleyProd (sphere.{u} 0).carrier X.carrier |
          p.1 = (sphere 0).basepoint} :=
        (isClopen_discrete {(sphere.{u} 0).basepoint}).preimage KelleyProd.continuous_fst
      simp [h.frontier_eq] at hp) continuous_const KelleyProd.continuous_snd)
    (fun _ ↦ ite_eq_left rfl) (fun _ ↦ ite_self _)

@[simp]
lemma smash.sphereZeroLeft_mk (x : X.carrier) :
    smash.sphereZeroLeft X (smash.mk sphereZeroPoint x) = x :=
  (smash.lift_mk _ _ _ _ _ _).trans (ite_eq_right sphereZeroPoint_ne_basepoint)

/-- The map `X → S⁰ ∧ X`, `x ↦ e ∧ x`, inverse to
`TauCeti.BasedTopologicalSpace.smash.sphereZeroLeft`. -/
def smash.sphereZeroLeftInv (X : BasedTopologicalSpace.{u})
    [UCompactlyGeneratedSpace.{u} X.carrier] : Hom X (smash (sphere 0) X) :=
  ⟨⟨fun x ↦ smash.mk sphereZeroPoint x, smash.continuous_mk continuous_const continuous_id⟩,
    smash.mk_basepoint_right _⟩

@[simp]
lemma smash.sphereZeroLeftInv_apply [UCompactlyGeneratedSpace.{u} X.carrier] (x : X.carrier) :
    smash.sphereZeroLeftInv X x = smash.mk sphereZeroPoint x :=
  (rfl)

/-- Based maps out of `S⁰ ∧ X` agree if they agree on the points `e ∧ x`. -/
lemma smash.sphereZero_hom_ext {f g : Hom (smash (sphere 0) X) Y}
    (h : ∀ x, f (smash.mk sphereZeroPoint x) = g (smash.mk sphereZeroPoint x)) : f = g :=
  smash.hom_ext fun s x ↦ by
    obtain rfl | rfl := eq_sphereZeroPoint_or_eq_basepoint s
    · exact h x
    · rw [smash.mk_basepoint_left, Hom.map_basepoint_apply, Hom.map_basepoint_apply]

/-- Based maps out of `X ∧ S⁰` agree if they agree on the points `x ∧ e`. -/
lemma smash.hom_ext_sphereZero {f g : Hom (smash X (sphere 0)) Y}
    (h : ∀ x, f (smash.mk x sphereZeroPoint) = g (smash.mk x sphereZeroPoint)) : f = g :=
  smash.hom_ext fun x s ↦ by
    obtain rfl | rfl := eq_sphereZeroPoint_or_eq_basepoint s
    · exact h x
    · rw [smash.mk_basepoint_right, Hom.map_basepoint_apply, Hom.map_basepoint_apply]

@[simp]
lemma smash.sphereZeroLeftInv_comp_sphereZeroLeft [UCompactlyGeneratedSpace.{u} X.carrier] :
    (smash.sphereZeroLeftInv X).comp (smash.sphereZeroLeft X) = Hom.id (smash (sphere 0) X) :=
  smash.sphereZero_hom_ext fun x ↦ by simp

@[simp]
lemma smash.sphereZeroLeft_comp_sphereZeroLeftInv [UCompactlyGeneratedSpace.{u} X.carrier] :
    (smash.sphereZeroLeft X).comp (smash.sphereZeroLeftInv X) = Hom.id X :=
  DFunLike.ext _ _ fun x ↦ by simp

private lemma hom_id_sphereZeroPoint : Hom.id (sphere 0) sphereZeroPoint.{u} = sphereZeroPoint :=
  Hom.id_apply _

/-- The map `S⁰ ∧ X → X` is natural. -/
lemma smash.sphereZeroLeft_comp_map (f : Hom X Y) :
    (smash.sphereZeroLeft Y).comp (smash.map (Hom.id (sphere 0)) f) =
      f.comp (smash.sphereZeroLeft X) :=
  smash.sphereZero_hom_ext fun x ↦ by
    rw [Hom.comp_apply, Hom.comp_apply, smash.map_mk, hom_id_sphereZeroPoint,
      smash.sphereZeroLeft_mk, smash.sphereZeroLeft_mk]

/-- The map `X ∧ S⁰ → X`, `x ∧ e ↦ x`, is natural. -/
lemma smash.sphereZeroLeft_comp_swap_comp_map (f : Hom X Y) :
    ((smash.sphereZeroLeft Y).comp (smash.swap Y (sphere 0))).comp
        (smash.map f (Hom.id (sphere 0))) =
      f.comp ((smash.sphereZeroLeft X).comp (smash.swap X (sphere 0))) :=
  smash.hom_ext_sphereZero fun x ↦ by
    simp only [Hom.comp_apply, smash.map_mk, smash.swap_mk]
    rw [hom_id_sphereZeroPoint, smash.sphereZeroLeft_mk, smash.sphereZeroLeft_mk]

/-- The triangle identity, for the map `X ∧ S⁰ → X` given by the exchange of factors. -/
lemma smash.triangle (X Y : BasedTopologicalSpace.{u}) :
    (smash.map (Hom.id X) (smash.sphereZeroLeft Y)).comp (smash.assoc X (sphere 0) Y) =
      smash.map ((smash.sphereZeroLeft X).comp (smash.swap X (sphere 0))) (Hom.id Y) :=
  smash.hom_ext₃ fun x s y ↦ by
    obtain rfl | rfl := eq_sphereZeroPoint_or_eq_basepoint s
    · simp
    · rw [smash.mk_basepoint_right, smash.mk_basepoint_left, Hom.map_basepoint_apply,
        Hom.map_basepoint_apply]

end BasedTopologicalSpace

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

instance (X : PointedCWHomotopyCat.{u}) : UCompactlyGeneratedSpace.{u} X.obj.as.carrier :=
  isPointedCW.uCompactlyGeneratedSpace X.property

/-! ### The smash product of pointed homotopy classes -/

variable {X X' Y Y' Z Z' : PointedCWHomotopyCat.{u}}

/-- The smash product of two pointed homotopy classes. -/
def smashMap (f : X ⟶ X') (g : Y ⟶ Y') :
    of (X.obj.as.smash Y.obj.as) (isPointedCW_smash X.property Y.property) ⟶
      of (X'.obj.as.smash Y'.obj.as) (isPointedCW_smash X'.property Y'.property) :=
  homMk (smash.map (homMk_surjective (hX := X.property) (hY := X'.property) f).choose
    (homMk_surjective (hX := Y.property) (hY := Y'.property) g).choose)

section

variable {A A' B B' : BasedTopologicalSpace.{u}} {hA : isPointedCW A} {hA' : isPointedCW A'}
  {hB : isPointedCW B} {hB' : isPointedCW B'}

/-- The smash product of the classes of `f` and `g` is the class of `f ∧ g`. -/
lemma smashMap_homMk (f : A ⟶ A') (g : B ⟶ B') :
    smashMap (homMk (hX := hA) (hY := hA') f) (homMk (hX := hB) (hY := hB') g) =
      homMk (smash.map f g) := by
  refine (homMk_eq_homMk_iff _ _).2 (homotopicRel_iff.1 (homotopicRel_smash_map ?_ ?_))
  · exact homotopicRel_iff.2 ((homMk_eq_homMk_iff _ _).1 (homMk_surjective _).choose_spec)
  · exact homotopicRel_iff.2 ((homMk_eq_homMk_iff _ _).1 (homMk_surjective _).choose_spec)

/-- The isomorphism of pointed CW complexes given by two mutually inverse based maps. -/
@[expose, simps]
def isoMk (f : Hom A B) (g : Hom B A) (h₁ : g.comp f = Hom.id A) (h₂ : f.comp g = Hom.id B) :
    of A hA ≅ of B hB where
  hom := homMk f
  inv := homMk g
  hom_inv_id := by rw [← homMk_comp, h₁, homMk_id]
  inv_hom_id := by rw [← homMk_comp, h₂, homMk_id]

end

/-! ### The monoidal structure -/

/-- The braiding of pointed CW complexes, the class of `x ∧ y ↦ y ∧ x`. -/
def smashSwapIso (X Y : PointedCWHomotopyCat.{u}) :
    of (X.obj.as.smash Y.obj.as) (isPointedCW_smash X.property Y.property) ≅
      of (Y.obj.as.smash X.obj.as) (isPointedCW_smash Y.property X.property) :=
  isoMk (smash.swap _ _) (smash.swap _ _) smash.swap_comp_swap smash.swap_comp_swap

private lemma smashSwapIso_hom_of {A B : BasedTopologicalSpace.{u}} {hA : isPointedCW A}
    {hB : isPointedCW B} : (smashSwapIso (of A hA) (of B hB)).hom = homMk (smash.swap A B) :=
  (rfl)

/-- The left unitor of pointed CW complexes, the class of `e ∧ x ↦ x`. -/
def sphereZeroSmashIso (X : PointedCWHomotopyCat.{u}) :
    of ((BasedTopologicalSpace.sphere 0).smash X.obj.as)
      (isPointedCW_smash (isPointedCW_sphere 0) X.property) ≅ X :=
  isoMk (hB := X.property) (smash.sphereZeroLeft X.obj.as) (smash.sphereZeroLeftInv X.obj.as)
    smash.sphereZeroLeftInv_comp_sphereZeroLeft smash.sphereZeroLeft_comp_sphereZeroLeftInv

/-- The smash product, the pointed `0`-sphere, and the classes of the maps
`(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`, `e ∧ x ↦ x` and `x ∧ e ↦ x`. -/
instance : MonoidalCategoryStruct PointedCWHomotopyCat.{u} where
  tensorObj X Y := of (X.obj.as.smash Y.obj.as) (isPointedCW_smash X.property Y.property)
  whiskerLeft X _ _ f := smashMap (𝟙 X) f
  whiskerRight f Y := smashMap f (𝟙 Y)
  tensorHom := smashMap
  tensorUnit := sphere 0
  associator X Y Z := isoMk (smash.assoc X.obj.as Y.obj.as Z.obj.as) (smash.assocInv _ _ _)
    (smash.assocInv_comp_assoc _ _ _) (smash.assoc_comp_assocInv _ _ _)
  leftUnitor := sphereZeroSmashIso
  rightUnitor X := smashSwapIso X (sphere 0) ≪≫ sphereZeroSmashIso X

section Of

variable {A A' B B' C : BasedTopologicalSpace.{u}} {hA : isPointedCW A} {hA' : isPointedCW A'}
  {hB : isPointedCW B} {hB' : isPointedCW B'} {hC : isPointedCW C}

@[simp]
lemma of_tensorObj_of : of A hA ⊗ of B hB = of (A.smash B) (isPointedCW_smash hA hB) :=
  rfl

lemma tensorUnit_eq : 𝟙_ PointedCWHomotopyCat.{u} = sphere 0 :=
  rfl

/-- The tensor product of the classes of two based maps is the class of their smash product. -/
@[simp]
lemma homMk_tensorHom_homMk (f : A ⟶ A') (g : B ⟶ B') :
    homMk (hX := hA) (hY := hA') f ⊗ₘ homMk (hX := hB) (hY := hB') g = homMk (smash.map f g) :=
  smashMap_homMk f g

@[simp]
lemma homMk_whiskerRight (f : A ⟶ A') :
    homMk (hX := hA) (hY := hA') f ▷ of B hB = homMk (smash.map f (Hom.id B)) :=
  (congrArg (smashMap _) (homMk_id hB).symm).trans (smashMap_homMk _ _)

@[simp]
lemma whiskerLeft_homMk (g : B ⟶ B') :
    of A hA ◁ homMk (hX := hB) (hY := hB') g = homMk (smash.map (Hom.id A) g) :=
  (congrArg (smashMap · _) (homMk_id hA).symm).trans (smashMap_homMk _ _)

lemma associator_hom_of :
    (α_ (of A hA) (of B hB) (of C hC)).hom = homMk (smash.assoc A B C) :=
  (rfl)

lemma associator_inv_of :
    (α_ (of A hA) (of B hB) (of C hC)).inv = homMk (smash.assocInv A B C) :=
  (rfl)

lemma leftUnitor_hom_of : (λ_ (of A hA)).hom = homMk (smash.sphereZeroLeft A) :=
  (rfl)

lemma rightUnitor_hom_of :
    (ρ_ (of A hA)).hom = homMk ((smash.sphereZeroLeft A).comp (smash.swap A (.sphere 0))) :=
  (homMk_comp _ _).symm

end Of

/-- The based map `f'` represents the morphism `f` of `TauCeti.PointedCWHomotopyCat`. -/
private def Represents (f' : X.obj.as ⟶ Y.obj.as) (f : X ⟶ Y) : Prop :=
  homMk (hX := X.property) (hY := Y.property) f' = f

private lemma exists_represents (f : X ⟶ Y) : ∃ f' : X.obj.as ⟶ Y.obj.as, Represents f' f :=
  homMk_surjective (hX := X.property) (hY := Y.property) f

namespace Represents

private lemma id (X : PointedCWHomotopyCat.{u}) : Represents (Hom.id X.obj.as) (𝟙 X) :=
  homMk_id X.property

variable {f' : X.obj.as ⟶ X'.obj.as} {f : X ⟶ X'} {g' : Y.obj.as ⟶ Y'.obj.as} {g : Y ⟶ Y'}

private lemma comp {h' : X'.obj.as ⟶ Z.obj.as} {h : X' ⟶ Z} (hf : Represents f' f)
    (hh : Represents h' h) : Represents (Hom.comp h' f') (f ≫ h) :=
  (homMk_comp f' h').trans (congrArg₂ (· ≫ ·) hf hh)

private lemma tensorHom (hf : Represents f' f) (hg : Represents g' g) :
    Represents (X := X ⊗ Y) (Y := X' ⊗ Y') (smash.map f' g') (f ⊗ₘ g) :=
  (smashMap_homMk f' g').symm.trans (congrArg₂ smashMap hf hg)

private lemma whiskerRight (hf : Represents f' f) (Y : PointedCWHomotopyCat.{u}) :
    Represents (X := X ⊗ Y) (Y := X' ⊗ Y) (smash.map f' (Hom.id Y.obj.as)) (f ▷ Y) :=
  hf.tensorHom (.id Y)

private lemma whiskerLeft (X : PointedCWHomotopyCat.{u}) (hg : Represents g' g) :
    Represents (X := X ⊗ Y) (Y := X ⊗ Y') (smash.map (Hom.id X.obj.as) g') (X ◁ g) :=
  (Represents.id X).tensorHom hg

private lemma eq {f₁' f₂' : X.obj.as ⟶ Y.obj.as} {f₁ f₂ : X ⟶ Y} (h₁ : Represents f₁' f₁)
    (h₂ : Represents f₂' f₂) (h : f₁' = f₂') : f₁ = f₂ :=
  h₁.symm.trans ((congrArg _ h).trans h₂)

private lemma associator (X Y Z : PointedCWHomotopyCat.{u}) :
    Represents (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z) (smash.assoc X.obj.as Y.obj.as Z.obj.as)
      (α_ X Y Z).hom :=
  associator_hom_of (hA := X.property) (hB := Y.property) (hC := Z.property) |>.symm

private lemma associator_inv (X Y Z : PointedCWHomotopyCat.{u}) :
    Represents (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Y) ⊗ Z) (smash.assocInv X.obj.as Y.obj.as Z.obj.as)
      (α_ X Y Z).inv :=
  associator_inv_of (hA := X.property) (hB := Y.property) (hC := Z.property) |>.symm

private lemma leftUnitor (X : PointedCWHomotopyCat.{u}) :
    Represents (X := 𝟙_ _ ⊗ X) (Y := X) (smash.sphereZeroLeft X.obj.as) (λ_ X).hom :=
  leftUnitor_hom_of (hA := X.property) |>.symm

private lemma rightUnitor (X : PointedCWHomotopyCat.{u}) :
    Represents (X := X ⊗ 𝟙_ _) (Y := X)
      ((smash.sphereZeroLeft X.obj.as).comp (smash.swap X.obj.as (.sphere 0))) (ρ_ X).hom :=
  rightUnitor_hom_of (hA := X.property) |>.symm

private lemma swap (X Y : PointedCWHomotopyCat.{u}) :
    Represents (X := X ⊗ Y) (Y := Y ⊗ X) (smash.swap X.obj.as Y.obj.as) (smashSwapIso X Y).hom :=
  smashSwapIso_hom_of (hA := X.property) (hB := Y.property) |>.symm

end Represents

/-- **The smash product makes the pointed homotopy category of pointed CW complexes a monoidal
category**, with the pointed `0`-sphere as unit. -/
instance : MonoidalCategory PointedCWHomotopyCat.{u} :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      exact ((Represents.id X).tensorHom (.id Y)).eq (.id (X ⊗ Y)) smash.map_id)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      obtain ⟨f₁', hf₁⟩ := exists_represents f₁
      obtain ⟨f₂', hf₂⟩ := exists_represents f₂
      obtain ⟨g₁', hg₁⟩ := exists_represents g₁
      obtain ⟨g₂', hg₂⟩ := exists_represents g₂
      exact ((hf₁.tensorHom hf₂).comp (hg₁.tensorHom hg₂)).eq
        ((hf₁.comp hg₁).tensorHom (hf₂.comp hg₂)) (smash.map_comp _ _ _ _).symm)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      obtain ⟨f₁', h₁⟩ := exists_represents f₁
      obtain ⟨f₂', h₂⟩ := exists_represents f₂
      obtain ⟨f₃', h₃⟩ := exists_represents f₃
      exact (((h₁.tensorHom h₂).tensorHom h₃).comp (.associator _ _ _)).eq
        ((Represents.associator _ _ _).comp (h₁.tensorHom (h₂.tensorHom h₃)))
        (smash.assoc_comp_map_map _ _ _))
    (leftUnitor_naturality := fun f ↦ by
      obtain ⟨f', h⟩ := exists_represents f
      exact ((h.whiskerLeft _).comp (.leftUnitor _)).eq ((Represents.leftUnitor _).comp h)
        (smash.sphereZeroLeft_comp_map _))
    (rightUnitor_naturality := fun f ↦ by
      obtain ⟨f', h⟩ := exists_represents f
      exact ((h.whiskerRight _).comp (.rightUnitor _)).eq ((Represents.rightUnitor _).comp h)
        (smash.sphereZeroLeft_comp_swap_comp_map _))
    (pentagon := fun W X Y Z ↦ by
      exact (((Represents.associator W X Y).whiskerRight Z).comp ((Represents.associator W _ Z).comp
        ((Represents.associator X Y Z).whiskerLeft W))).eq
          ((Represents.associator _ Y Z).comp (.associator W X _)) (smash.pentagon _ _ _ _))
    (triangle := fun X Y ↦ by
      exact ((Represents.associator X _ Y).comp ((Represents.leftUnitor Y).whiskerLeft X)).eq
        ((Represents.rightUnitor X).whiskerRight Y) (smash.triangle _ _))

/-- **The exchange of factors is a symmetric braiding.** -/
instance : SymmetricCategory PointedCWHomotopyCat.{u} where
  braiding := smashSwapIso
  braiding_naturality_right X _ _ f := by
    obtain ⟨f', h⟩ := exists_represents f
    exact ((h.whiskerLeft X).comp (.swap _ _)).eq ((Represents.swap _ _).comp (h.whiskerRight X))
      (smash.swap_comp_map _ _)
  braiding_naturality_left f Z := by
    obtain ⟨f', h⟩ := exists_represents f
    exact ((h.whiskerRight Z).comp (.swap _ _)).eq ((Represents.swap _ _).comp (h.whiskerLeft Z))
      (smash.swap_comp_map _ _)
  hexagon_forward X Y Z := by
    exact ((Represents.associator X Y Z).comp ((Represents.swap X _).comp (.associator Y Z X))).eq
      (((Represents.swap X Y).whiskerRight Z).comp ((Represents.associator Y X Z).comp
        ((Represents.swap X Z).whiskerLeft Y))) (smash.hexagon _ _ _)
  hexagon_reverse X Y Z := by
    exact ((Represents.associator_inv X Y Z).comp ((Represents.swap _ Z).comp
      (.associator_inv Z X Y))).eq (((Represents.swap Y Z).whiskerLeft X).comp
        ((Represents.associator_inv X Z Y).comp ((Represents.swap X Z).whiskerRight Y)))
      (smash.hexagon_inv _ _ _)
  symmetry X Y := by
    exact ((Represents.swap X Y).comp (.swap Y X)).eq (.id (X ⊗ Y)) smash.swap_comp_swap

/-- The braiding is the class of `x ∧ y ↦ y ∧ x`. -/
lemma braiding_hom_of {A B : BasedTopologicalSpace.{u}} {hA : isPointedCW A} {hB : isPointedCW B} :
    (β_ (of A hA) (of B hB)).hom = homMk (smash.swap A B) :=
  (rfl)

/-! ### The reduced diagonal -/

/-- The **reduced diagonal** `X ⟶ X ∧ X`, the class of `x ↦ x ∧ x`. -/
def diagonal (X : PointedCWHomotopyCat.{u}) : X ⟶ X ⊗ X :=
  homMk (hX := X.property) (smash.diagonal X.obj.as)

lemma diagonal_of {A : BasedTopologicalSpace.{u}} {hA : isPointedCW A}
    [UCompactlyGeneratedSpace.{u} A.carrier] : diagonal (of A hA) = homMk (smash.diagonal A) :=
  (rfl)

private lemma Represents.diagonal (X : PointedCWHomotopyCat.{u}) :
    Represents (Y := X ⊗ X) (smash.diagonal X.obj.as) (diagonal X) :=
  rfl

/-- The reduced diagonal is natural. -/
@[reassoc]
lemma diagonal_naturality (f : X ⟶ Y) : f ≫ diagonal Y = diagonal X ≫ (f ⊗ₘ f) := by
  obtain ⟨f', h⟩ := exists_represents f
  exact (h.comp (.diagonal Y)).eq ((Represents.diagonal X).comp (h.tensorHom h))
    (smash.diagonal_comp f')

/-- The reduced diagonal is cocommutative. -/
@[reassoc (attr := simp)]
lemma diagonal_braiding (X : PointedCWHomotopyCat.{u}) :
    diagonal X ≫ (β_ X X).hom = diagonal X :=
  ((Represents.diagonal X).comp (.swap X X)).eq (.diagonal X) smash.swap_comp_diagonal

/-- The reduced diagonal is coassociative. -/
@[reassoc]
lemma diagonal_whiskerRight_associator (X : PointedCWHomotopyCat.{u}) :
    diagonal X ≫ diagonal X ▷ X ≫ (α_ X X X).hom = diagonal X ≫ X ◁ diagonal X :=
  ((Represents.diagonal X).comp (((Represents.diagonal X).whiskerRight X).comp
    (.associator X X X))).eq ((Represents.diagonal X).comp ((Represents.diagonal X).whiskerLeft X))
      smash.assoc_comp_map_diagonal_comp_diagonal

/-! ### Suspension coordinates -/

private lemma Represents.susp {f' : X.obj.as ⟶ Y.obj.as} {f : X ⟶ Y}
    (h : Represents f' f) : Represents (X := reducedSuspension.obj X) (Y := reducedSuspension.obj Y)
      (BasedTopologicalSpace.reducedSuspension.map f') (reducedSuspension.map f) :=
  congrArg PointedCWHomotopyCat.reducedSuspension.map h

/-- The isomorphism `ΣX ∧ Y ≅ Σ(X ∧ Y)`, `[x, t] ∧ y ↦ [x ∧ y, t]`, which moves a suspension
coordinate out of the first factor. -/
def suspTensorIso (X Y : PointedCWHomotopyCat.{u}) :
    reducedSuspension.obj X ⊗ Y ≅ reducedSuspension.obj (X ⊗ Y) :=
  isoMk (smash.suspLeft X.obj.as Y.obj.as) (smash.suspLeftInv X.obj.as Y.obj.as)
    smash.suspLeftInv_comp_suspLeft smash.suspLeft_comp_suspLeftInv

/-- The isomorphism `X ∧ ΣY ≅ Σ(X ∧ Y)`, `x ∧ [y, t] ↦ [x ∧ y, t]`, which moves a suspension
coordinate out of the second factor: it is `TauCeti.PointedCWHomotopyCat.suspTensorIso` conjugated
by the braiding. -/
@[expose] def tensorSuspIso (X Y : PointedCWHomotopyCat.{u}) :
    X ⊗ reducedSuspension.obj Y ≅ reducedSuspension.obj (X ⊗ Y) :=
  β_ X (reducedSuspension.obj Y) ≪≫ suspTensorIso Y X ≪≫ reducedSuspension.mapIso (β_ Y X)

/-- The exchange `[[x, s], t] ↦ [[x, t], s]` of the coordinates of a double suspension. -/
def suspensionSwap (X : PointedCWHomotopyCat.{u}) :
    reducedSuspension.obj (reducedSuspension.obj X) ⟶
      reducedSuspension.obj (reducedSuspension.obj X) :=
  homMk (hX := isPointedCW_reducedSuspension (isPointedCW_reducedSuspension X.property))
    (hY := isPointedCW_reducedSuspension (isPointedCW_reducedSuspension X.property))
    (BasedTopologicalSpace.suspensionSwap X.obj.as)

private lemma Represents.suspTensorIso (X Y : PointedCWHomotopyCat.{u}) :
    Represents (X := reducedSuspension.obj X ⊗ Y) (Y := reducedSuspension.obj (X ⊗ Y))
      (smash.suspLeft X.obj.as Y.obj.as) (suspTensorIso X Y).hom :=
  rfl

private lemma Represents.tensorSuspIso (X Y : PointedCWHomotopyCat.{u}) :
    Represents (X := X ⊗ reducedSuspension.obj Y) (Y := reducedSuspension.obj (X ⊗ Y))
      (smash.suspRight X.obj.as Y.obj.as) (tensorSuspIso X Y).hom :=
  (Represents.swap X (reducedSuspension.obj Y)).comp
    ((Represents.suspTensorIso Y X).comp (Represents.swap Y X).susp)

private lemma Represents.suspensionSwap (X : PointedCWHomotopyCat.{u}) :
    Represents (X := reducedSuspension.obj (reducedSuspension.obj X))
      (Y := reducedSuspension.obj (reducedSuspension.obj X))
      (BasedTopologicalSpace.suspensionSwap X.obj.as) (suspensionSwap X) :=
  rfl

/-- The isomorphism `ΣX ∧ Y ≅ Σ(X ∧ Y)` is natural. -/
@[reassoc]
lemma suspTensorIso_hom_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (reducedSuspension.map f ⊗ₘ g) ≫ (suspTensorIso X' Y').hom =
      (suspTensorIso X Y).hom ≫ reducedSuspension.map (f ⊗ₘ g) := by
  obtain ⟨f', hf⟩ := exists_represents f
  obtain ⟨g', hg⟩ := exists_represents g
  exact ((hf.susp.tensorHom hg).comp (.suspTensorIso X' Y')).eq
    ((Represents.suspTensorIso X Y).comp (hf.tensorHom hg).susp)
    (smash.suspLeft_comp_map f' g')

/-- Moving the two coordinates out of `ΣX ∧ ΣY` in the two possible orders gives maps to
`ΣΣ(X ∧ Y)` which differ by the exchange of the coordinates. -/
lemma suspTensorIso_hom_comp_map_tensorSuspIso_hom (X Y : PointedCWHomotopyCat.{u}) :
    (suspTensorIso X (reducedSuspension.obj Y)).hom ≫
        reducedSuspension.map (tensorSuspIso X Y).hom =
      (tensorSuspIso (reducedSuspension.obj X) Y).hom ≫
        reducedSuspension.map (suspTensorIso X Y).hom ≫ suspensionSwap (X ⊗ Y) :=
  ((Represents.suspTensorIso X _).comp (Represents.tensorSuspIso X Y).susp).eq
    ((Represents.tensorSuspIso _ Y).comp ((Represents.suspTensorIso X Y).susp.comp
      (.suspensionSwap (X ⊗ Y)))) smash.map_suspRight_comp_suspLeft

end PointedCWHomotopyCat

end TauCeti
