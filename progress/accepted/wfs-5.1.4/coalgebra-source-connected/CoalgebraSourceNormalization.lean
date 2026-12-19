module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import TauCeti.CategoryTheory.MorphismProperty.Factorization

@[expose] public section

namespace CategoryTheory.Comonad

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- The identity object in the arrow category, kept as an exact `Arrow.mk`. -/
abbrev identityArrow (X : C) : Arrow C := Arrow.mk (𝟙 X)

/-- The square `(f, f)` between identity arrows. -/
def identityMap {X Y : C} (f : X ⟶ Y) : identityArrow X ⟶ identityArrow Y :=
  Arrow.homMk f f (by simp)

@[simp] lemma identityMap_left {X Y : C} (f : X ⟶ Y) :
    (identityMap f).left = f := rfl

@[simp] lemma identityMap_right {X Y : C} (f : X ⟶ Y) :
    (identityMap f).right = f := rfl

/-- The source square `(1, f)` from the identity on the source of `f` to `f`. -/
def sourceSquare (f : Arrow C) : identityArrow f.left ⟶ f :=
  Arrow.homMk (𝟙 f.left) f.hom (by simp)

@[simp] lemma sourceSquare_left (f : Arrow C) : (sourceSquare f).left = 𝟙 f.left := rfl

@[simp] lemma sourceSquare_right (f : Arrow C) : (sourceSquare f).right = f.hom := rfl

/-- The three elementary source-connectedness conditions on a comonad on arrows.

These are the duals of conditions (a)--(c) in Bourke--Garner, Proposition 5:
identity arrows have coalgebra structures, every `(f, f)` is a coalgebra map between them,
and every coalgebra has its distinguished source square. No factorization is assumed. -/
structure ArrowSourceConnected (G : Comonad (Arrow C)) where
  idStr (X : C) : identityArrow X ⟶ G.obj (identityArrow X)
  idStr_counit (X : C) : idStr X ≫ G.ε.app (identityArrow X) = 𝟙 (identityArrow X)
  idStr_coassoc (X : C) : idStr X ≫ G.δ.app (identityArrow X) =
    idStr X ≫ G.map (idStr X)
  idMap_h {X Y : C} (f : X ⟶ Y) : idStr X ≫ G.map (identityMap f) =
    identityMap f ≫ idStr Y
  source_h (a : G.Coalgebra) : idStr a.A.left ≫ G.map (sourceSquare a.A) =
    sourceSquare a.A ≫ a.a

namespace ArrowSourceConnected

variable {G : Comonad (Arrow C)} (D : ArrowSourceConnected G)

/-- The chosen coalgebra structure on an identity arrow. -/
def identityCoalgebra (X : C) : G.Coalgebra where
  A := identityArrow X
  a := D.idStr X
  counit := D.idStr_counit X
  coassoc := D.idStr_coassoc X

@[simp] lemma identityCoalgebra_A (X : C) : (D.identityCoalgebra X).A = identityArrow X := rfl

@[simp] lemma identityCoalgebra_a (X : C) : (D.identityCoalgebra X).a = D.idStr X := rfl

/-- The coalgebra morphism `(f, f)` between identity coalgebras. -/
def identityMapHom {X Y : C} (f : X ⟶ Y) :
    D.identityCoalgebra X ⟶ D.identityCoalgebra Y where
  f := identityMap f
  h := D.idMap_h f

@[simp] lemma identityMapHom_f {X Y : C} (f : X ⟶ Y) :
    (D.identityMapHom f).f = identityMap f := rfl

/-- The distinguished source square, as a coalgebra morphism. -/
def sourceHom (a : G.Coalgebra) : D.identityCoalgebra a.A.left ⟶ a where
  f := sourceSquare a.A
  h := D.source_h a

@[simp] lemma sourceHom_f (a : G.Coalgebra) : (D.sourceHom a).f = sourceSquare a.A := rfl

/-- Lift the source square on `f` to a coalgebra morphism into the cofree coalgebra on `f`. -/
def cofreeLift (f : Arrow C) : D.identityCoalgebra f.left ⟶ G.cofree.obj f :=
  G.adj.homEquiv (D.identityCoalgebra f.left) f (sourceSquare f)

/-- The adjunction equation for the lifted source square. -/
lemma cofreeLift_f_comp_counit (f : Arrow C) :
    (D.cofreeLift f).f ≫ G.ε.app f = sourceSquare f := by
  have h := (G.adj.homEquiv (D.identityCoalgebra f.left) f).symm_apply_apply (sourceSquare f)
  rw [G.adj.homEquiv_counit] at h
  simpa only [cofreeLift, Comonad.forget_map, Comonad.adj_counit] using h

@[simp] lemma cofreeLift_left_counit_left (f : Arrow C) :
    (D.cofreeLift f).f.left ≫ (G.ε.app f).left = 𝟙 f.left := by
  have h := congrArg Arrow.Hom.left (D.cofreeLift_f_comp_counit f)
  simpa only [Arrow.comp_left, sourceSquare_left] using h

/-- The two coalgebra maps whose comparison proves the other inverse equation. -/
lemma identityMapHom_cofreeLift_eq_sourceHom (f : Arrow C) :
    D.identityMapHom (G.ε.app f).left ≫ D.cofreeLift f =
      D.sourceHom (G.cofree.obj f) := by
  apply (G.adj.homEquiv (D.identityCoalgebra (G.obj f).left) f).symm.injective
  simp only [Adjunction.homEquiv_counit, Comonad.forget_map, Comonad.adj_counit,
    Comonad.Coalgebra.comp_f]
  rw [Category.assoc, D.cofreeLift_f_comp_counit]
  -- Normalize the cofree carrier before comparing the two underlying squares componentwise.
  change identityMap (G.ε.app f).left ≫ sourceSquare f =
    sourceSquare (G.obj f) ≫ G.ε.app f
  apply Arrow.hom_ext
  · simp only [Arrow.comp_left, identityMap_left, sourceSquare_left]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [Arrow.comp_right, identityMap_right, sourceSquare_right]
    exact (G.ε.app f).w

/-- The counit source component followed by its explicit candidate inverse is the identity. -/
lemma counit_left_cofreeLift_left (f : Arrow C) :
    (G.ε.app f).left ≫ (D.cofreeLift f).f.left = 𝟙 (G.obj f).left := by
  have h₀ := congrArg Comonad.Coalgebra.Hom.f
    (D.identityMapHom_cofreeLift_eq_sourceHom f)
  have h := congrArg Arrow.Hom.left h₀
  -- The change only reduces coalgebra composition and the identity/cofree carriers.
  change (identityMap (G.ε.app f).left ≫ (D.cofreeLift f).f).left =
    (sourceSquare (G.obj f)).left at h
  exact h

/-- The explicit isomorphism exhibiting invertibility of the counit source component. -/
def counitLeftIso (f : Arrow C) : (G.obj f).left ≅ f.left where
  hom := (G.ε.app f).left
  inv := (D.cofreeLift f).f.left
  hom_inv_id := D.counit_left_cofreeLift_left f
  inv_hom_id := D.cofreeLift_left_counit_left f

@[simp] lemma counitLeftIso_hom (f : Arrow C) :
    (D.counitLeftIso f).hom = (G.ε.app f).left := rfl

@[simp] lemma counitLeftIso_inv (f : Arrow C) :
    (D.counitLeftIso f).inv = (D.cofreeLift f).f.left := rfl

include D in
/-- Source-connectedness forces each counit source component to be invertible. -/
lemma isIso_counit_left (f : Arrow C) : IsIso (G.ε.app f).left := by
  rw [← counitLeftIso_hom D f]
  infer_instance

/-- Replace the first factor by a source-normalized arrow. -/
abbrev normalizedObj (f : Arrow C) : Arrow C :=
  Arrow.mk ((D.counitLeftIso f).inv ≫ (G.obj f).hom)

@[simp] lemma normalizedObj_left (f : Arrow C) : (D.normalizedObj f).left = f.left := rfl

@[simp] lemma normalizedObj_right (f : Arrow C) : (D.normalizedObj f).right = (G.obj f).right := rfl

@[simp] lemma normalizedObj_hom (f : Arrow C) :
    (D.normalizedObj f).hom = (D.counitLeftIso f).inv ≫ (G.obj f).hom := rfl

/-- The source-normalizing isomorphism of arrows. -/
def normalizationIso (f : Arrow C) : G.obj f ≅ D.normalizedObj f :=
  Arrow.isoMk (D.counitLeftIso f) (Iso.refl _) (by
    simp only [normalizedObj, Arrow.mk_hom, Iso.refl_hom, Category.comp_id,
      Iso.hom_inv_id_assoc])

@[simp] lemma normalizationIso_hom_left (f : Arrow C) :
    (D.normalizationIso f).hom.left = (D.counitLeftIso f).hom := rfl

@[simp] lemma normalizationIso_inv_left (f : Arrow C) :
    (D.normalizationIso f).inv.left = (D.counitLeftIso f).inv := rfl

/-- The conjugated action before exposing its source component. -/
def transportMap {f g : Arrow C} (φ : f ⟶ g) :
    D.normalizedObj f ⟶ D.normalizedObj g :=
  (D.normalizationIso f).inv ≫ G.map φ ≫ (D.normalizationIso g).hom

/-- The source component of the conjugated action is exactly the input component. -/
lemma transportMap_left {f g : Arrow C} (φ : f ⟶ g) :
    (D.transportMap φ).left = φ.left := by
  have h := congrArg Arrow.Hom.left (G.ε.naturality φ)
  simp only [transportMap, Arrow.comp_left, normalizationIso_inv_left,
    normalizationIso_hom_left]
  change (D.counitLeftIso f).inv ≫ (G.map φ).left ≫ (D.counitLeftIso g).hom = φ.left
  simp only [Arrow.comp_left, Functor.id_map] at h
  simp only [counitLeftIso_hom]
  rw [h]
  exact (D.counitLeftIso f).inv_hom_id_assoc _

/-- The comonad functor transported to source-normalized arrows, in raw factorization form. -/
def normalizedFunctor : Arrow C ⥤ Arrow C where
  obj := D.normalizedObj
  map {f g} φ := Arrow.homMk φ.left (D.transportMap φ).right (by
    have h := (D.transportMap φ).w
    rw [D.transportMap_left φ] at h
    exact h)
  map_id f := by
    apply Arrow.hom_ext <;> simp [transportMap, normalizationIso]
  map_comp {f g h} φ ψ := by
    apply Arrow.hom_ext <;> simp [transportMap, normalizationIso, Category.assoc]

/-- Naturality of the source-normalizing arrow isomorphisms. -/
def normalizationNatIso : G.toFunctor ≅ D.normalizedFunctor :=
  NatIso.ofComponents D.normalizationIso (by
    intro f g φ
    apply Arrow.hom_ext
    · change (G.map φ).left ≫ (G.ε.app g).left = (G.ε.app f).left ≫ φ.left
      exact congrArg Arrow.Hom.left (G.ε.naturality φ)
    · change (G.map φ).right ≫ 𝟙 (G.obj g).right =
        𝟙 (G.obj f).right ≫ (D.transportMap φ).right
      simp [transportMap, normalizationIso])

/-- The transported comonad on source-normalized arrows. -/
abbrev normalizedComonad : Comonad (Arrow C) := G.transport D.normalizationNatIso

@[simp] lemma normalizedComonad_obj (f : Arrow C) :
    D.normalizedComonad.obj f = D.normalizedObj f := rfl

@[simp] lemma normalizedComonad_obj_left (f : Arrow C) :
    (D.normalizedComonad.obj f).left = f.left := rfl

@[simp] lemma normalizedComonad_obj_hom (f : Arrow C) :
    (D.normalizedComonad.obj f).hom = (D.normalizedObj f).hom := rfl

/-- The action of the transported comonad before taking source components. -/
lemma normalizedComonad_map {f g : Arrow C} (φ : f ⟶ g) :
    D.normalizedComonad.map φ = D.transportMap φ := by
  apply Arrow.hom_ext
  · exact (D.transportMap_left φ).symm
  · rfl

/-- The transported comonad commutes with the source functor on morphisms. -/
lemma normalizedComonad_map_left {f g : Arrow C} (φ : f ⟶ g) :
    (D.normalizedComonad.map φ).left = φ.left := by
  rw [D.normalizedComonad_map]
  exact D.transportMap_left φ

/-- The transported counit has the expected conjugated formula. -/
lemma normalizedComonad_ε_app (f : Arrow C) :
    D.normalizedComonad.ε.app f = (D.normalizationIso f).inv ≫ G.ε.app f := rfl

/-- The transported comonad is strictly over the source functor. -/
lemma normalizedComonad_ε_app_left (f : Arrow C) :
    (D.normalizedComonad.ε.app f).left = 𝟙 f.left := by
  rw [D.normalizedComonad_ε_app]
  simp only [Arrow.comp_left, normalizationIso_inv_left]
  exact (D.counitLeftIso f).inv_hom_id

/-- The transported comultiplication has the expected conjugated formula. -/
lemma normalizedComonad_δ_app (f : Arrow C) :
    D.normalizedComonad.δ.app f =
      ((D.normalizationIso f).inv ≫ G.δ.app f) ≫
        ((D.normalizationIso (G.obj f)).hom ≫
          D.normalizedComonad.map (D.normalizationIso f).hom) := by
  -- Expose the horizontal natural-transformation composition used by comonad transport.
  simp only [normalizedComonad, Comonad.transport, NatTrans.comp_app,
    Functor.comp_obj, NatTrans.hcomp_app, Category.assoc]
  with_unfolding_all rfl

/-- The original comonad and its source-normalized transport are isomorphic as comonads. -/
def normalizationComonadIso : G ≅ D.normalizedComonad :=
  ComonadIso.mk D.normalizationNatIso
    (fun X ↦ by
      change (D.normalizationIso X).hom ≫ D.normalizedComonad.ε.app X = G.ε.app X
      rw [D.normalizedComonad_ε_app]
      simp)
    (fun X ↦ by
      change (D.normalizationIso X).hom ≫ D.normalizedComonad.δ.app X =
        G.δ.app X ≫ (D.normalizationIso (G.obj X)).hom ≫
          D.normalizedComonad.map (D.normalizationIso X).hom
      rw [D.normalizedComonad_δ_app]
      simp [Category.assoc])

@[simp] lemma normalizationComonadIso_toNatIso :
    ComonadIso.toNatIso D.normalizationComonadIso = D.normalizationNatIso := rfl

/-- The middle-object part of the normalized factorization. -/
abbrev factorizationZ : Arrow C ⥤ C := D.normalizedComonad.toFunctor ⋙ Arrow.rightFunc

/-- The first-factor part of the normalized factorization. -/
def factorizationI : Arrow.leftFunc ⟶ D.factorizationZ where
  app f := (D.normalizedComonad.obj f).hom
  naturality {_f _g} φ := by
    have h := (D.normalizedComonad.map φ).w
    rw [D.normalizedComonad_map_left φ] at h
    exact h

/-- The second-factor part of the normalized factorization. -/
def factorizationP : D.factorizationZ ⟶ Arrow.rightFunc where
  app f := (D.normalizedComonad.ε.app f).right
  naturality {_f _g} φ := congrArg Arrow.Hom.right (D.normalizedComonad.ε.naturality φ)

@[simp] lemma factorizationZ_obj (f : Arrow C) :
    D.factorizationZ.obj f = (G.obj f).right := rfl

@[simp] lemma factorizationZ_map {f g : Arrow C} (φ : f ⟶ g) :
    D.factorizationZ.map φ = (D.normalizedComonad.map φ).right := rfl

@[simp] lemma factorizationI_app (f : Arrow C) :
    D.factorizationI.app f = (D.counitLeftIso f).inv ≫ (G.obj f).hom := rfl

/-- The second factor is unchanged by source normalization. -/
@[simp] lemma factorizationP_app (f : Arrow C) :
    D.factorizationP.app f = (G.ε.app f).right := by
  simp [factorizationP, normalizedComonad_ε_app, normalizationIso]

/-- The two normalized factors compose to the original arrow. -/
lemma factorization_fac : D.factorizationI ≫ D.factorizationP = Arrow.leftToRight := by
  ext f
  simp only [NatTrans.comp_app, factorizationI, factorizationP, Arrow.leftToRight_app]
  exact (D.normalizedComonad.ε.app f).w.symm.trans (by
    rw [D.normalizedComonad_ε_app_left]
    simpa only [Functor.id_obj, normalizedComonad_obj_left] using Category.id_comp f.hom)

/-- Package the normalized factorization with its required left and right class memberships.

The membership arguments are deliberately explicit: source-connectedness and comonadicity do not
by themselves identify the roadmap's retract classes or prove the remaining AWFS laws. -/
def factorizationData {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    MorphismProperty.FunctorialFactorizationData L R where
  Z := D.factorizationZ
  i := D.factorizationI
  p := D.factorizationP
  fac := D.factorization_fac
  hi := hi
  hp := hp

@[simp] lemma factorizationData_Z {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).Z = D.factorizationZ := rfl

@[simp] lemma factorizationData_i {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).i = D.factorizationI := rfl

@[simp] lemma factorizationData_p {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).p = D.factorizationP := rfl

/-- The identity comonad is a concrete non-vacuity witness for source-connectedness. -/
def ofIdentity : ArrowSourceConnected (Comonad.id (Arrow C)) where
  idStr _ := 𝟙 _
  idStr_counit X := by
    -- In the identity comonad, the counit is an ordinary identity square.
    change (𝟙 (identityArrow X)) ≫ (𝟙 (identityArrow X)) = 𝟙 (identityArrow X)
    exact Category.id_comp _
  idStr_coassoc X := by
    -- The identity comonad maps the identity to itself, so this needs no associativity argument.
    change (𝟙 (identityArrow X)) ≫ (𝟙 (identityArrow X)) =
      (𝟙 (identityArrow X)) ≫ (𝟙 (identityArrow X))
    rfl
  idMap_h {X Y} f := by
    -- The identity comonad takes `(f,f)` to itself.
    change (𝟙 (identityArrow X)) ≫ identityMap f = identityMap f ≫ (𝟙 (identityArrow Y))
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  source_h a := by
    have hl : a.a.left = 𝟙 a.A.left := by
      have h := congrArg Arrow.Hom.left a.counit
      change a.a.left ≫ 𝟙 a.A.left = 𝟙 a.A.left at h
      exact (Category.comp_id a.a.left).symm.trans h
    have hr : a.a.right = 𝟙 a.A.right := by
      have h := congrArg Arrow.Hom.right a.counit
      change a.a.right ≫ 𝟙 a.A.right = 𝟙 a.A.right at h
      exact (Category.comp_id a.a.right).symm.trans h
    have ha : a.a = 𝟙 a.A := by
      apply Arrow.hom_ext
      · exact hl
      · exact hr
    rw [ha]
    change (𝟙 (identityArrow a.A.left)) ≫ sourceSquare a.A =
      sourceSquare a.A ≫ 𝟙 a.A
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The normalized factorization of the identity comonad, with unrestricted class membership. -/
def identityComonadFactorizationData :
    MorphismProperty.FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤ :=
  (ofIdentity (C := C)).factorizationData (fun _ ↦ by trivial) (fun _ ↦ by trivial)

end ArrowSourceConnected
end CategoryTheory.Comonad
