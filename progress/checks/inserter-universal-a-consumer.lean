import TauCeti.CategoryTheory.Inserter.UniversalProperty

namespace CategoryTheory.Inserter

open CategoryTheory

variable {X K L : Type*} [Category* X] [Category* K] [Category* L]

/-- Public-consumer construction using only the inverse of the universal-property equivalence. -/
def consumerLift (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    X ⥤ Inserter F G :=
  (functorEquiv F G).symm ⟨H, η⟩

/-- The inverse equivalence gives the canonical lift. -/
theorem consumerLift_eq_lift (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    consumerLift F G H η = lift F G H η :=
  rfl

/-- The extracted functor is composition with the canonical projection. -/
theorem consumer_extract_proj (F G : K ⥤ L) (J : X ⥤ Inserter F G) :
    (functorEquiv F G J).1 = J ⋙ proj F G :=
  rfl

/-- The extracted transformation has the canonical inserter structure maps as components. -/
theorem consumer_extract_τ (F G : K ⥤ L) (J : X ⥤ Inserter F G) (x : X) :
    (functorEquiv F G J).2.app x = (τ F G).app (J.obj x) :=
  rfl

/-- Reconstructing arbitrary universal data and extracting it is the identity. -/
theorem consumer_right_inv (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    functorEquiv F G ((functorEquiv F G).symm ⟨H, η⟩) = ⟨H, η⟩ :=
  (functorEquiv F G).right_inv ⟨H, η⟩

/-- Extracting and reconstructing an arbitrary functor is the identity. -/
theorem consumer_left_inv (F G : K ⥤ L) (J : X ⥤ Inserter F G) :
    (functorEquiv F G).symm (functorEquiv F G J) = J :=
  (functorEquiv F G).left_inv J

/-- A nontrivial map of the lifted functor, for an arbitrary map of the source category. -/
def consumerMap (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G)
    {x y : X} (f : x ⟶ y) :
    (consumerLift F G H η).obj x ⟶ (consumerLift F G H η).obj y :=
  (consumerLift F G H η).map f

/-- The lifted map has the required underlying morphism. -/
theorem consumerMap_hom (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G)
    {x y : X} (f : x ⟶ y) :
    (consumerMap F G H η f).hom = H.map f :=
  rfl

/-- The lifted map satisfies the original naturality equation as an inserter morphism. -/
theorem consumerMap_comm (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G)
    {x y : X} (f : x ⟶ y) :
    F.map (H.map f) ≫ η.app y = η.app x ≫ G.map (H.map f) :=
  (consumerMap F G H η f).comm

#print axioms CategoryTheory.Inserter.functorEquiv
#print axioms CategoryTheory.Inserter.consumer_right_inv
#print axioms CategoryTheory.Inserter.consumer_left_inv
#print axioms CategoryTheory.Inserter.consumerMap_comm

end CategoryTheory.Inserter
