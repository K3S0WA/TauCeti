module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivabilityStructureBifibrant

public section

open CategoryTheory

namespace HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example : (BifibrantObject.ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure :=
  inferInstance

example : (BifibrantObject.ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure :=
  inferInstance

example (X : CofibrantObject C) : IsConnected
    ((BifibrantObject.ιCofibrantObjectLocalizerMorphism C).RightResolution X) :=
  inferInstance

example : (BifibrantObject.ιCofibrantObjectLocalizerMorphism C).arrow.HasRightResolutions :=
  inferInstance

example (X : FibrantObject C) : IsConnected
    ((BifibrantObject.ιFibrantObjectLocalizerMorphism C).LeftResolution X) :=
  inferInstance

example : (BifibrantObject.ιFibrantObjectLocalizerMorphism C).arrow.HasLeftResolutions :=
  inferInstance

example : (BifibrantObject.ιCofibrantObjectLocalizerMorphism C).IsLocalizedEquivalence :=
  inferInstance

example : (BifibrantObject.ιFibrantObjectLocalizerMorphism C).IsLocalizedEquivalence :=
  inferInstance

end HomotopicalAlgebra
