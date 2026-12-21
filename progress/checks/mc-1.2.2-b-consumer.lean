module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivabilityStructureBifibrant

public section

open CategoryTheory
open HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example : (BifibrantObject.ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure :=
  inferInstance

example : (BifibrantObject.ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure :=
  inferInstance

example : (BifibrantObject.ιCofibrantObjectLocalizerMorphism C).HasRightResolutions :=
  inferInstance

example : (BifibrantObject.ιFibrantObjectLocalizerMorphism C).HasLeftResolutions :=
  inferInstance

