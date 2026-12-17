import Mathlib.CategoryTheory.Presentable.Type
open CategoryTheory
universe w
#check CategoryTheory.MorphismProperty.ofHoms
#check (fun (_ : PEmpty.{w + 1}) => (PUnit.unit : PUnit.{w + 1}))
#check ((fun (_ : PEmpty.{w + 1}) => (PUnit.unit : PUnit.{w + 1})) :
  PEmpty.{w + 1} → PUnit.{w + 1})
#check ((fun (_ : PEmpty.{w + 1}) => (PUnit.unit : PUnit.{w + 1})) :
  PEmpty.{w + 1} ⟶ PUnit.{w + 1})
#check MorphismProperty.ofHoms (X := fun _ : PUnit.{w + 1} => PEmpty.{w + 1})
  (Y := fun _ : PUnit.{w + 1} => PUnit.{w + 1})
  (fun _ : PUnit.{w + 1} => (fun (_ : PEmpty.{w + 1}) => (PUnit.unit : PUnit.{w + 1})))
#check CategoryTheory.typesHomEquiv
#check CategoryTheory.homEquiv
