import TauCeti.CategoryTheory.Presentable.Equifier

public section

namespace CategoryTheory

universe v v' u u' t

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]

example {F G : K ⥤ L} (φ ψ : F ⟶ G) {X : K}
    (h : φ.app X = ψ.app X) : equifier φ ψ X :=
  mem_equifier φ ψ h

example {F G : K ⥤ L} {φ ψ : F ⟶ G} {X : K}
    (h : equifier φ ψ X) : φ.app X = ψ.app X :=
  eq_of_mem_equifier h

example {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) {X : K} (h : ∀ i, (φ i).app X = (ψ i).app X) :
    jointEquifier φ ψ X :=
  mem_jointEquifier φ ψ h

example {ι : Type t} {F G : ι → K ⥤ L}
    {φ ψ : ∀ i, F i ⟶ G i} {X : K} (h : jointEquifier φ ψ X) (i : ι) :
    (φ i).app X = (ψ i).app X :=
  app_eq_of_mem_jointEquifier h i

example (X : K) :
    (equifier (F := 𝟭 K) (G := 𝟭 K) (𝟙 (𝟭 K)) (𝟙 (𝟭 K))).FullSubcategory :=
  ⟨X, mem_equifier _ _ rfl⟩

example {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    jointEquifier (F := fun _ : Unit ↦ F) (G := fun _ : Unit ↦ G)
      (fun _ ↦ φ) (fun _ ↦ ψ) = equifier φ ψ :=
  jointEquifier_unit φ ψ

end CategoryTheory
