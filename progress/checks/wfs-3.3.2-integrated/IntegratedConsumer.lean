import TauCeti.CategoryTheory.MorphismProperty.ClovenLeftAccessible
import TauCeti.CategoryTheory.MorphismProperty.ClovenRightAccessible

namespace IntegratedClovenConsumer

open CategoryTheory Limits
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe w v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- Both cloven packages are available together from ordinary public imports. -/
theorem clovL_package (h : IsAccessibleWFS.{w} L R) :
    IsLocallyPresentable.{w} (ClovL h.functorialFactorizationData) ∧
      (ClovL.forget h.functorialFactorizationData).IsLeftAdjoint ∧
      (ClovL.forget h.functorialFactorizationData).IsIsofibration ∧
      ObjectProperty.ofObj (ClovL.forget h.functorialFactorizationData).obj =
        L.objectPropertyArrow := by
  let F := h.functorialFactorizationData
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let _ : IsWeakFactorizationSystem L R := h.isWeakFactorizationSystem
  let _ : F.Z.IsAccessible.{w} := h.functorialFactorizationData_Z_isAccessible
  exact ⟨inferInstance, inferInstance, inferInstance, ClovL.image_forget F⟩

theorem clovR_package (h : IsAccessibleWFS.{w} L R) :
    IsLocallyPresentable.{w} (ClovR h.functorialFactorizationData) ∧
      (ClovR.forget h.functorialFactorizationData).IsRightAdjoint ∧
      (ClovR.forget h.functorialFactorizationData).IsIsofibration ∧
      ObjectProperty.ofObj (ClovR.forget h.functorialFactorizationData).obj =
        R.objectPropertyArrow :=
  h.clovR_package

/-- The joint import exposes the two creation witnesses used by the adjunctions. -/
noncomputable def creates (h : IsAccessibleWFS.{w} L R) :
    CreatesColimitsOfSize.{w, w} (ClovL.forget h.functorialFactorizationData) ×
      CreatesLimitsOfSize.{w, w} (ClovR.forget h.functorialFactorizationData) := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  exact ⟨inferInstance, inferInstance⟩

#print axioms clovL_package
#print axioms clovR_package
#print axioms creates

end IntegratedClovenConsumer
