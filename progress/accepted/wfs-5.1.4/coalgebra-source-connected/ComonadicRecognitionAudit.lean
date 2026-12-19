/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicRecognitionConsumer

/- Axiom reports for the scoped, compiled coalgebra support results. -/

namespace CategoryTheory.Comonad.Coalgebra

#print axioms ofCarrierIso
#print axioms isoOfCarrierIso
#print axioms mapOfCarrierIso
#print axioms mapOfCarrierIso_f

end CategoryTheory.Comonad.Coalgebra

namespace CategoryTheory.Comonad.RawSourceCells

#print axioms normalizedIdentityMap_f
#print axioms normalizedSource_f

end CategoryTheory.Comonad.RawSourceCells

namespace CategoryTheory.Comonad

#print axioms normalizedSourceViaInverse
#print axioms normalizedSourceViaInverse_f
#print axioms sourceConnectedData

end CategoryTheory.Comonad

namespace CategoryTheory.Comonad.ArrowSourceConnected

#print axioms factorizationMap
#print axioms factorizationCopoint
#print axioms factorizationComonad
#print axioms factorizationComonad_δ
#print axioms factorizationComonad_counit_left
#print axioms identitySourceComonad

end CategoryTheory.Comonad.ArrowSourceConnected

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
namespace ComonadicPresentation

#print axioms rawSourceCells
#print axioms sourceConnectedData
#print axioms normalizedComonadIso
#print axioms normalizedComonad_counit_left
#print axioms topSourceFactorizationData
#print axioms topSourceComonad
#print axioms originalComonadIsoNormalized
#print axioms topSourceComonad_δ

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
