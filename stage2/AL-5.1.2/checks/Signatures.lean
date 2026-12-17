import TauCeti.CategoryTheory.Presentable.AlgebraEquifiers

open CategoryTheory

#print PointedEndofunctor.Algebra
#print PointedEndofunctor.Algebra.Hom
#print CopointedEndofunctor.Coalgebra
#print CopointedEndofunctor.Coalgebra.Hom

#check @PointedEndofunctor.Algebra.forget
#check @CopointedEndofunctor.Coalgebra.forget
#check @PointedEndofunctor.Algebra.unitEnd
#check @CopointedEndofunctor.Coalgebra.counitEnd
#check @Monad.algebraAssocLeft
#check @Monad.algebraAssocRight
#check @Comonad.coalgebraCoassocLeft
#check @Comonad.coalgebraCoassocRight
#check @PointedEndofunctor.Algebra.unitEquifierEquivalence
#check @CopointedEndofunctor.Coalgebra.counitEquifierEquivalence
#check @Monad.algebraEquifierEquivalence
#check @Comonad.coalgebraEquifierEquivalence
#check @PointedEndofunctor.Algebra.toUnitEquifier_comp_forget
#check @CopointedEndofunctor.Coalgebra.toCounitEquifier_comp_forget
#check @Monad.toAlgebraEquifier_comp_forget
#check @Comonad.toCoalgebraEquifier_comp_forget
#check @Monad.mem_algebraEquifier_iff
#check @Comonad.mem_coalgebraEquifier_iff

#print axioms PointedEndofunctor.Algebra.unitEquifierEquivalence
#print axioms CopointedEndofunctor.Coalgebra.counitEquifierEquivalence
#print axioms Monad.algebraEquifierEquivalence
#print axioms Comonad.coalgebraEquifierEquivalence
#print axioms PointedEndofunctor.Algebra.toUnitEquifier
#print axioms CopointedEndofunctor.Coalgebra.toCounitEquifier
#print axioms Monad.toAlgebraEquifier
#print axioms Comonad.toCoalgebraEquifier
#print axioms PointedEndofunctor.Algebra.unitEnd
#print axioms CopointedEndofunctor.Coalgebra.counitEnd
#print axioms Monad.algebraAssocLeft
#print axioms Monad.algebraAssocRight
#print axioms Comonad.coalgebraCoassocLeft
#print axioms Comonad.coalgebraCoassocRight
#print axioms PointedEndofunctor.Algebra.identity
#print axioms CopointedEndofunctor.Coalgebra.identity
