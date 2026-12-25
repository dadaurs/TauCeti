import Batteries.Linter
import Mathlib.Tactic.Linter
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Effective
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Invariants
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Cocycle
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Reduction
import TauCeti.CategoryTheory.Sites.Descent.MapCompIso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.OfNatIso
import TauCeti.AlgebraicGeometry.Sites.VTopology.PerfectAffine
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.WittVector.PadicLift
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.WittVector.Affine
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Tilde
import TauCeti.RingTheory.RingHom.VCover.Ideal
import TauCeti.RingTheory.AdicCompletion.SpanSingleton
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Basic
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Effective
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Invariants
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Cocycle
#lint in TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Reduction
#lint in TauCeti.CategoryTheory.Sites.Descent.MapCompIso
#lint in TauCeti.CategoryTheory.Bicategory.NaturalTransformation.OfNatIso
#lint in TauCeti.AlgebraicGeometry.Sites.VTopology.PerfectAffine
#lint in TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
#lint in TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.WittVector.PadicLift
#lint in TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.WittVector.Affine
#lint in TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Tilde
#lint in TauCeti.RingTheory.RingHom.VCover.Ideal
#lint in TauCeti.RingTheory.AdicCompletion.SpanSingleton
#print axioms TauCeti.PerfAlg.isEquivalence_toDescentData_wittPresheaf
#print axioms TauCeti.PerfAlg.isEquivalence_toDescentData_truncatedWittPresheaf
#print axioms TauCeti.PerfAlg.isEquivalence_toDescentData_structurePresheaf
#print axioms TauCeti.PerfAlg.isStack_wittPresheaf
#print axioms TauCeti.PerfAlg.isStack_truncatedWittPresheaf
#print axioms TauCeti.PerfAlg.isStackFor_singleton_wittPresheaf
#print axioms TauCeti.PerfAlg.isStackFor_singleton_truncatedWittPresheaf
