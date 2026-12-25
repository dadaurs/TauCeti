import Mathlib.Tactic.Linter
import Batteries.Linter
import TauCeti.Algebra.Module.ProjectiveLattice.Rank
import TauCeti.Algebra.Module.ProjectiveLattice.Reduction
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
import TauCeti.RingTheory.Perfect.PointModule.Quotient
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
#lint in TauCeti.Algebra.Module.ProjectiveLattice.Rank
#lint in TauCeti.Algebra.Module.ProjectiveLattice.Reduction
#lint in TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
#lint in TauCeti.RingTheory.Perfect.PointModule.Quotient
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
open TauCeti AffineGrassmannian
#print axioms isVectorBundle_demazureGraded
#print axioms restrict_demazureGradedLatticeMk
#print axioms demazureGradedLatticeMk_eq_zero_iff
#print axioms demazureGradedLatticeMk_surjective
#print axioms toSubmodule_modificationEquiv_eq_span
#print axioms isVectorBundle_latticeReduction
#print axioms latticeReductionMk_eq_zero_iff
#print axioms coe_mem_modificationEquiv_symm_apply_iff
#print axioms demazureGradedDet
#print axioms PointModule.IsCartesian.isVectorBundle_of_surjective
#print axioms PresheafOfModules.Submodule.mkQ_desc
#print axioms PresheafOfModules.Submodule.ι_mkQ
