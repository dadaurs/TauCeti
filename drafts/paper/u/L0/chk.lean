import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
import Mathlib.Tactic.Linter
open TauCeti AffineGrassmannian
#print axioms mem_wittTypeSubfunctor_of_isVCover
#print axioms wittTypeSubfunctor_lowerTypes
#print axioms mem_wittTypeSubfunctor_singleton_iff
#print axioms finite_lowerTypes
#print axioms Majorizes.eq_of_antitone
#print axioms mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE
#check @mem_wittTypeSubfunctor_of_isVCover
#check @finite_lowerTypes
#check @mem_lowerTypes
#check @wittTypeSubfunctor_mono
#check @hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq
#check @perfectSchubertFunctor
#check @majorizes_iff_forall_sum_min_le
