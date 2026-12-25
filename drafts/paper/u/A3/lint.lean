import Mathlib.Tactic.Linter
import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
import TauCeti.RingTheory.Grassmannian.ProductRing
import TauCeti.Algebra.Module.PseudoCoherent.IsogenyCokernel.Detection
import TauCeti.RingTheory.Filtration.BaseChange.Detection
import Batteries.Tactic.Lint
#lint in TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
#lint in TauCeti.RingTheory.Filtration.Demazure.ValuationRing
#lint in TauCeti.RingTheory.Filtration.BaseChange.Detection
#lint in TauCeti.RingTheory.Grassmannian.ProductRing
#lint in TauCeti.Algebra.Module.PseudoCoherent.IsogenyCokernel.Detection
#print axioms TauCeti.WittVector.existsUnique_demazureFiltration_pi_valuationRing
#print axioms TauCeti.WittVector.mem_demazureFiltration_N_iff_forall_fractionRing
#check @TauCeti.WittVector.mem_demazureFiltration_N_iff_of_injective
#check @TauCeti.WittVector.mem_span_p_of_forall_mem_map
