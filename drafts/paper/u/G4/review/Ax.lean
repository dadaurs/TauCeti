import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.ExactType
import TauCeti.LinearAlgebra.ExteriorPower.Spanning
import TauCeti.RingTheory.Perfect.PointModule.ExteriorPower
import TauCeti.RingTheory.Filtration.Demazure.Principal
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
open TauCeti TauCeti.AffineGrassmannian
#print axioms HasExactType
#print axioms hasExactType_iff
#print axioms HasExactType.le_standard
#print axioms eq_of_hasExactType
#print axioms pow_smul_mem_of_mem_standard
#print axioms demazureGradedSection
#print axioms eval_demazureGradedSection
#print axioms hasExactType_iff_forall_span_eq_top
#print axioms exists_section_demazureGradedDet
#print axioms ProjectiveLattice.IsDemazureChain.pow_smul_mem
#print axioms ProjectiveLattice.IsDemazureChain.eq_of_nonempty_linearEquiv
#print axioms ProjectiveLattice.IsDemazureChain.nonempty_linearEquiv_iff
#print axioms Ideal.DemazureFiltration.N_eq_span_singleton_pow_smul_top
#print axioms exteriorPower.exists_ιMulti_comp_ne_zero_iff
#print axioms PointModule.sectionWedge
#print axioms PointModule.eval_sectionWedge
#check @HasExactType
#check @hasExactType_iff
#check @eq_of_hasExactType
#check @hasExactType_iff_forall_span_eq_top
#check @exists_section_demazureGradedDet
#check @ProjectiveLattice.IsDemazureChain.pow_smul_mem
#check @ProjectiveLattice.IsDemazureChain.eq_of_nonempty_linearEquiv
#check @ProjectiveLattice.IsDemazureChain.nonempty_linearEquiv_iff
#check @Ideal.DemazureFiltration.N_eq_span_singleton_pow_smul_top
#check @exteriorPower.exists_ιMulti_comp_ne_zero_iff
#check @PointModule.sectionWedge
#check @PointModule.eval_sectionWedge
