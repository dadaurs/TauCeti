import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
open Ideal
variable {A : Type*} [CommRing A] (I : Ideal A) {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
example : I.adicGradedCongr (.refl A M) = .refl _ _ := by simp
example (e : M ≃ₗ[A] M') : (I.adicGradedCongr e).symm = I.adicGradedCongr e.symm := by simp
example : I.adicDetCongr (.refl A M) = .refl _ _ := by simp
example (e : M ≃ₗ[A] M') : (I.adicDetCongr e).symm = I.adicDetCongr e.symm := by simp
example {M'' : Type*} [AddCommGroup M''] [Module A M''] (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'') :
    I.adicDetCongr e ≪≫ₗ I.adicDetCongr e' = I.adicDetCongr (e ≪≫ₗ e') := by simp
#check @Filtration.nonempty_adaptedFamily
#print axioms Filtration.nonempty_adaptedFamily
#print axioms Filtration.coe_detLineAdicEquiv_tprod
#print axioms Filtration.detLineAdicEquiv_detLineRefineOfEqZero
#print axioms Filtration.detLineAdicEquiv_detLineCongr
#print axioms DemazureFiltration.detLineAdicEquiv
#print axioms Ideal.adicGradedCongr_trans
#print axioms Matrix.det_eq_det_ite_of_sum_eq
#lint in TauCeti
