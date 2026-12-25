import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Sigma
import TauCeti.LinearAlgebra.ExteriorAlgebra.WedgeKer
import TauCeti.LinearAlgebra.Matrix.Determinant.WeightTriangular
open Ideal Ideal.Filtration TauCeti TensorProduct
variable {A : Type*} [CommRing A] (I : Ideal A) {M M' M'' : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M'] [AddCommGroup M''] [Module A M'']
example : I.adicGradedCongr (.refl A M) = .refl _ _ := by simp
example : I.adicDetCongr (.refl A M) = .refl _ _ := by simp
example (e : M ≃ₗ[A] M') (f : M' ≃ₗ[A] M'') : I.adicDetCongr (e ≪≫ₗ f) = I.adicDetCongr e ≪≫ₗ I.adicDetCongr f := by simp
example (e : M ≃ₗ[A] M') (f : M' ≃ₗ[A] M'') : I.adicGradedCongr (e ≪≫ₗ f) = I.adicGradedCongr e ≪≫ₗ I.adicGradedCongr f := by simp
example (e : M ≃ₗ[A] M') : (I.adicDetCongr e).symm = I.adicDetCongr e.symm := by simp
example (e : M ≃ₗ[A] M') (x) : I.adicDetCongr e.symm (I.adicDetCongr e x) = x := by simp
example (e : M ≃ₗ[A] M') (x) : (I.adicDetCongr e).symm (I.adicDetCongr e x) = x := by simp
example (e : M ≃ₗ[A] M') (x) : I.adicGradedCongr e.symm (I.adicGradedCongr e x) = x := by simp
#check @nonempty_adaptedFamily
#check @Matrix.sum_le_sum_of_det_ne_zero
#check @Matrix.det_eq_det_ite_of_sum_eq
#check @Ideal.Filtration.detLineAdicEquiv
#check @Ideal.Filtration.coe_detLineAdicEquiv_tprod
#check @Ideal.Filtration.wedge_ne_zero
#check @Ideal.Filtration.AdaptedFamily.wedge_ne_zero
#check @Ideal.Filtration.AdaptedFamily.wedge
#check @Ideal.Filtration.AdaptedFamily.adicSymbolSpan_le
#check @Ideal.Filtration.AdaptedFamily.symbolBasis
#check @Ideal.Filtration.AdaptedFamily.map
#check @Ideal.Filtration.detLine_linearMap_ext
