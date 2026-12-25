import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Quotient
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.BaseChange
#print axioms Ideal.Filtration.detLineAdicEquiv_detLineSuccEquiv_eq
#print axioms Ideal.Filtration.detLineAdicEquiv_baseChange
#print axioms Ideal.adicDetBaseChangeEquiv_one_tmul_injective
#print axioms Ideal.ker_adicGradedMap_mkQ
#print axioms Ideal.Filtration.HasFiniteProjectiveGradedPieces.quotient
#print axioms Ideal.Filtration.detLineQuotientEquiv_tprod
#print axioms Ideal.ker_adicGradedMap
#print axioms Ideal.coe_adicDetBaseChangeEquiv_tmul
open TensorProduct TauCeti
/-- interface form of detLineQuotientEquiv_tprod -/
example {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
    (F : I.Filtration M) [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M}
    (hP : F.N h = P) [(F.quotient P).HasFiniteProjectiveGradedPieces]
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (y : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) ((F.quotient P).ReducedSubquotient a (a + 1)))
    (hxy : ∀ a : Fin h,
      (y a : ExteriorAlgebra (A ⧸ I) ((F.quotient P).ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.map (F.reducedSubquotientQuotientEquiv a
        (hP.ge.trans (F.antitone a.isLt))).toLinearMap
        (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1)))) :
    Ideal.Filtration.detLineQuotientEquiv hP.ge (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) y := by
  rw [Ideal.Filtration.detLineQuotientEquiv_tprod]
  exact congrArg _ (funext fun a ↦ Subtype.ext (by simp [hxy a]))
