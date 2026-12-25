import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
open Ideal Ideal.Filtration TauCeti TensorProduct
variable {A : Type*} [CommRing A] (I : Ideal A) {M M' : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M']
example (e : M ≃ₗ[A] M') (x) : e.detLineCongr.symm (e.detLineCongr x) = x := by simp
example {F : I.Filtration M} {G : I.Filtration M'} [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ} (e : M ≃ₗ[A] M') (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) (x) : (detLineCongr e hG).symm (detLineCongr e hG x) = x := by simp
-- DemazureFiltration special case
example [I.IsMaximal] {ι : Type*} [Fintype ι] {μ : ι → ℕ} (F : I.DemazureFiltration μ M) : F.detLineAdicEquiv = F.toFiltration.detLineAdicEquiv F.N_zero F.N_sup_eq_bot := rfl
-- instance check
example [I.IsMaximal] {ι : Type*} [Fintype ι] {μ : ι → ℕ} (F : I.DemazureFiltration μ M) : F.toFiltration.HasFiniteProjectiveGradedPieces := inferInstance
-- zero steps
example [I.IsMaximal] (F : I.Filtration M) [F.HasFiniteProjectiveGradedPieces] (h₀ : F.N 0 = ⊤) (hh : F.N 0 = ⊥) (Y : F.AdaptedFamily 0) :
  (F.detLineAdicEquiv h₀ hh (PiTensorProduct.tprod _ Y.wedge) : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) = 1 := by
  rw [coe_detLineAdicEquiv_tprod_wedge, AdaptedFamily.symbolProd_def]; simp
