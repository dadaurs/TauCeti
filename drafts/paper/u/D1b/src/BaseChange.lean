module

public import TauCeti.LinearAlgebra.Determinant.BaseChange
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
public import TauCeti.RingTheory.Filtration.DeterminantLine.BaseChange

import TauCeti.LinearAlgebra.PiTensorProduct.Dual

public section

open Module TauCeti TensorProduct

private theorem map_baseChangeEquiv_one_tmul_ιMulti {R S V U : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module S U] (f : S ⊗[R] V →ₗ[S] U)
    {n : ℕ} (v : Fin n → V) :
    ExteriorAlgebra.map f (ExteriorAlgebra.baseChangeEquiv R V S
        (1 ⊗ₜ ExteriorAlgebra.ιMulti R n v)) =
      ExteriorAlgebra.ιMulti S n fun i ↦ f (1 ⊗ₜ v i) := by
  have := ExteriorAlgebra.baseChangeEquiv_symm_ιMulti_tmul R V S (fun _ ↦ 1) v
  rw [Finset.prod_const_one, AlgEquiv.symm_apply_eq] at this
  rw [← this, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M')

namespace Ideal

include hJ in
omit [Algebra (A ⧸ I) (A' ⧸ J)] [IsScalarTower A (A ⧸ I) (A' ⧸ J)] in
theorem map_baseChange_stableFiltration_top_N (m : ℕ) :
    (((I.stableFiltration (⊤ : Submodule A M)).N m).baseChange A').map e.toLinearMap =
      (J.stableFiltration (⊤ : Submodule A' M')).N m := by
  simp [hJ, Submodule.baseChange_pow_smul_top]

variable [Module.Flat A A']

noncomputable def adicGradedBaseChangeEquiv :
    (A' ⧸ J) ⊗[A ⧸ I] I.AdicGraded M ≃ₗ[A' ⧸ J] J.AdicGraded M' :=
  AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A' ⧸ J) (A' ⧸ J) _ ≪≫ₗ
    TensorProduct.directSumRight A (A' ⧸ J) (A' ⧸ J) _ ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun m ↦
      (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A' ⧸ J) (A' ⧸ J) _).symm ≪≫ₗ
        Filtration.reducedSubquotientBaseChangeEquiv e
          (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
          (map_baseChange_stableFiltration_top_N hJ e m)
          (map_baseChange_stableFiltration_top_N hJ e (m + 1))) ≪≫ₗ
    (TensorProduct.directSumRight A' (A' ⧸ J) (A' ⧸ J) _).symm

@[simp]
theorem adicGradedBaseChangeEquiv_tmul_adicSymbol (r : A' ⧸ J) (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    adicGradedBaseChangeEquiv hJ e (r ⊗ₜ I.adicSymbol m x) =
      r • J.adicSymbol m ⟨e (1 ⊗ₜ x), (map_baseChange_stableFiltration_top_N hJ e m).le <|
        Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem 1 x.property)⟩ := by
  rw [adicSymbol_apply, Filtration.AssociatedGraded.mk_apply, ← DirectSum.lof_eq_of A]
  simp only [adicGradedBaseChangeEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul, directSumRight_tmul_lof]
  rw [adicSymbol_apply, smul_tmul', smul_eq_mul, mul_one,
    Filtration.AssociatedGraded.mk_apply, ← DirectSum.lof_eq_of A', LinearEquiv.symm_apply_eq,
    directSumRight_tmul_lof]
  exact (DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)).trans
    (congrArg (DirectSum.lof (A' ⧸ J) ℕ _ m) (by simp))

section Det

variable [I.IsMaximal] [J.IsMaximal]

noncomputable def adicDetBaseChangeEquiv :
    (A' ⧸ J) ⊗[A ⧸ I] I.AdicDet M ≃ₗ[A' ⧸ J] J.AdicDet M' :=
  let := Ideal.Quotient.field I
  detLineBaseChangeEquiv (A' ⧸ J) (I.AdicGraded M) ≪≫ₗ
    (adicGradedBaseChangeEquiv hJ e).detLineCongr

theorem coe_adicDetBaseChangeEquiv_tmul (r : A' ⧸ J) (x : I.AdicDet M) :
    (adicDetBaseChangeEquiv hJ e (r ⊗ₜ x) : ExteriorAlgebra (A' ⧸ J) (J.AdicGraded M')) =
      ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap
        (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J) (r ⊗ₜ x)) := by
  let := Ideal.Quotient.field I
  simp [adicDetBaseChangeEquiv]

theorem adicDetBaseChangeEquiv_one_tmul_injective :
    Function.Injective fun x : I.AdicDet M ↦
      adicDetBaseChangeEquiv hJ e ((1 : A' ⧸ J) ⊗ₜ x) := by
  let := Ideal.Quotient.field I
  exact (adicDetBaseChangeEquiv hJ e).injective.comp
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A ⧸ I) (B := A' ⧸ J) _)

end Det

namespace Filtration

variable {F : I.Filtration M} {G : J.Filtration M'} {h : ℕ}
  (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)

namespace AdaptedFamily

variable [I.IsMaximal] [J.IsMaximal]

@[simps]
private noncomputable def baseChange (Y : F.AdaptedFamily h) : G.AdaptedFamily h where
  rank := Y.rank
  elt a j := ⟨e (1 ⊗ₜ (Y.elt a j : M)), (hG a a.isLt.le).le <| Submodule.mem_map_of_mem <|
    Submodule.tmul_mem_baseChange_of_mem 1 (Y.elt a j).property⟩
  deg := Y.deg
  finrank_eq a := by
    let := Ideal.Quotient.field I
    rw [← (reducedSubquotientBaseChangeEquiv e
      (Module.Flat.lTensor_preserves_injective_linearMap _ (F.N a).injective_subtype)
      (hG a a.isLt.le) (hG (a + 1) a.isLt)).finrank_eq, finrank_baseChange, Y.finrank_eq]
  mem_adic a j := (map_baseChange_stableFiltration_top_N hJ e _).le <|
    Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem 1 (Y.mem_adic a j))
  linearIndependent_symbol := by
    let := Ideal.Quotient.field I
    simpa [Function.comp_def] using
      (Module.Flat.linearIndependent_one_tmul (S := A' ⧸ J) Y.linearIndependent_symbol).map'
        (adicGradedBaseChangeEquiv hJ e).toLinearMap (adicGradedBaseChangeEquiv hJ e).ker

private theorem symbolProd_baseChange (Y : F.AdaptedFamily h) :
    (Y.baseChange hJ e hG).symbolProd =
      ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap
        (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J)
          (1 ⊗ₜ Y.symbolProd)) := by
  let φ : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M) →+*
      ExteriorAlgebra (A' ⧸ J) (J.AdicGraded M') :=
    ((ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap).toRingHom.comp
      (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J)).toRingHom).comp
        Algebra.TensorProduct.includeRight.toRingHom
  have hφ (n : ℕ) (v : Fin n → I.AdicGraded M) : φ (ExteriorAlgebra.ιMulti (A ⧸ I) n v) =
      ExteriorAlgebra.ιMulti (A' ⧸ J) n fun i ↦ adicGradedBaseChangeEquiv hJ e (1 ⊗ₜ v i) :=
    map_baseChangeEquiv_one_tmul_ιMulti _ v
  change _ = φ Y.symbolProd
  simp only [symbolProd_def, map_list_prod, List.map_ofFn, Function.comp_def, hφ, adicGradedBaseChangeEquiv_tmul_adicSymbol, one_smul]
  rfl

variable [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces]

private theorem tprod_wedge_baseChange (Y : F.AdaptedFamily h) :
    PiTensorProduct.tprod (A' ⧸ J) (Y.baseChange hJ e hG).wedge =
      detLineBaseChangeEquiv e hG (fun i _ ↦
        Module.Flat.lTensor_preserves_injective_linearMap _ (F.N i).injective_subtype)
        (1 ⊗ₜ PiTensorProduct.tprod (A ⧸ I) Y.wedge) := by
  rw [detLineBaseChangeEquiv_tmul_tprod, one_smul]
  refine congrArg _ (funext fun a ↦ Subtype.ext ?_)
  rw [detSubquotientBaseChangeEquiv_apply, LinearEquiv.coe_projectiveDeterminantCongr_apply]
  rw [coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_wedge, coe_wedge,
    map_baseChangeEquiv_one_tmul_ιMulti]
  simp only [LinearEquiv.coe_toLinearMap, reducedSubquotientBaseChangeEquiv_tmul]
  rfl

end AdaptedFamily

variable [I.IsMaximal] [J.IsMaximal]
  [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces]

theorem detLineAdicEquiv_baseChange (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (x : F.detLine h) :
    G.detLineAdicEquiv (h := h) (by simp [← hG 0 h.zero_le, hF₀])
        (by simp [← hG h le_rfl, hFh])
        (detLineBaseChangeEquiv e hG (fun i _ ↦
          Module.Flat.lTensor_preserves_injective_linearMap _ (F.N i).injective_subtype)
          (1 ⊗ₜ x)) =
      adicDetBaseChangeEquiv hJ e (1 ⊗ₜ F.detLineAdicEquiv hF₀ hFh x) := by
  let := Ideal.Quotient.field I
  obtain ⟨Y⟩ := nonempty_adaptedFamily (h := h) hF₀
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (Invertible.finrank_eq_one (A ⧸ I) (F.detLine h))
    (PiTensorProduct.tprod_ne_zero (R := A ⧸ I) (Y.wedge_ne_zero hFh)) x
  simp only [map_smul, tmul_smul, ← algebraMap_smul (A' ⧸ J) t]
  refine congrArg _ (Subtype.ext ?_)
  rw [← Y.tprod_wedge_baseChange hJ e hG, coe_detLineAdicEquiv_tprod_wedge,
    coe_adicDetBaseChangeEquiv_tmul, coe_detLineAdicEquiv_tprod_wedge, Y.symbolProd_baseChange]

end Filtration

end Ideal
