/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.LinearAlgebra.Determinant.BaseChange
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange.IotaMulti
import TauCeti.LinearAlgebra.PiTensorProduct.Dual

/-!
# Base change of the determinant line and the `I`-adic graded module

Let `A'` be a flat algebra over a commutative ring `A`, let `I` be an ideal of `A` and `J = I A'`.
For `M' ≃ A' ⊗[A] M` the `J`-adic graded module of `M'` is the base change along `A ⧸ I → A' ⧸ J` of
the `I`-adic graded module of `M` (`Ideal.adicGradedBaseChangeEquiv`). For `I` maximal and `J ≠ A'`
the same holds for the determinants (`Ideal.adicDetBaseChangeEquiv`).

If `I` and `J` are maximal, the comparison `Ideal.Filtration.detLineAdicEquiv` of the determinant
line of a filtration with the determinant of the adic graded module commutes with this base change
(`Ideal.Filtration.detLineAdicEquiv_baseChange`). The reason is that the base change of a family
adapted to `F` (`Ideal.Filtration.AdaptedFamily`) is adapted to the filtration of `M'`, as linearly
independent vectors stay so under extension of the residue field.

This applies to the map `W(K) → W(K')` of Witt vectors of an extension of perfect fields, for
`I = (p)`.

## Main definitions

* `Ideal.adicGradedBaseChangeEquiv`: base change of the `I`-adic graded module.
* `Ideal.adicDetBaseChangeEquiv`: base change of its determinant.

## Main results

* `Ideal.adicDetBaseChangeEquiv_one_tmul_injective`: the determinant of the `I`-adic graded module
  of `M` embeds into that of the `J`-adic graded module of `M'`.
* `Ideal.Filtration.detLineAdicEquiv_baseChange`: the comparison of the determinant line with the
  determinant of the adic graded module commutes with flat base change.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open Module TauCeti TensorProduct

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M')

namespace Ideal

include hJ in
omit [Algebra (A ⧸ I) (A' ⧸ J)] [IsScalarTower A (A ⧸ I) (A' ⧸ J)] in
/-- An isomorphism `A' ⊗[A] M ≃ M'` carries the base change of `I ^ m M` onto `J ^ m M'`, for
`J = I A'`. -/
theorem map_baseChange_stableFiltration_top_N (m : ℕ) :
    (((I.stableFiltration (⊤ : Submodule A M)).N m).baseChange A').map e.toLinearMap =
      (J.stableFiltration (⊤ : Submodule A' M')).N m := by
  simp [hJ, Submodule.baseChange_pow_smul_top]

variable [Module.Flat A A']

/-- **The adic graded module commutes with flat base change**: for `A'` flat over `A`, `J = I A'`
and `M' ≃ A' ⊗[A] M`, the `J`-adic graded module of `M'` is the base change along `A ⧸ I → A' ⧸ J`
of the `I`-adic graded module of `M`. -/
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

/-- The base change of the adic graded module sends `r ⊗ σ`, for the symbol `σ` of `x` in degree
`m`, to `r` times the symbol of `e (1 ⊗ x)`. -/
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
  -- The isomorphism in the middle acts degreewise.
  exact (DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)).trans
    (congrArg (DirectSum.lof (A' ⧸ J) ℕ _ m) (by simp))

section Det

variable [I.IsMaximal] [Nontrivial (A' ⧸ J)]

/-- **The determinant of the adic graded module commutes with flat base change**: for `A'` flat over
`A`, `I` maximal, `J = I A' ≠ A'` and `M' ≃ A' ⊗[A] M`, the determinant of the `J`-adic graded
module of `M'` is the base change along `A ⧸ I → A' ⧸ J` of that of the `I`-adic graded module of
`M`. -/
noncomputable def adicDetBaseChangeEquiv :
    (A' ⧸ J) ⊗[A ⧸ I] I.AdicDet M ≃ₗ[A' ⧸ J] J.AdicDet M' :=
  let := Ideal.Quotient.field I
  (adicGradedBaseChangeEquiv hJ e).detLineBaseChange

/-- In the exterior algebra, the base change of the determinant is given by the base change of the
exterior algebra and the map induced by `Ideal.adicGradedBaseChangeEquiv`. -/
@[simp]
theorem coe_adicDetBaseChangeEquiv_tmul (r : A' ⧸ J) (x : I.AdicDet M) :
    (adicDetBaseChangeEquiv hJ e (r ⊗ₜ x) : ExteriorAlgebra (A' ⧸ J) (J.AdicGraded M')) =
      ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap
        (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J) (r ⊗ₜ x)) := by
  let := Ideal.Quotient.field I
  rw [adicDetBaseChangeEquiv]
  have hx : x ∈ Submodule.span (A ⧸ I) (Set.range (exteriorPower.ιMulti (A ⧸ I) _)) :=
    (exteriorPower.ιMulti_span (A ⧸ I) _ _).ge Submodule.mem_top
  induction hx using Submodule.span_induction generalizing r with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti _ r rfl]
    simp [ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy => simp [tmul_add, hx, hy]
  | smul t x _ hx => rw [← smul_tmul, hx, Submodule.coe_smul, smul_tmul]

/-- For `I` maximal and `J = I A' ≠ A'`, the determinant of the `I`-adic graded module of `M` embeds
into that of the `J`-adic graded module of the flat base change `M'` of `M`. For `J = A'` the target
is zero, while the determinant of the `I`-adic graded module of `M` is a line. -/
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

/-- The base change of a family adapted to `F` is adapted to the filtration by the base changes of
the steps of `F`. -/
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

/-- The product of the symbols of the base change of an adapted family. -/
private theorem symbolProd_baseChange (Y : F.AdaptedFamily h) :
    (Y.baseChange hJ e hG).symbolProd =
      ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap
        (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J)
          (1 ⊗ₜ Y.symbolProd)) := by
  -- The right-hand side depends on the product of the symbols by a ring homomorphism `φ`.
  let φ : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M) →+*
      ExteriorAlgebra (A' ⧸ J) (J.AdicGraded M') :=
    ((ExteriorAlgebra.map (adicGradedBaseChangeEquiv hJ e).toLinearMap).toRingHom.comp
      (ExteriorAlgebra.baseChangeEquiv (A ⧸ I) (I.AdicGraded M) (A' ⧸ J)).toRingHom).comp
        Algebra.TensorProduct.includeRight.toRingHom
  have hφ (n : ℕ) (v : Fin n → I.AdicGraded M) : φ (ExteriorAlgebra.ιMulti (A ⧸ I) n v) =
      ExteriorAlgebra.ιMulti (A' ⧸ J) n fun i ↦ adicGradedBaseChangeEquiv hJ e (1 ⊗ₜ v i) := by
    simp [φ, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
  -- This is the statement, by definition of `φ`.
  change _ = φ Y.symbolProd
  simp only [symbolProd_def, map_list_prod, List.map_ofFn, Function.comp_def, hφ,
    adicGradedBaseChangeEquiv_tmul_adicSymbol, one_smul]
  -- The members of the base change are the `e (1 ⊗ y)`, by definition.
  rfl

variable [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces]

/-- The exterior products of the classes for the base change of an adapted family. -/
private theorem tprod_wedge_baseChange (Y : F.AdaptedFamily h) :
    PiTensorProduct.tprod (A' ⧸ J) (Y.baseChange hJ e hG).wedge =
      detLineBaseChangeEquiv e hG (fun i _ ↦
        Module.Flat.lTensor_preserves_injective_linearMap _ (F.N i).injective_subtype)
        (1 ⊗ₜ PiTensorProduct.tprod (A ⧸ I) Y.wedge) := by
  rw [detLineBaseChangeEquiv_tmul_tprod, one_smul]
  refine congrArg _ (funext fun a ↦ Subtype.ext ?_)
  rw [detSubquotientBaseChangeEquiv_apply, LinearEquiv.coe_projectiveDeterminantCongr_apply,
    coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_wedge, coe_wedge,
    ExteriorAlgebra.baseChangeEquiv_tmul_ιMulti, one_smul, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, LinearEquiv.coe_toLinearMap, reducedSubquotientBaseChangeEquiv_tmul]
  -- The members of the base change are the `e (1 ⊗ y)`, by definition.
  rfl

end AdaptedFamily

variable [I.IsMaximal] [J.IsMaximal]
  [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces]

/-- **Flat base change.** Let `A'` be flat over `A`, let `I` and `J = I A'` be maximal, and let the
first `h` steps of the filtration `G` of `M' ≃ A' ⊗[A] M` be the base changes of those of `F`. The
comparison of the determinant line with the determinant of the adic graded module for `G` is the
base change of that for `F`. -/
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
