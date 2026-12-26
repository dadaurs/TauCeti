/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ExactType
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Extension
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Vanishing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Ample
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.RingTheory.Perfect.PointModule.CommonPower
import TauCeti.RingTheory.Perfect.PointModule.PullbackEquivalence
import TauCeti.RingTheory.Perfect.PointModule.Separation

/-!
# Sections of powers of the determinant line separate lattices

Let `Gr_S` be the union of the Schubert bounds `Gr_{≤ν}`, `ν ∈ S`, in the Witt vector affine
Grassmannian, and let `μ` be a further type such that `S` bounds the types strictly below `μ`. If
`Gr_S` is the perfection of a projective scheme on which the determinant line is ample, then the
sections over `Gr_{S ∪ {μ}}` of the positive powers of the determinant line have no common zero
among the points over nonzero perfect rings (`TauCeti.AffineGrassmannian.exists_section_ne_zero`),
and they separate any two different points over a perfect ring
(`TauCeti.AffineGrassmannian.exists_sections_separating`). The power depends on the points. For
finite `S` these are the two properties which are needed to map `Gr_{S ∪ {μ}}` injectively to a
projective space, and so to show that it is the perfection of a projective scheme.

Both statements reduce to points over perfect fields, since a nonzero perfect ring has a map to such
a field, and since such maps detect the equality of lattices. A point of `Gr_{S ∪ {μ}}` over a
perfect field lies in `Gr_S` or has exact type `μ`. On `Gr_S` there are enough sections since the
determinant line is ample, and they extend to `Gr_{S ∪ {μ}}`. For points of exact type `μ` there are
enough sections which come from the Demazure resolution of `Gr_{≤μ}`. Among them is a section which
vanishes on `Gr_S` but not at a given point of exact type `μ`. It separates this point from the
points of `Gr_S`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ} {K : PerfAlg.{u} p}

/-! ### Points of `Gr_S` -/

/-- An ample model of `Gr_S`, in terms of all powers of the determinant line: `Gr_S` is the functor
of points of a scheme `Y`, with an ample line bundle `L` whose powers correspond to those of the
determinant line. -/
private theorem HasAmpleModel.exists_iso_tensorPow (hmod : HasAmpleModel.{u} p n S) :
    ∃ (Y : Scheme.{u}) (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p Y)
      (L : InvertibleSheaf Y), (LineBundleClass.mk L).IsAmple ∧
        ∀ m, Nonempty ((PointModule.pullback e.hom).obj
          ((pointModuleFunctor p Y).obj (tensorPow L.obj m)) ≅ schubertDetPow p n S m) := by
  obtain ⟨X, _, _, hX, e, L, hL, h⟩ := hasAmpleModel_iff.mp hmod
  have := L.isQuasicoherent_obj
  refine ⟨_, e, L, hL, fun m ↦ ?_⟩
  have h' := nonempty_pointModuleFunctor_tensorPow_iso (ψ := e.inv ≫ wittTypeι p n S)
    (PointModule.nonempty_iso_pullback_inv e h) m
  exact (PointModule.nonempty_iso_pullback_inv e.symm (h'.map Iso.symm)).map Iso.symm

/-- If `Gr_S` has an ample model, then at every point of `Gr_S` over a nonzero ring some section of
a positive power of the determinant line does not vanish. -/
private theorem HasAmpleModel.exists_section_ne_zero (hmod : HasAmpleModel.{u} p n S)
    [Nontrivial K.obj] (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n S m).sections, PointModule.eval s Λ ≠ 0 := by
  obtain ⟨Y, e, L, hL, h⟩ := hmod.exists_iso_tensorPow
  obtain ⟨m, hm, s, hs⟩ := hL.exists_pointModule_eval_ne_zero (e.hom.app K Λ)
  obtain ⟨φ⟩ := h m
  refine ⟨m, hm, PointModule.mapSection φ.hom (PointModule.pullbackSection e.hom s), ?_⟩
  rw [PointModule.eval_mapSection, PointModule.eval_pullbackSection]
  exact (map_ne_zero_iff _ (PointModule.appEquiv φ Λ).injective).mpr hs

/-- If `Gr_S` has an ample model, then two different points of `Gr_S` are separated by sections of a
positive power of the determinant line. -/
private theorem HasAmpleModel.exists_sections_separating (hmod : HasAmpleModel.{u} p n S)
    {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K} (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n S m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  obtain ⟨Y, e, L, hL, h⟩ := hmod.exists_iso_tensorPow
  obtain ⟨m, hm, s, t, hst⟩ := hL.exists_pointModule_eval_tmul_ne
    ((e.app K).toEquiv.injective.ne hne)
  obtain ⟨φ⟩ := h m
  refine ⟨m, hm, PointModule.mapSection φ.hom (PointModule.pullbackSection e.hom s),
    PointModule.mapSection φ.hom (PointModule.pullbackSection e.hom t), fun H ↦ hst ?_⟩
  simp only [PointModule.eval_mapSection, PointModule.eval_pullbackSection] at H
  exact (TensorProduct.congr (PointModule.appEquiv φ Λ) (PointModule.appEquiv φ Λ')).injective H

/-! ### Points of `Gr_{S ∪ {μ}}` -/

/-- A point of `Gr_{S ∪ {μ}}` over a perfect field which does not lie in `Gr_S` has exact type `μ`,
and then `μ` is not below a member of `S`. -/
private theorem hasExactType_and_forall_not_majorizes
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K)
    (h : Λ.val ∉ (wittTypeSubfunctor p n S).obj K) :
    HasExactType μ Λ.val ∧ ∀ ν ∈ S, ¬ Majorizes μ ν := by
  have := hK.nontrivial
  have hΛ := (mem_wittTypeSubfunctor_or_hasExactType hμ hK Λ.property).resolve_left h
  exact ⟨hΛ, fun ν hν hμν ↦ h (hΛ.mem_wittTypeSubfunctor_iff.mpr ⟨ν, hν, hμν⟩)⟩

/-- The case of a field in `TauCeti.AffineGrassmannian.exists_section_ne_zero`. -/
private theorem exists_section_ne_zero_of_isField (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval s Λ ≠ 0 := by
  have := hK.nontrivial
  by_cases h : Λ.val ∈ (wittTypeSubfunctor p n S).obj K
  · obtain ⟨m, hm, t, ht⟩ := hmod.exists_section_ne_zero ⟨Λ.val, h⟩
    obtain ⟨w, hw⟩ := exists_section_insert_eval_eq hmod hμ hm t
    exact ⟨m, hm, w, (hw K Λ h).trans_ne ht⟩
  · obtain ⟨hΛ, hμS⟩ := hasExactType_and_forall_not_majorizes hμ hK Λ h
    obtain ⟨m, hm, w, hw, -⟩ := exists_section_ne_zero_of_hasExactType hμS hΛ
    exact ⟨m, hm, w, hw⟩

/-- **The determinant line is generated by sections of its powers.** Suppose that `Gr_S` is the
perfection of a projective scheme with ample determinant line, and that every antitone type
majorized by `μ` is majorized by a member of `S` or majorizes `μ`. Then at every point of
`Gr_{S ∪ {μ}}` over a nonzero perfect ring some section over `Gr_{S ∪ {μ}}` of a positive power of
the determinant line does not vanish. -/
theorem exists_section_ne_zero (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) {A : PerfAlg.{u} p}
    [Nontrivial A.obj] (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval s Λ ≠ 0 := by
  obtain ⟨K, hK, ⟨f⟩⟩ := A.exists_isField_nonempty_hom
  obtain ⟨m, hm, s, hs⟩ := exists_section_ne_zero_of_isField hmod hμ hK
    ((wittTypeSubfunctor p n (insert μ S)).toFunctor.map f Λ)
  exact ⟨m, hm, s, fun h ↦ hs ((PointModule.restrict_eval s f rfl).symm.trans
    ((congrArg _ h).trans (map_zero _)))⟩

/-- The case of `TauCeti.AffineGrassmannian.exists_sections_separating` in which the second point
lies in `Gr_S` and the first does not. -/
private theorem exists_sections_separating_of_notMem_of_mem (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K}
    (h : Λ.val ∉ (wittTypeSubfunctor p n S).obj K)
    (h' : Λ'.val ∈ (wittTypeSubfunctor p n S).obj K) :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  have := hK.nontrivial
  obtain ⟨hΛ, hμS⟩ := hasExactType_and_forall_not_majorizes hμ hK Λ h
  obtain ⟨m, hm, w, hw, hw'⟩ := exists_section_ne_zero_of_hasExactType hμS hΛ
  obtain ⟨m', hm', v, hv⟩ := exists_section_ne_zero hmod hμ Λ'
  exact ⟨m * m', Nat.mul_pos hm hm', PointModule.exists_sections_separating_of_eval_eq_zero
    (fun m k ↦ ⟨PointModule.pullbackTensorPowMulIso _ _ m k⟩) hm'.ne' hK hw (hw' K Λ' h') hv⟩

/-- The case of a field in `TauCeti.AffineGrassmannian.exists_sections_separating`. -/
private theorem exists_sections_separating_of_isField (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K} (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  by_cases h : Λ.val ∈ (wittTypeSubfunctor p n S).obj K <;>
    by_cases h' : Λ'.val ∈ (wittTypeSubfunctor p n S).obj K
  · obtain ⟨m, hm, s, t, hst⟩ := hmod.exists_sections_separating
      (Λ := ⟨Λ.val, h⟩) (Λ' := ⟨Λ'.val, h'⟩) fun e ↦ hne (Subtype.ext congr(($e).val))
    obtain ⟨v, hv⟩ := exists_section_insert_eval_eq hmod hμ hm s
    obtain ⟨w, hw⟩ := exists_section_insert_eval_eq hmod hμ hm t
    refine ⟨m, hm, v, w, ?_⟩
    rw [hv K Λ h, hv K Λ' h', hw K Λ h, hw K Λ' h']
    exact hst
  · obtain ⟨m, hm, s, t, hst⟩ := exists_sections_separating_of_notMem_of_mem hmod hμ hK h' h
    refine ⟨m, hm, s, t, fun e ↦ hst ((TensorProduct.comm K.obj _ _).injective ?_)⟩
    rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul]
    exact e.symm
  · exact exists_sections_separating_of_notMem_of_mem hmod hμ hK h h'
  · obtain ⟨hΛ, hμS⟩ := hasExactType_and_forall_not_majorizes hμ hK Λ h
    exact exists_sections_separating_of_hasExactType hμS hΛ
      (hasExactType_and_forall_not_majorizes hμ hK Λ' h').1 hne

/-- **Sections of powers of the determinant line separate points.** Suppose that `Gr_S` is the
perfection of a projective scheme with ample determinant line, and that every antitone type
majorized by `μ` is majorized by a member of `S` or majorizes `μ`. For two different points `Λ`,
`Λ'` of `Gr_{S ∪ {μ}}` over a perfect ring there are sections `s`, `t` over `Gr_{S ∪ {μ}}` of a
positive power of the determinant line with `s(Λ) ⊗ t(Λ') ≠ t(Λ) ⊗ s(Λ')`. -/
theorem exists_sections_separating (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) {A : PerfAlg.{u} p}
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A} (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (PointModule.eval s Λ ⊗ₜ[A.obj] PointModule.eval t Λ' :
        _ ⊗[A.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[A.obj] PointModule.eval s Λ' := by
  obtain ⟨K, hK, f, hf⟩ := exists_isField_map_ne hne
  obtain ⟨m, hm, s, t, h⟩ := exists_sections_separating_of_isField hmod hμ hK hf
  exact ⟨m, hm, s, t, fun H ↦ h (PointModule.eval_tmul_eval_comm_of_map_eq f rfl rfl H)⟩

end TauCeti.AffineGrassmannian
