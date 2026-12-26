/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Gluing

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ExactType
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldPoints
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Ample
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.LinearAlgebra.TensorProduct.Cancel
import TauCeti.RingTheory.Perfect.PointModule.CommonPower
import TauCeti.RingTheory.Perfect.PointModule.Separation
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# Sections of powers of the determinant line which vanish on the boundary

Let `Gr_S` be the union of the Schubert bounds `Gr_{≤ν}`, `ν ∈ S`, in the Witt vector affine
Grassmannian, and let `μ` be a type which is not below a member of `S`. This file constructs
sections of positive powers of the determinant line over `Gr_{S ∪ {μ}}` which vanish on `Gr_S`. For
every point of exact type `μ` over a nonzero perfect ring there is such a section which does not
vanish at this point (`TauCeti.AffineGrassmannian.exists_section_ne_zero_of_hasExactType`), and two
points of exact type `μ` are separated by sections
(`TauCeti.AffineGrassmannian.exists_sections_separating_of_hasExactType`). Both statements are
reduced to points over perfect fields.

The Demazure resolution of `Gr_{≤μ}` is the perfection `Y` of a projective scheme, and a power of
the determinant line is `A ⊗ M` on `Y`, where `A` is ample and `M` has a section `v` that vanishes
over `Gr_S`, but not at a given point of exact type `μ`. For a section `b` of `A ^ j`, `j > 0`, the
section `b ⊗ v ^ j` vanishes over `Gr_S`, so it comes from a section over `Gr_{S ∪ {μ}}` which
vanishes on `Gr_S`. Since `A` is ample, there are enough sections `b`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Finset
open scoped TensorProduct

universe u

namespace TauCeti

variable {p : ℕ}

/-- Under `φ : A ⊗ C^{⊗j} ≅ θ^* D`, `j > 0`, the image of `b ⊗ c ^ j` in the value of `D` at
`y = θ x` is zero if `c = 0`. -/
private theorem PointModule.restrict_appAt_tmul_pow_eq_zero {F G : PerfAlg.{u} p ⥤ Type u}
    {θ : F ⟶ G} {A C : PointModule F} {D : PointModule G} {j : ℕ} (hj : j ≠ 0)
    (φ : A ⊗ tensorPow C j ≅ (PointModule.pullback θ).obj D) {R : PerfAlg.{u} p} {x : F.obj R}
    {y : G.obj R} (h : G.map (𝟙 R) (θ.app R x) = y) (b : A.value x) {c : C.value x} (hc : c = 0) :
    D.restrict (𝟙 R) h (PointModule.appAt φ.hom x (b ⊗ₜ[R.obj] PointModule.pow c j)) = 0 := by
  rw [hc, PointModule.zero_pow hj]
  exact (congrArg _ ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))).trans
    (map_zero _)

/-- Let `φ : A ⊗ C ≅ θ^* D`, and let `c` be a nonzero element of the value of `C` at a point `x`
over a field. Then `b ↦ φ (b ⊗ c)` is an injective linear map from the value of `A` at `x` to that
of `D` at `y = θ x`. -/
private theorem PointModule.exists_linearMap_eq_restrict_appAt_tmul {F G : PerfAlg.{u} p ⥤ Type u}
    {θ : F ⟶ G} {A C : PointModule F} {D : PointModule G}
    (φ : A ⊗ C ≅ (PointModule.pullback θ).obj D)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) {x : F.obj K} {c : C.value x} (hc : c ≠ 0)
    {y : G.obj K} (h : G.map (𝟙 K) (θ.app K x) = y) :
    ∃ E : A.value x →ₗ[K.obj] D.value y, Function.Injective E ∧
      ∀ b, E b = D.restrict (𝟙 K) h (PointModule.appAt φ.hom x (b ⊗ₜ[K.obj] c)) := by
  let := hK.toField
  let E := D.restrictIdEquiv h
  let T : A.value x →ₗ[K.obj] A.value x ⊗[K.obj] C.value x := (TensorProduct.mk _ _ _).flip c
  let P : A.value x ⊗[K.obj] C.value x →ₗ[K.obj] D.value (θ.app K x) :=
    (PointModule.appAt φ.hom x).hom
  exact ⟨E.toLinearMap ∘ₗ P ∘ₗ T, E.injective.comp
    ((PointModule.bijective_appAt_hom φ x).injective.comp (tmul_left_injective_of_ne_zero hc _)),
    fun b ↦ D.restrictIdEquiv_apply h _⟩

namespace AffineGrassmannian

variable [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ}

/-- Let `L`, `A`, `M` be line bundles on `Y` with `L ^ N ≅ A ⊗ M`, and let `L` represent the
determinant line. Then `A ^ j ⊗ M ^ j` represents its power with exponent `N * j`. -/
private theorem nonempty_tensor_iso {Y : Scheme.{u}}
    {ψ : perfectPoints p Y ⟶ (effectiveWittLatticeSubfunctor.{u} p n).toFunctor}
    {L A M : InvertibleSheaf Y} {N : ℕ}
    (hL : Nonempty ((pointModuleFunctor p Y).obj L.obj ≅
      (PointModule.pullback ψ).obj (wittDetLine p n)))
    (h : LineBundleClass.mk L ^ N = LineBundleClass.mk A * LineBundleClass.mk M) (j : ℕ) :
    Nonempty ((pointModuleFunctor p Y).obj (tensorPow A.obj j) ⊗
      tensorPow ((pointModuleFunctor p Y).obj M.obj) j ≅
        (PointModule.pullback ψ).obj (tensorPow (wittDetLine p n) (N * j))) := by
  have := L.isQuasicoherent_obj
  have := M.isQuasicoherent_obj
  have : (tensorPow A.obj j).IsQuasicoherent := (A.objTensorPow j).isQuasicoherent_obj
  have : (tensorPow M.obj j).IsQuasicoherent := (M.objTensorPow j).isQuasicoherent_obj
  have h' : LineBundleClass.mk (A.objTensorPow j ⊗ M.objTensorPow j) =
      LineBundleClass.mk (L.objTensorPow (N * j)) := by
    rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_objTensorPow,
      LineBundleClass.mk_objTensorPow, LineBundleClass.mk_objTensorPow, pow_mul, h, mul_pow]
  obtain ⟨φ⟩ := LineBundleClass.mk_eq_mk_iff.mp h'
  exact (nonempty_pointModuleFunctor_tensorPow_iso hL (N * j)).map fun θ ↦
    (Iso.refl _ ⊗ᵢ (pointModuleTensorPowIso p M.obj j).symm) ≪≫
      (pointModuleTensorIso p _ _).symm ≪≫ (pointModuleFunctor p Y).mapIso φ ≪≫ θ

/-- **Sections from the resolution which vanish on `Gr_S`.** Let `P` represent the Demazure
resolution of `Gr_{≤μ}`, and let `φ` be an isomorphism of `C ⊗ M^{⊗j}`, `j > 0`, with a power of the
determinant line on `P`. If the section `v` of `M` vanishes at all points over fields which do not
have exact type `μ`, then for every section `b` of `C` the section `b ⊗ v ^ j` comes from a section
over `Gr_{S ∪ {μ}}` that vanishes on `Gr_S`. -/
private theorem exists_section_insert_eval_eq_tmul (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν)
    {P : PerfAlg.{u} p ⥤ Type u} (e : demazureResolution p n μ ≅ P) {C M : PointModule P}
    {m j : ℕ} (hj : 0 < j) (φ : C ⊗ tensorPow M j ≅
      (PointModule.pullback (e.inv ≫ demazureResolutionToEffective μ)).obj
        (tensorPow (wittDetLine p n) m)) {v : M.sections}
    (hv : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : P.obj K),
      ¬ HasExactType μ ((e.inv.app K x).val (univ.sup μ)) → PointModule.eval v x = 0)
    (b : C.sections) :
    ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A),
        Λ.val ∈ (wittTypeSubfunctor p n S).obj A → PointModule.eval w Λ = 0) ∧
      ∀ (K : PerfAlg.{u} p) (x : P.obj K)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 K)
          ((e.inv ≫ demazureResolutionToEffective μ).app K x) = (wittTypeι p n _).app K Λ),
        PointModule.eval w Λ = (tensorPow (wittDetLine p n) m).restrict (𝟙 K) h
          (PointModule.appAt φ.hom x (PointModule.eval b x ⊗ₜ[K.obj]
            PointModule.pow (PointModule.eval v x) j)) := by
  let s := PointModule.mapSection φ.hom (PointModule.tensorSection b (PointModule.sectionPow v j))
  have hs {K : PerfAlg.{u} p} (x : P.obj K) : PointModule.eval s x =
      PointModule.appAt φ.hom x (PointModule.eval b x ⊗ₜ[K.obj]
        PointModule.pow (PointModule.eval v x) j) := by
    rw [PointModule.eval_mapSection, PointModule.eval_tensorSection, PointModule.eval_sectionPow]
  let t : (schubertDetPow.{u} p n S m).sections :=
    PointModule.mkSection (fun _ _ ↦ 0) fun _ _ _ _ _ _ ↦ map_zero _
  have ht {K : PerfAlg.{u} p} (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K) :
      PointModule.eval t Λ = 0 := PointModule.eval_mkSection _ _ Λ
  obtain ⟨w, hw, hw'⟩ := exists_section_insert_of_iso e s t fun K hK x Λ h ↦ by
    have h' := demazureResolutionEnd_eq_of_map_eq h
    rw [demazureResolutionStep_app_apply] at h'
    have hx := hv K hK x fun hex ↦ by
      have := hK.nontrivial
      obtain ⟨ν, hν, hμν⟩ := hex.mem_wittTypeSubfunctor_iff.mp (h' ▸ Λ.property)
      exact hμS ν hν hμν
    exact (congrArg _ (hs x)).trans
      ((PointModule.restrict_appAt_tmul_pow_eq_zero hj.ne' φ h _ hx).trans (ht Λ).symm)
  exact ⟨w, fun A Λ hΛ ↦ (hw' A Λ hΛ).trans (ht _),
    fun K x Λ h ↦ (hw K x Λ h).trans (congrArg _ (hs x))⟩

/-- A lattice of exact type `μ` over a perfect field is the last lattice of a point of the
resolution. -/
private theorem exists_inv_app_eq {F : PerfAlg.{u} p ⥤ Type u} (e : demazureResolution p n μ ≅ F)
    {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K} (hΛ : HasExactType μ Λ.val) :
    ∃ x : F.obj K, HasExactType μ ((e.inv.app K x).val (univ.sup μ)) ∧
      (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 K)
        ((demazureResolutionToEffective μ).app K (e.inv.app K x)) = (wittTypeι p n _).app K Λ := by
  have := hK.nontrivial
  obtain ⟨_, rfl, c, hc⟩ := (mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq hK).mp
    ((hΛ.mem_wittTypeSubfunctor_iff (S := {μ})).mpr ⟨μ, rfl, .refl μ⟩)
  refine ⟨e.hom.app K c, ?_, ?_⟩
  · rw [e.hom_inv_id_app_apply, ← demazureResolutionStep_app_apply, hc]
    exact hΛ
  · rw [e.hom_inv_id_app_apply, Functor.map_id_apply]
    exact Subtype.ext ((coe_demazureResolutionToEffective_app _ c).trans
      ((demazureResolutionStep_app_apply _ _ c).symm.trans hc))

/-- The case of a field in `TauCeti.AffineGrassmannian.exists_section_ne_zero_of_hasExactType`. -/
private theorem exists_section_ne_zero_of_hasExactType_of_isField
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K}
    (hΛ : HasExactType μ Λ.val) :
    ∃ m > 0, ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval w Λ ≠ 0 ∧
      ∀ (A : PerfAlg.{u} p) (Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A),
        Λ'.val ∈ (wittTypeSubfunctor p n S).obj A → PointModule.eval w Λ' = 0 := by
  have := hK.nontrivial
  obtain ⟨X, _, _, hX, e, L, A, M, N, hL, hN, hLN, hA, hM⟩ :=
    exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul.{u} p μ
  obtain ⟨x, hx, h⟩ := exists_inv_app_eq e hK hΛ
  obtain ⟨v, hv, hv'⟩ := hM K hK x hx
  obtain ⟨j, hj, b, hb⟩ := hA.exists_pointModule_eval_ne_zero x
  obtain ⟨φ⟩ := nonempty_tensor_iso hL hLN j
  obtain ⟨w, hw, hw'⟩ := exists_section_insert_eval_eq_tmul hμS e hj φ hv' b
  refine ⟨N * j, Nat.mul_pos hN hj, w, ?_, hw⟩
  obtain ⟨E, hE, hE'⟩ := PointModule.exists_linearMap_eq_restrict_appAt_tmul φ hK
    (PointModule.pow_ne_zero hK hv j) h
  exact ((hw' K x Λ h).trans (hE' _).symm).trans_ne ((map_ne_zero_iff _ hE).mpr hb)

/-- The case of a field in
`TauCeti.AffineGrassmannian.exists_sections_separating_of_hasExactType`. -/
private theorem exists_sections_separating_of_hasExactType_of_isField
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K} (hΛ : HasExactType μ Λ.val)
    (hΛ' : HasExactType μ Λ'.val) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  have := hK.nontrivial
  obtain ⟨X, _, _, hX, e, L, A, M, N, hL, hN, hLN, hA, hM⟩ :=
    exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul.{u} p μ
  obtain ⟨x, hx, h⟩ := exists_inv_app_eq e hK hΛ
  obtain ⟨x', -, h'⟩ := exists_inv_app_eq e hK hΛ'
  obtain ⟨v, hv, hv'⟩ := hM K hK x hx
  have hxx : x ≠ x' := by
    rintro rfl
    exact hne (Subtype.ext ((demazureResolutionEnd_eq_of_map_eq h).symm.trans
      (demazureResolutionEnd_eq_of_map_eq h')))
  by_cases hvx : PointModule.eval v x' = 0
  · obtain ⟨j, hj, b, hb⟩ := hA.exists_pointModule_eval_ne_zero x
    obtain ⟨φ⟩ := nonempty_tensor_iso hL hLN j
    obtain ⟨s, -, hs⟩ := exists_section_insert_eval_eq_tmul hμS e hj φ hv' b
    obtain ⟨E, hE, hE'⟩ := PointModule.exists_linearMap_eq_restrict_appAt_tmul φ hK
      (PointModule.pow_ne_zero hK hv j) h
    obtain ⟨m', hm', t, ht, -⟩ := exists_section_ne_zero_of_hasExactType_of_isField hμS hK hΛ'
    obtain ⟨s', t', hst⟩ := PointModule.exists_sections_separating_of_eval_eq_zero
      (fun m k ↦ ⟨PointModule.pullbackTensorPowMulIso _ _ m k⟩) hm'.ne' hK (s := s) (t := t)
      (((hs K x Λ h).trans (hE' _).symm).trans_ne ((map_ne_zero_iff _ hE).mpr hb))
      ((hs K x' Λ' h').trans (PointModule.restrict_appAt_tmul_pow_eq_zero hj.ne' φ h' _ hvx)) ht
    exact ⟨N * j * m', Nat.mul_pos (Nat.mul_pos hN hj) hm', s', t', hst⟩
  obtain ⟨j, hj, b, b', hb⟩ := hA.exists_pointModule_eval_tmul_ne hxx
  obtain ⟨φ⟩ := nonempty_tensor_iso hL hLN j
  obtain ⟨s, -, hs⟩ := exists_section_insert_eval_eq_tmul hμS e hj φ hv' b
  obtain ⟨t, -, ht⟩ := exists_section_insert_eval_eq_tmul hμS e hj φ hv' b'
  refine ⟨N * j, Nat.mul_pos hN hj, s, t, fun hst ↦ hb ?_⟩
  obtain ⟨E, hE, hE'⟩ := PointModule.exists_linearMap_eq_restrict_appAt_tmul φ hK
    (PointModule.pow_ne_zero hK hv j) h
  obtain ⟨E', hE₁, hE₁'⟩ := PointModule.exists_linearMap_eq_restrict_appAt_tmul φ hK
    (PointModule.pow_ne_zero hK hvx j) h'
  let := hK.toField
  refine TensorProduct.map_injective_of_flat_flat E E' hE hE₁ ?_
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hE', hE', hE₁', hE₁', ← hs K x Λ h,
    ← hs K x' Λ' h', ← ht K x Λ h, ← ht K x' Λ' h']
  exact hst

/-- **Points of exact type `μ` are not base points.** Let `μ` be a type which is not majorized by a
member of `S`. At a point of `Gr_{S ∪ {μ}}` of exact type `μ` over a nonzero ring, some section over
`Gr_{S ∪ {μ}}` of a positive power of the determinant line does not vanish, and this section can be
chosen to vanish on `Gr_S`. -/
theorem exists_section_ne_zero_of_hasExactType (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {A : PerfAlg.{u} p}
    [Nontrivial A.obj] {Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A}
    (hΛ : HasExactType μ Λ.val) :
    ∃ m > 0, ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval w Λ ≠ 0 ∧
      ∀ (B : PerfAlg.{u} p) (Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj B),
        Λ'.val ∈ (wittTypeSubfunctor p n S).obj B → PointModule.eval w Λ' = 0 := by
  obtain ⟨K, hK, ⟨f⟩⟩ := A.exists_isField_nonempty_hom
  obtain ⟨m, hm, w, hw, hw'⟩ := exists_section_ne_zero_of_hasExactType_of_isField hμS hK
    (Λ := (wittTypeSubfunctor p n (insert μ S)).toFunctor.map f Λ) (hΛ.map f)
  exact ⟨m, hm, w, fun h ↦ hw ((PointModule.restrict_eval w f rfl).symm.trans
    ((congrArg _ h).trans (map_zero _))), hw'⟩

/-- **Points of exact type `μ` are separated.** Let `μ` be a type which is not majorized by a member
of `S`. For two different points `Λ`, `Λ'` of `Gr_{S ∪ {μ}}` of exact type `μ` over a perfect ring
there are sections `s`, `t` over `Gr_{S ∪ {μ}}` of a positive power of the determinant line with
`s(Λ) ⊗ t(Λ') ≠ t(Λ) ⊗ s(Λ')`. Over a field, this says that the pairs of values of `s` and `t` at
the two points are not proportional. -/
theorem exists_sections_separating_of_hasExactType (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν)
    {A : PerfAlg.{u} p} {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A}
    (hΛ : HasExactType μ Λ.val) (hΛ' : HasExactType μ Λ'.val) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (PointModule.eval s Λ ⊗ₜ[A.obj] PointModule.eval t Λ' :
        _ ⊗[A.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[A.obj] PointModule.eval s Λ' := by
  have ⟨K, hK, f, hf⟩ : ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ.val ≠
        (perfectWittLatticeFunctor p n).map f Λ'.val := by
    by_contra! h
    exact hne (Subtype.ext (eq_iff_forall_isField.mpr h))
  obtain ⟨m, hm, s, t, h⟩ := exists_sections_separating_of_hasExactType_of_isField hμS hK
    (Λ := (wittTypeSubfunctor p n (insert μ S)).toFunctor.map f Λ)
    (Λ' := (wittTypeSubfunctor p n (insert μ S)).toFunctor.map f Λ')
    (hΛ.map f) (hΛ'.map f) fun h ↦ hf congr(($h).val)
  let r (Λ) := (ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm
    ((schubertDetPow.{u} p n (insert μ S) m).restrict f (x := Λ) rfl)
  refine ⟨m, hm, s, t, fun H ↦ h ?_⟩
  have hr (s) (Λ) : r Λ (PointModule.eval s Λ) = PointModule.eval s _ :=
    PointModule.restrict_eval s f rfl
  rw [← hr s Λ, ← hr t Λ, ← hr s Λ', ← hr t Λ', ← TensorProduct.map_tmul, H, TensorProduct.map_tmul]

end AffineGrassmannian

end TauCeti
