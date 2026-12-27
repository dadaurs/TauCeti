/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionDetection
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RightTExact
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp

/-!
# Detection by completed base change

For the detection argument of Bhatt–Scholze, Proposition 12.8 (4), assume
only that the induced map on ordinary special fibres is faithfully flat.
Derived completed base change then detects zero objects and isomorphisms
on bounded above derived complete complexes. We never replace a derived
reduction by an ordinary quotient of cohomology.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open DerivedCategory.TStructure Ideal TensorProduct

universe w w' v v' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {X Y : DerivedCategory (ModuleCat.{u} A)}

omit [HasDerivedCategory (ModuleCat B)] in
private theorem isLE_iso {q : ℤ} (e : X ≅ Y) (_h : X.IsLE q) : Y.IsLE q :=
  t.isLE_of_iso e q

/-- Faithfully flat extension detects a drop of the upper bound. -/
theorem isLE_pred_of_faithfullyFlat_extension [Algebra A B] [Module.FaithfullyFlat A B]
    (i : ℤ) (hi : X.IsLE i)
    (h : ((derivedExtendScalars (algebraMap A B)).obj X).IsLE (i - 1)) : X.IsLE (i - 1) := by
  refine isLE_pred_of_zero_top i hi ?_
  let M := (homologyFunctor (ModuleCat A) i).obj X
  let N := ModuleCat.of B (B ⊗[A] M)
  let k : M ⟶ (ModuleCat.restrictScalars (algebraMap A B)).obj N :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars (algebraMap A B)).obj N)
      { toFun := TensorProduct.mk A B M 1
        map_add' := map_add _
        map_smul' := fun r m ↦ by
          change (1 : B) ⊗ₜ[A] (r • m) = algebraMap A B r • ((1 : B) ⊗ₜ[A] m)
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul',
            smul_eq_mul] }
  have hk := hom_top_eq_zero_of_derivedExtendScalars (algebraMap A B) i h N k
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y ↦ Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M ?_⟩
  change k x = k y
  rw [hk]
  rfl

/-- Faithfully flat extension detects vanishing by testing each top cohomology. -/
theorem isZero_of_faithfullyFlat_extension [Algebra A B] [Module.FaithfullyFlat A B]
    (q : ℤ) (hq : X.IsLE q) (h : IsZero ((derivedExtendScalars (algebraMap A B)).obj X)) :
    IsZero X := by
  refine isZero_of_zero_top_homology q hq fun i hi ↦ ?_
  have := isLE_pred_of_faithfullyFlat_extension (B := B) i hi (t.isLE_of_isZero h _)
  exact X.isZero_of_isLE (i - 1) i (by lia)

variable {I : Ideal A} {J : Ideal B} (hI : I.FG) (hJ : J.FG) (f : A →+* B)
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]
  [Algebra (A ⧸ I) (B ⧸ J)] [Module.FaithfullyFlat (A ⧸ I) (B ⧸ J)]
  (hsq : (algebraMap (A ⧸ I) (B ⧸ J)).comp (Ideal.Quotient.mk I) =
    (Ideal.Quotient.mk J).comp f)

include hI hsq in
/-- A drop of the upper bound after completed base change descends if the
map on special fibres is faithfully flat. -/
theorem derivedComplete.isLE_pred_of_completed_extension (hX : derivedComplete I X)
    (q : ℤ) (hq : X.IsLE q)
    (h : ((derivedCompletedBaseChange J hJ f).obj X).IsLE (q - 1)) : X.IsLE (q - 1) := by
  let a := Ideal.Quotient.mk I
  let b := Ideal.Quotient.mk J
  let g := algebraMap (A ⧸ I) (B ⧸ J)
  have hu := isIso_derivedExtendScalars_map_derivedCompletionUnit_app b hJ
    (k := 1) (by rw [pow_one, Ideal.mk_ker]) ((derivedExtendScalars f).obj X)
  have h₁ := isLE_derivedExtendScalars b _ _ h
  have h₂ : ((derivedExtendScalars b).obj ((derivedExtendScalars f).obj X)).IsLE (q - 1) :=
    isLE_iso (asIso ((derivedExtendScalars b).map
      ((derivedCompletionUnit J hJ).app ((derivedExtendScalars f).obj X)))).symm h₁
  have h₃ : ((derivedExtendScalars (g.comp a)).obj X).IsLE (q - 1) := by
    rw [show g.comp a = b.comp f from hsq]
    exact isLE_iso ((derivedExtendScalarsComp f b).app X).symm h₂
  refine isLE_pred_of_zero_top q hq (isZero_top_of_reduction hI hX q ?_)
  exact isLE_pred_of_faithfullyFlat_extension (B := B ⧸ J) q (isLE_derivedExtendScalars a X q hq)
    (t.isLE_of_iso ((derivedExtendScalarsComp a g).app X) _)

include hI hsq in
/-- If the map on special fibres is faithfully flat, completed derived extension
detects vanishing of bounded above complete objects. -/
theorem derivedComplete.isZero_of_completed_extension (hX : derivedComplete I X)
    (q : ℤ) (hq : X.IsLE q) (h : IsZero ((derivedCompletedBaseChange J hJ f).obj X)) :
    IsZero X := by
  refine isZero_of_zero_top_homology q hq fun i hi ↦ ?_
  have := hX.isLE_pred_of_completed_extension hI hJ f hsq i hi (t.isLE_of_isZero h _)
  exact X.isZero_of_isLE (i - 1) i (by lia)

omit [HasDerivedCategory (ModuleCat B)] [HasDerivedCategory (ModuleCat (A ⧸ I))]
    [HasDerivedCategory (ModuleCat (B ⧸ J))] [Algebra (A ⧸ I) (B ⧸ J)]
    [Module.FaithfullyFlat (A ⧸ I) (B ⧸ J)] in
private theorem isLE_cone {Z : DerivedCategory (ModuleCat.{u} A)}
    {u : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk u g k ∈ distTriang _) (q : ℤ) (hx : X.IsLE q) (hy : Y.IsLE q) :
    Z.IsLE q := by
  refine (isLE_iff _ _).mpr fun i hi ↦
    (HomologySequence.exact₃ _ ht i (i + 1)).isZero_of_both_zeros
      ((Y.isZero_of_isLE q i hi).eq_of_src _ _)
      ((X.isZero_of_isLE q (i + 1) (by lia)).eq_of_tgt _ _)

include hI hsq in
/-- Descent of isomorphisms of bounded above derived complete complexes. -/
theorem isIso_of_completed_extension (u : X ⟶ Y) (hX : derivedComplete I X)
    (hY : derivedComplete I Y) (q : ℤ) (hx : X.IsLE q) (hy : Y.IsLE q)
    (hu : IsIso ((derivedCompletedBaseChange J hJ f).map u)) : IsIso u := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle u
  have hZ := ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedComplete I) _ ht hX hY
  have hz := isLE_cone ht q hx hy
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).mp (hZ.isZero_of_completed_extension hI hJ f hsq q hz
    (Triangle.isZero₃_of_isIso₁ _ ((derivedCompletedBaseChange J hJ f).map_distinguished _ ht) hu))

include hI hsq in
/-- Surjectivity in the highest degree descends without a Tor bound on the
extension of the cokernel. -/
theorem epi_top_of_completed_extension (u : X ⟶ Y) (hX : derivedComplete I X)
    (hY : derivedComplete I Y) (q : ℤ) (hx : X.IsLE q) (hy : Y.IsLE q)
    (hu : Epi ((homologyFunctor _ q).map ((derivedCompletedBaseChange J hJ f).map u))) :
    Epi ((homologyFunctor _ q).map u) := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle u
  have hZ := ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedComplete I) _ ht hX hY
  let F := derivedCompletedBaseChange J hJ f
  have h : (F.obj Z).IsLE (q - 1) := isLE_obj₃_of_epi _ (F.map_distinguished _ ht)
    (by lia : q - 1 + 1 = q) (F.isLE_obj t t X q) (F.isLE_obj t t Y q) hu
  have hz : Z.IsLE (q - 1) :=
    hZ.isLE_pred_of_completed_extension hI hJ f hsq q (isLE_cone ht q hx hy) h
  exact (HomologySequence.epi_homologyMap_mor₁_iff _ ht q).mpr
    ((Z.isZero_of_isLE (q - 1) q (by lia)).eq_of_tgt _ _)

include hI hsq in
/-- Surjectivity of a map of derived complete modules is detected on H⁰ of
its derived completed base change, even if that base change is not discrete. -/
theorem epi_of_completed_extension {M N : ModuleCat.{u} A} (u : M ⟶ N)
    (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)
    (hu : Epi ((homologyFunctor _ 0).map
      ((derivedCompletedBaseChange J hJ f).map ((singleFunctor _ 0).map u)))) : Epi u := by
  have h := epi_top_of_completed_extension hI hJ f hsq ((singleFunctor _ 0).map u)
    (derivedComplete_singleFunctor_iff.mpr hM) (derivedComplete_singleFunctor_iff.mpr hN)
    0 inferInstance inferInstance hu
  have he : Epi (((singleFunctor _ 0) ⋙ (homologyFunctor (ModuleCat A) 0)).map u) := h
  exact epi_of_epi_fac ((singleFunctorCompHomologyFunctorIso _ 0).hom.naturality u).symm

end TauCeti
