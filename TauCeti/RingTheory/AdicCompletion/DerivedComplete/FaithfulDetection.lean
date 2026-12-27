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

/-- Faithfully flat extension detects vanishing by testing each top cohomology. -/
theorem isZero_of_faithfullyFlat_extension [Algebra A B] [Module.FaithfullyFlat A B]
    (q : ℤ) (hq : X.IsLE q) (h : IsZero ((derivedExtendScalars (algebraMap A B)).obj X)) :
    IsZero X := by
  refine isZero_of_zero_top_homology q hq fun i hi ↦ ?_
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

variable {I : Ideal A} {J : Ideal B} (hI : I.FG) (hJ : J.FG) (f : A →+* B)
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]
  [Algebra (A ⧸ I) (B ⧸ J)] [Module.FaithfullyFlat (A ⧸ I) (B ⧸ J)]
  (hsq : (algebraMap (A ⧸ I) (B ⧸ J)).comp (Ideal.Quotient.mk I) =
    (Ideal.Quotient.mk J).comp f)

include hI hsq in
/-- If the map on special fibres is faithfully flat, completed derived extension
detects vanishing of bounded above complete objects. -/
theorem derivedComplete.isZero_of_completed_extension (hX : derivedComplete I X)
    (q : ℤ) (hq : X.IsLE q) (h : IsZero ((derivedCompletedBaseChange J hJ f).obj X)) :
    IsZero X := by
  let a := Ideal.Quotient.mk I
  let b := Ideal.Quotient.mk J
  let g := algebraMap (A ⧸ I) (B ⧸ J)
  have hu := isIso_derivedExtendScalars_map_derivedCompletionUnit_app b hJ
    (k := 1) (by rw [pow_one, Ideal.mk_ker]) ((derivedExtendScalars f).obj X)
  have hz : IsZero ((derivedExtendScalars b).obj ((derivedExtendScalars f).obj X)) :=
    (asIso ((derivedExtendScalars b).map
      ((derivedCompletionUnit J hJ).app ((derivedExtendScalars f).obj X)))).isZero_iff.mpr
        ((derivedExtendScalars b).map_isZero h)
  have he : IsZero ((derivedExtendScalars (g.comp a)).obj X) := by
    rw [show g.comp a = b.comp f from hsq]
    exact ((derivedExtendScalarsComp f b).app X).isZero_iff.mpr hz
  exact hX.isZero_of_reduction hI q hq
    (isZero_of_faithfullyFlat_extension q (isLE_derivedExtendScalars a X q hq)
      (((derivedExtendScalarsComp a g).app X).isZero_iff.mp he))

include hI hsq in
/-- Descent of isomorphisms of bounded above derived complete complexes. -/
theorem isIso_of_completed_extension (u : X ⟶ Y) (hX : derivedComplete I X)
    (hY : derivedComplete I Y) (q : ℤ) (hx : X.IsLE q) (hy : Y.IsLE q)
    (hu : IsIso ((derivedCompletedBaseChange J hJ f).map u)) : IsIso u := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle u
  have hZ := ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedComplete I) _ ht hX hY
  have hz : Z.IsLE q := by
    refine (isLE_iff _ _).mpr fun i hi ↦
      (HomologySequence.exact₃ _ ht i (i + 1)).isZero_of_both_zeros
        ((Y.isZero_of_isLE q i hi).eq_of_src _ _)
        ((X.isZero_of_isLE q (i + 1) (by lia)).eq_of_tgt _ _)
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).mp (hZ.isZero_of_completed_extension hI hJ f hsq q hz
    (Triangle.isZero₃_of_isIso₁ _ ((derivedCompletedBaseChange J hJ f).map_distinguished _ ht) hu))

end TauCeti
