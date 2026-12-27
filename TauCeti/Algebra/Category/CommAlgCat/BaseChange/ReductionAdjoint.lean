/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Reduction

/-!
# Reducing the adjoint of a semilinear diagram map

Under the scalar extension and reduction isomorphism, extending a reduced
map by linearity gives the reduction of the original linearization. Thus
a diagram obtained by ordinary base change remains one after reduction.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J)
  {C : Type*} [Category* C]
  {X : C ⥤ CommAlgCat.{max v w} R} {Y : C ⥤ CommAlgCat.{max v w} S}
  (a : X ⟶ Y ⋙ restrictScalars (algebraMap R S)) (i : C)

local notation "L" => extendScalarsHomEquiv R S
local notation "b" => reductionAlong (algebraMap R S) a (Eq.le h)

/-- Extending a reduction by linearity agrees with reducing the linearization. -/
theorem extendScalarsHomEquiv_symm_reductionAlong :
    ((L) _ _).symm ((b).app i) =
      (extendReductionIso h).hom.app (X.obj i) ≫ (reduction J).map
        (((L) _ _).symm (a.app i)) := by
  apply ConcreteCategory.hom_ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s x =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R (X.obj i))) x
    refine (extendScalarsHomEquiv_symm_tmul R S _ _ ((b).app i) s _).trans ?_
    change _ = ((reduction J).map (((L) _ _).symm (a.app i))).hom
      (((extendReductionIso h).hom.app (X.obj i)).hom (s ⊗ₜ[R] Ideal.Quotient.mk _ x))
    rw [extendReductionIso_tmul, reduction_map_hom_mk, extendScalarsHomEquiv_symm_tmul]
    rw [reductionAlong_mk]
    exact (map_smul (Ideal.Quotient.mkₐ S (J.map (algebraMap S (Y.obj i)))) s
      (show Y.obj i from (a.app i).hom x)).symm

/-- An isomorphism after extending scalars stays an isomorphism after reduction. -/
theorem isIso_reductionAlong_of_isIso
    [IsIso (((L) _ _).symm (a.app i))] : IsIso (((L) _ _).symm ((b).app i)) := by
  rw [extendScalarsHomEquiv_symm_reductionAlong h a i]
  infer_instance

end CommAlgCat
