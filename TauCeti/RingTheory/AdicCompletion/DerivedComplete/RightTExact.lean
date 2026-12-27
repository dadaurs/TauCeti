/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Right t-exactness of derived completed base change

Derived completion at a finitely generated ideal is a triangulated reflection.
Its image is stable under truncation because completeness is detected on
cohomology. The universal property applied to the positive truncation thus
proves right t-exactness without a flatness or bounded torsion assumption.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal B}

/-- Derived completeness is stable under truncation from below. -/
theorem derivedComplete.truncGE {X : DerivedCategory (ModuleCat.{u} B)}
    (h : derivedComplete I X) (n : ℤ) : derivedComplete I ((t.truncGE n).obj X) := by
  refine derivedComplete_iff_isDerivedComplete_homology.2 fun i ↦ ?_
  rcases lt_or_ge i n with hi | hi
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_of_isGE ((t.truncGE n).obj X) n i hi)
    exact IsDerivedComplete.of_pow_smul_eq_bot (k := 0) (Subsingleton.elim _ _)
  · have := isIso_homologyFunctor_map_truncGEπ_app X hi
    exact (derivedComplete_iff_isDerivedComplete_homology.mp h i).of_linearEquiv
      (asIso ((homologyFunctor _ i).map ((t.truncGEπ n).app X))).toLinearEquiv

variable (I) (hI : I.FG)

instance derivedCompletionReflectorCommShift :
    (derivedCompletionReflector I hI).CommShift ℤ :=
  (derivedCompletionAdjunction I hI).leftAdjointCommShift ℤ

instance derivedCompletionReflectorIsTriangulated :
    (derivedCompletionReflector I hI).IsTriangulated := by
  have := (derivedCompletionAdjunction I hI).commShift_of_rightAdjoint ℤ
  exact (derivedCompletionAdjunction I hI).isTriangulated_leftAdjoint

/-- Right t-exactness of derived completion. -/
instance derivedCompletionRightTExact : (derivedCompletion I hI).RightTExact t t := by
  apply Functor.RightTExact.mk
  intro X hX
  let Y := (derivedCompletion I hI).obj X
  have hY : derivedComplete I Y := derivedComplete_derivedCompletion_obj I hI X
  have hp : (t.truncGEπ 1).app Y = 0 := by
    apply ((hY.truncGE 1).bijective_derivedCompletionUnit_app_comp hI X).injective
    exact (t.isLE_iff_orthogonal 0 1 rfl X).mp hX _ _ inferInstance |>.trans (comp_zero.symm)
  rw [t.isLE_iff_isZero_truncGE_obj 0 1 rfl, IsZero.iff_id_eq_zero]
  apply t.from_truncGE_obj_ext
  simpa only [Category.comp_id, comp_zero] using hp

variable (f : A →+* B)

/-- Derived extension of scalars followed by derived completion in the target. -/
abbrev derivedCompletedBaseChange :=
  derivedExtendScalars.{u, w, w'} f ⋙ derivedCompletion I hI

/-- Derived extension of scalars preserves every upper bound. -/
theorem isLE_derivedExtendScalars (X : DerivedCategory (ModuleCat.{u} A)) (q : ℤ)
    (hX : X.IsLE q) : ((derivedExtendScalars f).obj X).IsLE q := by
  apply (t.isLE_iff_orthogonal q (q + 1) rfl _).mpr
  intro Y g hY
  apply ((derivedExtendScalarsAdj f).homEquiv X Y).injective
  have := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.isGE_obj t t Y (q + 1)
  exact (t.zero _ q (q + 1) (by lia)).trans (t.zero _ q (q + 1) (by lia)).symm

/-- Right t-exactness of completed extension of scalars. -/
instance derivedCompletedBaseChangeRightTExact :
    (derivedCompletedBaseChange I hI f).RightTExact t t := by
  apply Functor.RightTExact.mk
  intro X hX
  have := isLE_derivedExtendScalars f X 0 hX
  exact (derivedCompletion I hI).isLE_obj t t _ 0

/-- On the unit, completed base change recovers the target ring if it is
derived complete. -/
def derivedCompletedBaseChangeUnitIso (hB : IsDerivedComplete I B) :
    (derivedCompletedBaseChange I hI f).obj ((singleFunctor _ 0).obj (.of A A)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B B) :=
  have := (isIso_derivedCompletionUnit_app_iff I hI
    ((singleFunctor _ 0).obj (ModuleCat.of B B))).2 (derivedComplete_singleFunctor_iff.mpr hB)
  (derivedCompletion I hI).mapIso (f.derivedExtendScalarsUnitIso 0) ≪≫
    (asIso ((derivedCompletionUnit I hI).app _)).symm

theorem derivedCompletedBaseChangeUnitIso_hom (hB : IsDerivedComplete I B) :
    have := (isIso_derivedCompletionUnit_app_iff I hI
      ((singleFunctor _ 0).obj (ModuleCat.of B B))).2 (derivedComplete_singleFunctor_iff.mpr hB)
    (derivedCompletedBaseChangeUnitIso I hI f hB).hom =
      (derivedCompletion I hI).map (f.derivedExtendScalarsUnitIso 0).hom ≫
        inv ((derivedCompletionUnit I hI).app _) := by
  rfl

end TauCeti
