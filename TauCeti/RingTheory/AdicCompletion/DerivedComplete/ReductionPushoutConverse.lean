/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionPushout
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareReduction
import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Ring pushouts from the ordinary linear comparison

The adjoint map is the canonical scalar extension map on underlying modules.
Its invertibility suffices to give a pushout in commutative rings. Applying
this to a pasted rectangle detects the ring pushout on the four quotients
by the ordinary linear map after reduction.
-/

public noncomputable section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

variable {R S A B C D : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [CommRing C] [CommRing D] {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}
  (h : f.comp i = j.comp k)

local notation "F" => ModuleCat.extendRestrictScalarsAdj i

/-- A commutative square of rings is a pushout precisely when its map on
underlying modules exhibits scalar extension. -/
theorem isIso_squareLinear_iff_pushout :
    IsIso (((F).homEquiv _ _).symm (squareLinear h)) ↔
      IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom k)
        (CommRingCat.ofHom f) (CommRingCat.ofHom j) := by
  refine ⟨fun hi ↦ ?_, isIso_squareLinear_of_pushout h⟩
  let _ : Algebra R A := i.toAlgebra
  let _ : Algebra R S := k.toAlgebra
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra S B := j.toAlgebra
  let _ : Algebra R B := (f.comp i).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun h)
  let e := asIso (((F).homEquiv _ _).symm (squareLinear h))
  have hp : Algebra.IsPushout R A S B := by
    refine ⟨IsBaseChange.of_equiv (show A ⊗[R] S ≃ₗ[A] B from e.toLinearEquiv) ?_⟩
    exact fun s ↦ ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul i
      (squareLinear h) s
  exact CommRingCat.isPushout_iff_isPushout.mpr hp

variable {q : A →+* C} {r : B →+* D} {l : C →+* D}

local notation "E" => (ModuleCat.extendScalars q : ModuleCat A ⥤ ModuleCat C)

/-- If the lower square is a pushout, the outer rectangle is a pushout
precisely when the first comparison becomes invertible over the final base. -/
theorem isIso_map_squareLinear_iff_pushout
    (hp : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom f)
      (CommRingCat.ofHom l) (CommRingCat.ofHom r)) :
    IsIso ((E).map (((F).homEquiv _ _).symm (squareLinear h))) ↔
      IsPushout (CommRingCat.ofHom (q.comp i)) (CommRingCat.ofHom k)
        (CommRingCat.ofHom l) (CommRingCat.ofHom (r.comp j)) := by
  have h' : l.comp q = r.comp f := congrArg CommRingCat.Hom.hom hp.w
  have ho : l.comp (q.comp i) = (r.comp j).comp k := by
    rw [← RingHom.comp_assoc, h', RingHom.comp_assoc, h, ← RingHom.comp_assoc]
  have := isIso_squareLinear_of_pushout h' hp
  rw [← isIso_squareLinear_iff_pushout ho, ← squareLinear_paste h h' ho,
    isIso_comp_left_iff, isIso_comp_right_iff]

/-- Test the residue pushout on the ordinary linear comparison after reduction. -/
theorem isIso_reduction_squareLinear_iff_quotient_pushout {J : Ideal R} {I : Ideal A}
    (hi : J.map i ≤ I) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map
      (((F).homEquiv _ _).symm (squareLinear h))) ↔
    IsPushout
      (CommRingCat.ofHom (Ideal.quotientMap I i (Ideal.map_le_iff_le_comap.mp hi)))
      (CommRingCat.ofHom (Ideal.quotientMap (J.map k) k Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) j (square_le_comap_map h hi))) := by
  have hq : IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom k)
      (CommRingCat.ofHom (Ideal.quotientMap (J.map k) k Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.Quotient.mk (J.map k))) := by
    let _ : Algebra R S := k.toAlgebra
    exact CommRingCat.isPushout_iff_isPushout.mpr (quotient_map_isPushout S J).symm
  have hr : IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f))) := by
    let _ : Algebra A B := f.toAlgebra
    exact CommRingCat.isPushout_iff_isPushout.mpr (quotient_map_isPushout B I).symm
  refine ⟨fun hm ↦ ?_, isIso_reduction_squareLinear_of_quotient_pushout h hi⟩
  refine IsPushout.of_left ((isIso_map_squareLinear_iff_pushout h hr).mp hm) ?_ hq
  ext x
  exact congrArg (Ideal.Quotient.mk (I.map f)) (RingHom.congr_fun h x)

variable {I K : Ideal A} {X : ModuleCat.{u} R} {Y : ModuleCat.{u} A}
  {g : X ⟶ (ModuleCat.restrictScalars i).obj Y}

/-- The universal property of a completed extension passes to any ideal
whose radical contains the original ideal. -/
theorem IsCompleteExtension.of_le_radical (hs : IsCompleteExtension i I g)
    (hIK : I ≤ K.radical) : IsCompleteExtension i K g := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  intro Z hz
  refine hs _ (IsDerivedComplete.of_le ?_ hIK)
  rw [← derivedComplete_singleFunctor_iff (N := Z) (m := 0),
    derivedComplete_radical_iff, derivedComplete_singleFunctor_iff]
  exact hz

/-- Invertibility of the ordinary comparison on all nilpotent thickenings
of the special fibre, including the trivial quotient at level zero. -/
theorem IsCompleteExtension.isIso_reduction_of_pow_le_ker (hs : IsCompleteExtension i I g)
    {n : ℕ} (hn : I ^ n ≤ RingHom.ker q) :
    IsIso ((E).map (((F).homEquiv _ _).symm g)) :=
  (hs.of_le_radical (K := I ^ n) (fun _ hx ↦ ⟨n, Ideal.pow_mem_pow hx n⟩)).isIso_reduction hn

end TauCeti
