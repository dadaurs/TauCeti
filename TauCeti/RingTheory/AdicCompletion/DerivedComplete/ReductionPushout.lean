/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Square
public import Mathlib.Algebra.Category.Ring.Constructions
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# The ordinary comparison on a residue pushout

For a commutative square of rings over `R → S`, the base change of the
module comparison along `A → C` is invertible whenever base change to `C`
makes the outer rectangle a pushout. For a quotient `C = A/I`, the bottom
square is automatically a pushout. This checks the ordinary part of
the special fibre test for a derived completed square.
-/

public noncomputable section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

variable {R S A B C D : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [CommRing C] [CommRing D] {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}
  (h : f.comp i = j.comp k)

local notation "F" => ModuleCat.extendRestrictScalarsAdj i

/-- A ring pushout induces the canonical isomorphism on the underlying modules. -/
theorem isIso_squareLinear_of_pushout
    (hp : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom k)
      (CommRingCat.ofHom f) (CommRingCat.ofHom j)) :
    IsIso (((F).homEquiv _ _).symm (squareLinear h)) := by
  let _ : Algebra R A := i.toAlgebra
  let _ : Algebra R S := k.toAlgebra
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra S B := j.toAlgebra
  let _ : Algebra R B := (f.comp i).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun h)
  have : Algebra.IsPushout R A S B := CommRingCat.isPushout_iff_isPushout.mp hp
  let e : (ModuleCat.extendScalars i).obj (viaRing k) ≅ viaRing f :=
    (Algebra.IsPushout.equiv R A S B).toLinearEquiv.toModuleIso
  suffices ((F).homEquiv _ _).symm (squareLinear h) = e.hom by
    rw [this]
    infer_instance
  apply ((F).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  ext s
  change j s = Algebra.IsPushout.equiv R A S B ((1 : A) ⊗ₜ[R] (show S from s))
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

variable {q : A →+* C} {r : B →+* D} {l : C →+* D}
  (h' : l.comp q = r.comp f) (ho : l.comp (q.comp i) = (r.comp j).comp k)

local notation "E" => (ModuleCat.extendScalars q : ModuleCat A ⥤ ModuleCat C)
local notation "G" => ModuleCat.extendRestrictScalarsAdj q
local notation "H" => ModuleCat.extendRestrictScalarsAdj (q.comp i)

private theorem homEquiv_paste_apply {X : ModuleCat.{u} R} {Y : ModuleCat.{u} C}
    (g : (E).obj ((ModuleCat.extendScalars i).obj X) ⟶ Y) (x : X) :
    (H).homEquiv X Y ((ModuleCat.extendScalarsComp i q).hom.app X ≫ g) x =
      (F).homEquiv X _ ((G).homEquiv _ Y g) x := by
  exact congrArg (fun z ↦ g z) (ModuleCat.extendScalarsComp_hom_app_one_tmul i q X x)

/-- The comparison for the pasted rectangle is the composite of the two
comparisons, with the first one extended to the final base. -/
theorem squareLinear_paste :
    (ModuleCat.extendScalarsComp i q).hom.app (viaRing k) ≫
        (E).map (((F).homEquiv _ _).symm (squareLinear h)) ≫
          ((G).homEquiv _ _).symm (squareLinear h') =
      ((H).homEquiv _ _).symm (squareLinear ho) := by
  apply ((H).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  ext s
  rw [homEquiv_paste_apply, (G).homEquiv_naturality_left, Equiv.apply_symm_apply,
    (F).homEquiv_naturality_right, Equiv.apply_symm_apply]
  rfl

/-- The comparison is invertible after scalar extension if both the lower
square and the outer rectangle are pushouts. -/
theorem isIso_map_squareLinear_of_pushout
    (hp : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom f)
      (CommRingCat.ofHom l) (CommRingCat.ofHom r))
    (ho' : IsPushout (CommRingCat.ofHom (q.comp i)) (CommRingCat.ofHom k)
      (CommRingCat.ofHom l) (CommRingCat.ofHom (r.comp j))) :
    IsIso ((E).map (((F).homEquiv _ _).symm (squareLinear h))) := by
  have h' : l.comp q = r.comp f := congrArg CommRingCat.Hom.hom hp.w
  have ho : l.comp (q.comp i) = (r.comp j).comp k := congrArg CommRingCat.Hom.hom ho'.w
  have := isIso_squareLinear_of_pushout h' hp
  have hi := isIso_squareLinear_of_pushout ho ho'
  rw [← squareLinear_paste h h' ho, isIso_comp_left_iff, isIso_comp_right_iff] at hi
  exact hi

/-- A pushout after reduction gives invertibility over the residue ring. -/
theorem isIso_reduction_squareLinear_of_pushout (I : Ideal A)
    (hp : IsPushout (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp i))
      (CommRingCat.ofHom k) (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
      (CommRingCat.ofHom ((Ideal.Quotient.mk (I.map f)).comp j))) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map
      (((F).homEquiv _ _).symm (squareLinear h))) := by
  refine isIso_map_squareLinear_of_pushout h ?_ hp
  let _ : Algebra A B := f.toAlgebra
  exact CommRingCat.isPushout_iff_isPushout.mpr (quotient_map_isPushout B I).symm

include h in
/-- The lower side of a square preserves the quotient ideals as soon as
the upper side does, with the other two ideals obtained by extension. -/
theorem square_le_comap_map {J : Ideal R} {I : Ideal A} (hi : J.map i ≤ I) :
    J.map k ≤ (I.map f).comap j := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← h, ← Ideal.map_map]
  exact Ideal.map_mono hi

/-- A pushout on all four residue rings suffices for the ordinary comparison.
Only the inclusion of the extended base ideal in the ideal of reduction is needed. -/
theorem isIso_reduction_squareLinear_of_quotient_pushout {J : Ideal R} {I : Ideal A}
    (hi : J.map i ≤ I)
    (hp : IsPushout
      (CommRingCat.ofHom (Ideal.quotientMap I i (Ideal.map_le_iff_le_comap.mp hi)))
      (CommRingCat.ofHom (Ideal.quotientMap (J.map k) k Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) j (square_le_comap_map h hi)))) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map
      (((F).homEquiv _ _).symm (squareLinear h))) := by
  have hq : IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom k)
      (CommRingCat.ofHom (Ideal.quotientMap (J.map k) k Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.Quotient.mk (J.map k))) := by
    let _ : Algebra R S := k.toAlgebra
    exact CommRingCat.isPushout_iff_isPushout.mpr (quotient_map_isPushout S J).symm
  exact isIso_reduction_squareLinear_of_pushout h I (hq.paste_horiz hp)

end TauCeti
