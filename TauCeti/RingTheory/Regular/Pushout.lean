/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import TauCeti.RingTheory.Regular.TensorProduct
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Regularity in a pushout of rings

If both input algebras have no torsion for a scalar, and the second
is flat after reduction by the scalar, the same torsion-freeness holds
for any model of the pushout. This is useful for iterated pushouts,
where the given presentation of the final ring as a tensor product
may use a different base.
-/

public section

open CategoryTheory TensorProduct

namespace CommRingCat

universe u

variable {R A B D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  {k : A →+* D} {l : B →+* D}

section

variable {f : R →+* A} {g : R →+* B}
  (h : IsPushout (ofHom f) (ofHom g) (ofHom k) (ofHom l)) {n : ℕ}

include h in
/-- The image of an element of the left factor is regular in every pushout
if it is regular in one pushout. -/
theorem isRegular_inl_of_isPushout {S : Type u} [CommRing S]
    {a : A →+* S} {b : B →+* S}
    (t : IsPushout (ofHom f) (ofHom g) (ofHom a) (ofHom b))
    {x : A} (hr : IsRegular (a x)) : IsRegular (k x) := by
  let e := h.isoIsPushout _ _ t
  have he : e.hom.hom (k x) = a x :=
    DFunLike.congr_fun (congrArg Hom.hom (h.inl_isoIsPushout_hom _ _ t)) x
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  apply e.commRingCatIsoToRingEquiv.injective
  apply hr.left
  change k x * a = k x * b at hab
  have := congrArg e.hom.hom hab
  rw [map_mul, map_mul, he] at this
  exact this

include h in
/-- For a natural number it suffices to test regularity on any other
model of the same pushout. -/
theorem isRegular_natCast_of_isPushout {S : Type u} [CommRing S]
    {a : A →+* S} {b : B →+* S}
    (t : IsPushout (ofHom f) (ofHom g) (ofHom a) (ofHom b))
    (hr : IsRegular (n : S)) : IsRegular (n : D) := by
  simpa only [map_natCast] using isRegular_inl_of_isPushout h t (x := n)
    (by rwa [map_natCast])

include h in
/-- Regularity on the completed pushout can also be checked before completion
on an alternative presentation. -/
theorem isRegular_natCast_adicCompletion_of_isPushout {S : Type u} [CommRing S]
    {a : A →+* S} {b : B →+* S}
    (t : IsPushout (ofHom f) (ofHom g) (ofHom a) (ofHom b))
    (hr : IsRegular (n : S)) :
    IsRegular (n : AdicCompletion (Ideal.span {(n : D)}) D) := by
  simpa only [map_natCast] using (isRegular_natCast_of_isPushout h t hr).adicCompletion

end

section

variable [Algebra R A] [Algebra R B]
  (h : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R B)) (ofHom k) (ofHom l))

include h in
/-- Transport regularity of any element of the first factor from the
tensor product to a pushout model. -/
theorem isRegular_of_isPushout {x : A}
    (hr : IsRegular (algebraMap A (A ⊗[R] B) x)) : IsRegular (k x) := by
  exact isRegular_inl_of_isPushout h (isPushout_tensorProduct R A B) hr

include h in
/-- Regularity on a pushout under flatness of the second factor modulo
the chosen scalar. -/
theorem isRegular_of_flat_quotSMulTop {r : R}
    [Module.Flat (R ⧸ Ideal.span {r}) (QuotSMulTop r B)]
    (ha : IsSMulRegular A r) (hb : IsSMulRegular B r) :
    IsRegular (k (algebraMap R A r)) := by
  apply isRegular_of_isPushout h
  rw [← IsScalarTower.algebraMap_apply R A (A ⊗[R] B)]
  have hr := hb.tensorProduct_of_flat_quotSMulTop ha
  rw [← isSMulRegular_algebraMap_iff (A ⊗[R] B)] at hr
  exact isLeftRegular_iff_isRegular.mp hr.isLeftRegular

end

variable {f : R →+* A} {g : R →+* B}
  (h : IsPushout (ofHom f) (ofHom g) (ofHom k) (ofHom l)) {n : ℕ}

include h in
/-- Regularity of an integer in a pushout with explicitly specified base
homomorphisms, assuming flatness of the reduction of the second factor. -/
theorem isRegular_natCast_of_flat_quotSMulTop
    (hf : letI := g.toAlgebra
      Module.Flat (R ⧸ Ideal.span {(n : R)}) (QuotSMulTop (n : R) B))
    (ha : IsRegular (n : A)) (hb : IsRegular (n : B)) : IsRegular (n : D) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.Flat (R ⧸ Ideal.span {(n : R)}) (QuotSMulTop (n : R) B) := hf
  have h₁ : IsSMulRegular A (n : R) := by
    rw [← isSMulRegular_algebraMap_iff A, map_natCast]
    exact ha.left
  have h₂ : IsSMulRegular B (n : R) := by
    rw [← isSMulRegular_algebraMap_iff B, map_natCast]
    exact hb.left
  simpa only [map_natCast] using isRegular_of_flat_quotSMulTop (k := k) (l := l) h h₁ h₂

end CommRingCat
