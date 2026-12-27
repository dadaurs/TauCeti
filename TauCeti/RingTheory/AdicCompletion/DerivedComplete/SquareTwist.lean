/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Square
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Coextend

/-!
# Twisting one side of a completed scalar extension square

For a completed tensor square `B = A ⊗̂[R] S`, maps out of `B` with
the scalar action twisted by an endomorphism of `A` are determined by
their values on products of elements from `S` and `A`. Coextension
of scalars reduces the assertion to the untwisted universal property.
-/

public noncomputable section

open CategoryTheory ModuleCat

universe w u

namespace TauCeti.IsCompleteSquare

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {k : R →+* S} {f : A →+* B}
  {I : Ideal A} {h : f.comp i = j.comp k} (hs : IsCompleteSquare I h)
  {φ : A →+* A} {Z : ModuleCat.{u} A}

/-- Currying an additive map with the twisted scalar law. -/
def curry (g : B →+ Z) (hg : ∀ a b, g (f (φ a) * b) = a • g b) :
    viaRing f →ₗ[A] (coextendScalars φ).obj Z where
  toFun b := (CoextendScalars.equiv φ Z).symm
    { toFun := fun a ↦ g (f a * (@id B b))
      map_add' := fun a a' ↦ by
        change g (f ((@id A a) + (@id A a')) * (@id B b)) = _
        rw [map_add, add_mul, map_add]
        rfl
      map_smul' := fun a a' ↦ by
        change g (f (φ a * (@id A a')) * (@id B b)) = a • g (f a' * (@id B b))
        erw [map_mul f, mul_assoc, hg]
        rfl }
  map_add' b b' := by
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro a
    change g (f a * ((@id B b) + (@id B b'))) = g (f a * (@id B b)) + g (f a * (@id B b'))
    rw [mul_add, map_add]
  map_smul' a b := by
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro x
    change g (f x * (f a * (@id B b))) = g (f ((@id A x) * a) * (@id B b))
    erw [map_mul f, mul_assoc]
    rfl

theorem curry_apply (g : B →+ Z) (hg : ∀ a b, g (f (φ a) * b) = a • g b)
    (b : B) (a : A) : curry g hg b a = g (f a * b) := by rfl

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] (hr : I ≤ (I.map φ).radical)
  (hz : IsDerivedComplete I Z)

include hs hr hz in
/-- Uniqueness for maps obeying the twisted scalar law. -/
theorem ext_twist (g g' : B →+ Z) (hg : ∀ a b, g (f (φ a) * b) = a • g b)
    (hg' : ∀ a b, g' (f (φ a) * b) = a • g' b)
    (he : ∀ (s : S) (a : A), g (f a * j s) = g' (f a * j s)) : g = g' := by
  have hw : IsDerivedComplete I ((coextendScalars φ).obj Z) :=
    IsDerivedComplete.coextend_of_le_radical φ hr hz
  have hh : curry g hg = curry g' hg' := by
    apply hs.ext hw
    intro s
    apply CoextendScalars.ext
    exact LinearMap.ext fun a ↦ he s a
  ext b
  have he' : curry g hg b (1 : A) = curry g' hg' b (1 : A) := by rw [hh]
  simpa only [curry_apply, map_one, one_mul] using he'

include hs hr hz in
/-- Existence for a pairing linear in the twisted variable and balanced
over the original base. -/
theorem lift_twist (l : S →+ (viaRing φ →ₗ[A] Z))
    (hl : ∀ r s (x : A), l (k r * s) x = l s ((x : A) * i r)) :
    ∃ g : B →+ Z, (∀ a b, g (f (φ a) * b) = a • g b) ∧
      ∀ (s : S) (x : A), g (f x * j s) = l s x := by
  let E := CoextendScalars.equiv φ Z
  let p : S →+ (coextendScalars φ).obj Z := E.symm.toAddMonoidHom.comp l
  have hp : ∀ r s, p (k r * s) = i r • p s := by
    intro r s
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro x
    exact hl r s x
  have hw : IsDerivedComplete I ((coextendScalars φ).obj Z) :=
    IsDerivedComplete.coextend_of_le_radical φ hr hz
  obtain ⟨v, hv⟩ := hs.lift hw p hp
  let g : B →+ Z :=
    { toFun := fun b ↦ v b (1 : A)
      map_zero' := by
        change v (0 : viaRing f) (1 : A) = 0
        rw [map_zero]
        rfl
      map_add' := fun b b' ↦ by
        change v ((show viaRing f from b) + (show viaRing f from b')) (1 : A) = _
        rw [map_add]
        rfl }
  have he (x : A) (b : B) : g (f x * b) = v b x := by
    change v (x • (show viaRing f from b)) (1 : A) = _
    rw [map_smul, CoextendScalars.smul_apply, one_mul]
  refine ⟨g, fun a b ↦ (he (φ a) b).trans ?_, fun s x ↦ (he x (j s)).trans ?_⟩
  · have hh := map_smul (E (v b)) a (show viaRing φ from (1 : A))
    change v b (φ a * 1) = a • g b at hh
    exact (congrArg (fun x : A ↦ v b x) (mul_one (φ a)).symm).trans hh
  · rw [hv]
    rfl

end TauCeti.IsCompleteSquare
