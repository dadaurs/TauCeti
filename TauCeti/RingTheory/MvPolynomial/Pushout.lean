/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial generators after a pushout of rings

Taking the images of an arbitrary family of algebra generators gives algebra generators over
the new base. We work with the categorical pushout so that no specific choices of algebra
structures on the target or of tensor product identifications are needed.
-/

public section

open CategoryTheory MvPolynomial

universe u

variable {A B R S σ : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra B S] {s : σ → R}

/-- Generators over the base remain generators after pushout. The range of the new evaluation
contains the images of both maps into the pushout, hence is the whole target. -/
theorem MvPolynomial.surjective_aeval_of_isPushout {f : A →+* B} {k : R →+* S}
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S)))
    (hs : Function.Surjective (aeval (R := A) s)) :
    Function.Surjective (aeval (R := B) (k ∘ s)) := by
  have he (a : A) : k (algebraMap A R a) = algebraMap B S (f a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp.w) a
  let D := (aeval (R := B) (k ∘ s)).range
  have hk (r : R) : k r ∈ D := by
    obtain ⟨z, rfl⟩ := hs r
    induction z using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, he]
      exact D.algebraMap_mem _
    | add x y hx hy =>
      rw [map_add, map_add]
      exact D.add_mem hx hy
    | mul_X x i hx =>
      rw [map_mul, map_mul, aeval_X]
      exact D.mul_mem hx ⟨X i, aeval_X _ i⟩
  let l := CommRingCat.ofHom (k.codRestrict D hk)
  let r := CommRingCat.ofHom (algebraMap B D)
  have e : CommRingCat.ofHom (algebraMap A R) ≫ l = CommRingCat.ofHom f ≫ r :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ Subtype.ext (he a))
  have h : hp.desc l r e ≫ CommRingCat.ofHom D.val.toRingHom = 𝟙 _ := by
    apply hp.hom_ext
    · rw [← Category.assoc, hp.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, hp.inr_desc, Category.comp_id]
      rfl
  intro x
  have hx : ((hp.desc l r e).hom x).val = x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x
  exact hx ▸ ((hp.desc l r e).hom x).property
