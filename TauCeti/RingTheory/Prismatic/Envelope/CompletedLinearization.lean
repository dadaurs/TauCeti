/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Linearization
public import TauCeti.RingTheory.Ideal.PushoutNatCast
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic

/-!
# Completed scalar extension from finite pushouts

For a semilinear map of algebra diagrams, suppose the squares of rings
are pushouts after reduction modulo every power of an integer. We show
that completing the ordinary linearization gives an isomorphism of
diagrams. No regularity or completeness assumptions on the original
rings are needed.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{u} A} {Y : C ⥤ CommAlgCat.{u} B}
  (p : ℕ) (a : X ⟶ Y ⋙ restrictScalars (algebraMap A B))

local notation "F" n:max T:max g:max =>
  Ideal.quotientMap (Ideal.span {((p ^ n : ℕ) : T)}) g Ideal.span_natCast_le_comap
local notation "Z" => X ⋙ extendScalars A B

/-- A comparison between the pushout of the finite quotients and the quotient
of the ordinary tensor product is necessarily an isomorphism. -/
theorem bijective_reduced_linearization (i : C) (n : ℕ)
    (h : IsPushout (CommRingCat.ofHom (F n B(algebraMap A B)))
      (CommRingCat.ofHom (F n(X.obj i)(algebraMap A (X.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(algebraMap B (Y.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(a.app i).hom.toRingHom))) :
    Function.Bijective (F n(Y.obj i)((diagramLinearization a).app i).hom.toRingHom) := by
  let s := CommRingCat.isPushout_quotientNatCast
    (CommRingCat.isPushout_tensorProduct A B (X.obj i)) (p ^ n)
  let t := (diagramLinearization a).app i
  let g := CommRingCat.ofHom (F n(Y.obj i)t.hom.toRingHom)
  let j := h.desc _ _ s.w
  have hl : CommRingCat.ofHom (F n((Z).obj i)Algebra.TensorProduct.includeLeftRingHom) ≫ g =
      CommRingCat.ofHom (F n(Y.obj i)(algebraMap B (Y.obj i))) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congrArg (Ideal.Quotient.mk _) (t.hom.commutes b)
  have hr : CommRingCat.ofHom (F n((Z).obj i)Algebra.TensorProduct.includeRight.toRingHom) ≫ g =
      CommRingCat.ofHom (F n(Y.obj i)(a.app i).hom.toRingHom) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) ((diagramLinearization_tmul a i 1 x).trans (one_smul B _))
  have hi : IsIso g := by
    refine ⟨j, ?_, ?_⟩
    · apply s.hom_ext
      · erw [← Category.assoc, hl, Category.comp_id]
        exact h.inl_desc _ _ _
      · erw [← Category.assoc, hr, Category.comp_id]
        exact h.inr_desc _ _ _
    · apply h.hom_ext
      · erw [← Category.assoc, h.inl_desc, Category.comp_id]
        exact hl
      · erw [← Category.assoc, h.inr_desc, Category.comp_id]
        exact hr
  exact ConcreteCategory.bijective_of_isIso g

private theorem quotient_bijective_of_eq {U V : Type*} [CommRing U] [CommRing V]
    (f : U →+* V) {I I' : Ideal U} {J J' : Ideal V} (h : I ≤ J.comap f)
    (h' : I' ≤ J'.comap f) (e : I = I') (e' : J = J')
    (hb : Function.Bijective (Ideal.quotientMap J' f h')) :
    Function.Bijective (Ideal.quotientMap J f h) := by
  subst I'
  subst J'
  exact hb

/-- Scalar extension followed by termwise completion is detected by pushouts
of the finite quotients. -/
theorem isIso_completedLinearization
    (h : ∀ (i : C) (n : ℕ), IsPushout (CommRingCat.ofHom (F n B(algebraMap A B)))
      (CommRingCat.ofHom (F n(X.obj i)(algebraMap A (X.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(algebraMap B (Y.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(a.app i).hom.toRingHom))) :
    IsIso (Functor.whiskerRight (diagramLinearization a)
      (adicCompletion B (Ideal.span {(p : B)}))) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro i
  let t := (diagramLinearization a).app i
  let J := Ideal.span {(p : B)}
  let g := (adicCompletion B J).map t
  have hg : Function.Bijective g.hom := by
    apply AdicCompletion.mapₐ_bijective
    intro n
    have he (D : CommAlgCat.{u} B) :
        J.map (algebraMap B D) ^ n = Ideal.span {((p ^ n : ℕ) : D)} := by
      unfold J
      rw [Ideal.map_span_natCast, Ideal.span_singleton_pow, Nat.cast_pow]
    exact quotient_bijective_of_eq t.hom.toRingHom _ Ideal.span_natCast_le_comap
      (he ((Z).obj i)) (he (Y.obj i)) (bijective_reduced_linearization p a i n (h i n))
  exact (isoMk (AlgEquiv.ofBijective g.hom hg)).isIso_hom

end CommAlgCat
