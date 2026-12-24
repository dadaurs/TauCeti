/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.Adjunction.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Restricting stacks along functors

Let `q : D ⥤ C` be a functor and `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor. The
restriction of `F` along `q` is the pseudofunctor `q.op.toPseudofunctor.comp F` on `D`, whose fibre
over `X : D` is the fibre of `F` over `q.obj X`.

A stack restricts to a stack along a functor which preserves covers and pullbacks
(`Pseudofunctor.isStack_toPseudofunctor_comp`). Whether the restriction of `F` is a stack only
depends on `q` up to isomorphism, and restriction along a composite is iterated restriction. Hence,
if the restriction of a pseudofunctor `F` on `E` along `r : C ⥤ E` is a stack, then so is its
restriction along every functor `s : D ⥤ E` isomorphic to `q ⋙ r`, where `q` preserves covers and
pullbacks (`Pseudofunctor.isStack_toPseudofunctor_comp_of_iso`). Here `F` is not assumed to be a
stack for any topology on `E`. An example is the perfection functor `r` on quasi-compact
quasi-separated schemes over `𝔽_p` and the inclusion `q` of the perfect schemes, on which perfection
is isomorphic to the identity.

Restricting `F` and then keeping only the isomorphisms in the fibres is the same as doing this in
the opposite order (`Pseudofunctor.comp_core`). So the restriction of the fibrewise core of `F` is a
stack as soon as the restriction of `F` is (`Pseudofunctor.isStack_toPseudofunctor_comp_core`).

## Main results

* `CategoryTheory.Pseudofunctor.isStack_toPseudofunctor_comp`: a stack restricts to a stack along a
  functor which preserves covers and pullbacks.
* `CategoryTheory.Pseudofunctor.isStack_toPseudofunctor_comp_iff_of_iso`,
  `CategoryTheory.Pseudofunctor.isStack_toPseudofunctor_comp_comp_iff`: invariance under
  isomorphisms of functors, and restriction along a composite.
* `CategoryTheory.Pseudofunctor.isStack_toPseudofunctor_comp_of_iso`: the combination of these.
* `CategoryTheory.Pseudofunctor.comp_core`: the fibrewise core commutes with precomposition by a
  pseudofunctor.
* `CategoryTheory.Pseudofunctor.isStack_toPseudofunctor_comp_core`: the version for fibrewise cores.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.12, *Functoriality for stacks*.
-/

public section

universe w₁ v₂ u₂ v₁ u₁ v' w v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory Limits

section

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [IsLocallyGroupoid A] {B : Type u}
  [Bicategory.{w, v} B] [IsLocallyGroupoid B]

/-- Taking fibrewise cores commutes with precomposition by a pseudofunctor. -/
theorem comp_core (P : A ⥤ᵖ B) (F : B ⥤ᵖ Cat.{v', u'}) : (P.comp F).core = P.comp F.core := by
  -- The two sides have the same underlying prelax functor. Their unit and composition comparisons
  -- have the same underlying morphisms.
  refine hext rfl (fun X ↦ heq_of_eq ?_) fun f g ↦ heq_of_eq ?_
  · refine Iso.ext <| Cat.Hom₂.ext <| NatTrans.ext <| funext fun M ↦
      Core.hom_ext <| ((P.comp F).core_mapId_hom_app_iso_hom X M).trans ?_
    exact congrArg ((F.map₂ (P.mapId X).hom).toNatTrans.app M.of ≫ ·)
      (F.core_mapId_hom_app_iso_hom _ M).symm
  · refine Iso.ext <| Cat.Hom₂.ext <| NatTrans.ext <| funext fun M ↦
      Core.hom_ext <| ((P.comp F).core_mapComp_hom_app_iso_hom f g M).trans ?_
    exact congrArg ((F.map₂ (P.mapComp f g).hom).toNatTrans.app M.of ≫ ·)
      (F.core_mapComp_hom_app_iso_hom _ _ M).symm

end

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  {E : Type u₂} [Category.{v₂} E] {K : GrothendieckTopology D}
  {J : GrothendieckTopology C}

/-- Whether the restriction of a pseudofunctor along a functor is a stack only depends on the
functor up to isomorphism. -/
theorem isStack_toPseudofunctor_comp_iff_of_iso {q q' : D ⥤ C} (α : q ≅ q')
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    (q.op.toPseudofunctor.comp F).IsStack K ↔ (q'.op.toPseudofunctor.comp F).IsStack K :=
  isStack_iff_of_isEquivalence (F.mapNatTrans (NatIso.op α.symm).hom) fun X ↦
    (F.mapEquivalence (α.symm.app X).op.toLocEquivalence).toEquivalence.isEquivalence_functor

/-- The restriction of a pseudofunctor along a composite `q ⋙ r` is a stack if and only if the
iterated restriction, first along `r` and then along `q`, is a stack. -/
theorem isStack_toPseudofunctor_comp_comp_iff (q : D ⥤ C) (r : C ⥤ E)
    (F : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    ((q ⋙ r).op.toPseudofunctor.comp F).IsStack K ↔
      (q.op.toPseudofunctor.comp (r.op.toPseudofunctor.comp F)).IsStack K :=
  isStack_iff_of_isEquivalence (F.pullbackCompHom q.op r.op) fun _ ↦
    inferInstanceAs (𝟭 _).IsEquivalence

/-- If the restriction of `F` along a functor `q` is a stack, then so is the restriction of the
fibrewise core of `F`. -/
instance isStack_toPseudofunctor_comp_core (q : D ⥤ C) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [(q.op.toPseudofunctor.comp F).IsStack K] : (q.op.toPseudofunctor.comp F.core).IsStack K :=
  comp_core q.op.toPseudofunctor F ▸ inferInstance

variable [HasPullbacks D] {q : D ⥤ C} [PreservesLimitsOfShape WalkingCospan q]

/-- **A stack restricts to a stack** along a functor `q : D ⥤ C` which preserves covers and
pullbacks. -/
theorem isStack_toPseudofunctor_comp (hq : CoverPreserving K J q)
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) [F.IsStack J] :
    (q.op.toPseudofunctor.comp F).IsStack K :=
  .of_isStackFor fun _ R hR ↦ (F.isStackFor_toPseudofunctor_comp_iff q R.arrows).2 <|
    F.isStackFor _ <| by simpa [Sieve.generate_map_eq_functorPushforward] using hq.cover_preserve hR

/-- Let `q : D ⥤ C` be a functor which preserves covers and pullbacks, and let `s : D ⥤ E` be a
functor isomorphic to `q ⋙ r`, where `r : C ⥤ E`. If the restriction to `C` along `r` of a
pseudofunctor `F` on `E` is a stack, then so is its restriction to `D` along `s`. -/
theorem isStack_toPseudofunctor_comp_of_iso (hq : CoverPreserving K J q) {r : C ⥤ E} {s : D ⥤ E}
    (α : q ⋙ r ≅ s) (F : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{v', u'})
    [(r.op.toPseudofunctor.comp F).IsStack J] : (s.op.toPseudofunctor.comp F).IsStack K :=
  (F.isStack_toPseudofunctor_comp_iff_of_iso α).1 <|
    (F.isStack_toPseudofunctor_comp_comp_iff q r).2 <| isStack_toPseudofunctor_comp hq _

end CategoryTheory.Pseudofunctor
