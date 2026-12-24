/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Fibrewise cores of composite pseudofunctors

The fibrewise core of a category-valued pseudofunctor commutes with precomposition: the core of
`P.comp F` is `P.comp F.core`
(`CategoryTheory.Pseudofunctor.comp_core`). In particular, restricting a family of categories along
a functor of the base and then keeping only the isomorphisms in the fibres is the same as doing this
in the opposite order.
-/

public section

universe w₁ v₁ u₁ v' u' w v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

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

end CategoryTheory.Pseudofunctor
