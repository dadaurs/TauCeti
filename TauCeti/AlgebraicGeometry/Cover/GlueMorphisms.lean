/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Glueing morphisms along a cover by open subschemes

Mathlib's `AlgebraicGeometry.Scheme.Cover.glueMorphisms` glues morphisms along an open cover of a
scheme, with the compatibility stated on the fibre products of the members of the cover. For a cover
by opens `U k` of `X` the fibre products are the intersections `U k ⊓ U m`; this file states the
glueing with the compatibility on these.

## Main results

* `AlgebraicGeometry.Scheme.existsUnique_ι_comp_eq_of_isOpenCover`: morphisms `U k ⟶ Y` that agree
  on the intersections glue to a unique morphism `X ⟶ Y`.
* `AlgebraicGeometry.Scheme.hom_ext_of_isOpenCover`: morphisms that agree on every `U k` are equal.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u w

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {K : Type w} {U : K → X.Opens}

/-- **Morphisms glue along an open cover by opens.** Morphisms from the members of an open cover of
`X` to `Y` that agree on the intersections come from a unique morphism `X ⟶ Y`. -/
theorem existsUnique_ι_comp_eq_of_isOpenCover (hU : IsOpenCover U) (g : ∀ k, (U k).toScheme ⟶ Y)
    (h : ∀ k m, X.homOfLE (inf_le_left : U k ⊓ U m ≤ U k) ≫ g k = X.homOfLE inf_le_right ≫ g m) :
    ∃! G : X ⟶ Y, ∀ k, (U k).ι ≫ G = g k := by
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  refine ⟨𝒰.glueMorphisms g fun k m ↦ ?_, fun k ↦ 𝒰.ι_glueMorphisms g _ k,
    fun G hG ↦ 𝒰.hom_ext _ _ fun k ↦ (hG k).trans (𝒰.ι_glueMorphisms g _ k).symm⟩
  let e := (isPullback_opens_inf (U k) (U m)).isoPullback
  refine (cancel_epi e.hom).1 ?_
  exact (Category.assoc _ _ _).symm.trans (((IsPullback.isoPullback_hom_fst _ =≫ g k).trans
    (h k m)).trans ((IsPullback.isoPullback_hom_snd _ =≫ g m).symm.trans (Category.assoc _ _ _)))

/-- Morphisms of schemes that agree on the members of an open cover by opens are equal. -/
theorem hom_ext_of_isOpenCover (hU : IsOpenCover U) {f g : X ⟶ Y}
    (h : ∀ k, (U k).ι ≫ f = (U k).ι ≫ g) : f = g :=
  (X.openCoverOfIsOpenCover U hU).hom_ext _ _ h

end AlgebraicGeometry.Scheme
