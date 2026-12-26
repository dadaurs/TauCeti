/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Trivializations of a module under pullback

A trivialization of an `𝒪_X`-module `M` along a morphism of schemes `f : Y ⟶ X` is an isomorphism
`f^* M ≅ 𝒪_Y^I` from its pullback to a free module. The pullback of a free module is free
(`SheafOfModules.pullbackObjFreeIso`), so a trivialization of `M` along `f` induces a
trivialization of `M` along every morphism `g : T ⟶ X` that factors through `f`
(`AlgebraicGeometry.Scheme.Modules.pullbackIsoFreeOfCompEq`). Nothing is assumed about `f`: it may
be an open immersion, a closed immersion, or a member of any cover that trivializes `M`.

When `f` is the inclusion of an open subscheme `U` of `X`, the morphisms that factor through `f`
are those with image in `U`. So a module that is free over `U` has a free pullback along every
morphism whose image lies in `U`
(`AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_range_subset`). This is how a
trivialization over an open neighbourhood of a point is restricted to a smaller neighbourhood, or
transported to a scheme mapping into the neighbourhood.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullbackIsoFreeOfCompEq`: a trivialization of `f^* M` induces
  a trivialization of `g^* M` when `g` factors through `f`;
* `AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_range_subset`: a module that is
  free over an open subset has a free pullback along every morphism with image in that subset.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X Y T : Scheme.{u}} {M : X.Modules} {I : Type u}

/-- A trivialization of the pullback of `M` along `f` gives a trivialization of the pullback of
`M` along every morphism `g` that factors through `f`. -/
def pullbackIsoFreeOfCompEq {f : Y ⟶ X} (e : (pullback f).obj M ≅ SheafOfModules.free I)
    {h : T ⟶ Y} {g : T ⟶ X} (w : h ≫ f = g) : (pullback g).obj M ≅ SheafOfModules.free I :=
  (pullbackCongr w).symm.app M ≪≫ ((pullbackComp h f).app M).symm ≪≫ (pullback h).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I

/-- A module that is free over an open subset `U` has a free pullback along every morphism whose
image lies in `U`. -/
theorem nonempty_pullback_iso_free_of_range_subset {U : X.Opens}
    (e : (pullback U.ι).obj M ≅ SheafOfModules.free I) (g : T ⟶ X) (hg : Set.range g ⊆ U) :
    Nonempty ((pullback g).obj M ≅ SheafOfModules.free I) :=
  ⟨pullbackIsoFreeOfCompEq e (IsOpenImmersion.lift_fac U.ι g (by simpa using hg))⟩

end

end AlgebraicGeometry.Scheme.Modules
