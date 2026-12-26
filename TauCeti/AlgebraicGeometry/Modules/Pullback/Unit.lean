/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# The restriction of a sheaf of modules along a morphism

For a morphism of schemes `g : T ⟶ S` and a sheaf of modules `M` on `S`, this file names the unit
`M ⟶ g_* g^* M` of the adjunction `g^* ⊣ g_*`, with its source and target written as `M` and
`g_* g^* M` instead of as values of composite functors (`AlgebraicGeometry.Scheme.Modules.res`), and
computes it on sections (`AlgebraicGeometry.Scheme.Modules.res_app_apply`).

For a closed immersion `g` the restriction is an epimorphism, for every sheaf of modules `M`, by
`AlgebraicGeometry.Scheme.Modules.epi_pullbackPushforwardAdjunction_unit_app`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S T : Scheme.{u}} (g : T ⟶ S)

/-- The restriction `M ⟶ g_* g^* M` along a morphism of schemes `g`: the unit of `g^* ⊣ g_*`. -/
noncomputable abbrev res (M : S.Modules) : M ⟶ (pushforward g).obj ((pullback g).obj M) :=
  (pullbackPushforwardAdjunction g).unit.app M

/-- On sections, the restriction `M ⟶ g_* g^* M` is pullback of sections along `g`. -/
lemma res_app_apply (M : S.Modules) (V : S.Opens) (s : Γ(M, V)) :
    (res g M).app V s = g.pullbackSections M V s :=
  (g.pullbackSections_apply M V s).symm

/-- The restriction `M ⟶ g_* g^* M` is natural in `M`. -/
@[reassoc]
lemma res_naturality {M N : S.Modules} (a : M ⟶ N) :
    a ≫ res g N = res g M ≫ (pushforward g).map ((pullback g).map a) :=
  (pullbackPushforwardAdjunction g).unit.naturality a

end AlgebraicGeometry.Scheme.Modules
