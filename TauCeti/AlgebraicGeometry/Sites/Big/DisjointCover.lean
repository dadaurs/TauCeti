/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over

import TauCeti.CategoryTheory.Sites.DisjointCover

/-!
# Sections on a disjoint union in a big site

Let `J` be a topology on schemes finer than the Zariski topology, such as the étale, fppf or fpqc
topology, and `S` a scheme. For every sheaf on the big site `J.over S`, restriction to the members
of a disjoint union of `S`-schemes exhibits its sections on the union as the product of its
sections on the members (`AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`): the members form
a Zariski cover of the union, and the overlaps of distinct members are empty, so
`CategoryTheory.Sheaf.isLimitSectionsOfDisjoint` applies. The small étale case is
`AlgebraicGeometry.Scheme.Etale.isLimitSectionsDisjointCover`.

## Main declarations

* `AlgebraicGeometry.Scheme.sigmaOver`: the disjoint union of a family of `S`-schemes.
* `AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`: the sections of a sheaf on `J.over S` over
  a disjoint union of `S`-schemes are the product of its sections over the members.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}} {ι : Type*} [Small.{u} ι] (V : ι → Over S)

/-- The disjoint union, over `S`, of a family of `S`-schemes: the coproduct `∐ (V i).left` of the
underlying schemes, with the structure morphism induced by those of the `V i`. -/
abbrev sigmaOver : Over S :=
  Over.mk (Sigma.desc fun i ↦ (V i).hom)

/-- The inclusion of a member of a family of `S`-schemes into its disjoint union. -/
abbrev sigmaOverι (i : ι) : V i ⟶ sigmaOver V :=
  Over.homMk (Sigma.ι (fun i ↦ (V i).left) i)

/-- **Sections on a disjoint union.** For a topology `J` on schemes finer than the Zariski
topology, restriction to the members of a disjoint union of `S`-schemes exhibits the sections of a
sheaf on `J.over S` as a product. -/
def isLimitSectionsSigmaOver {J : GrothendieckTopology Scheme.{u}} (hZ : zariskiTopology ≤ J)
    {A : Type*} [Category* A] (G : Sheaf (J.over S) A) :
    IsLimit (Fan.mk (G.obj.obj (op (sigmaOver V))) fun i ↦ G.obj.map (sigmaOverι V i).op) := by
  have (i : ι) : Mono (sigmaOverι V i) :=
    have : Mono (sigmaOverι V i).left := inferInstanceAs (Mono (Sigma.ι (fun i ↦ (V i).left) i))
    Over.mono_of_mono_left _
  refine G.isLimitSectionsOfDisjoint _ ?_ fun i j hij W a b e ↦ ?_
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hZ _ (sigmaOpenCover fun i ↦ (V i).left).mem_grothendieckTopology
  · have : IsEmpty W.left := isEmpty_of_commSq_sigmaι_of_ne
      ⟨show a.left ≫ Sigma.ι (fun i ↦ (V i).left) i = b.left ≫ Sigma.ι (fun i ↦ (V i).left) j from
        congrArg CommaMorphism.left e⟩ hij
    rw [GrothendieckTopology.mem_over_iff, OrderIso.map_bot]
    exact hZ _ (bot_mem_grothendieckTopology _)

end AlgebraicGeometry.Scheme
