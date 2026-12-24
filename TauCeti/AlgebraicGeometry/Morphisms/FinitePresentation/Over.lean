/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# The category of finitely presented schemes over a base

A morphism of schemes is of finite presentation when it is locally of finite presentation,
quasi-compact and quasi-separated. For a scheme `S`, this file defines the category
`S.FinitePresentation` of schemes of finite presentation over `S`, with all morphisms over `S`.

Morphisms of finite presentation are stable under composition and base change, and every morphism
over `S` between two schemes of finite presentation over `S` is of finite presentation
(`AlgebraicGeometry.Scheme.FinitePresentation.prop_left`). Hence `S.FinitePresentation` has
pullbacks, and the forgetful functor to schemes over `S` preserves them. Both are found by
instance resolution.

## References

* The Stacks Project, Tags 01TO and 02FV.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Morphisms of finite presentation, that is, quasi-compact quasi-separated morphisms locally of
finite presentation, are stable under base change. -/
instance : MorphismProperty.IsStableUnderBaseChange
    (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated :
      MorphismProperty Scheme.{u}) :=
  have := MorphismProperty.IsStableUnderBaseChange.inf
    (P := @LocallyOfFinitePresentation.{u}) (Q := @QuasiCompact.{u})
  .inf (Q := @QuasiSeparated)

/-- Morphisms of finite presentation are stable under composition. -/
instance : MorphismProperty.IsStableUnderComposition
    (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated :
      MorphismProperty Scheme.{u}) :=
  have := MorphismProperty.IsStableUnderComposition.inf
    (P := @LocallyOfFinitePresentation.{u}) (Q := @QuasiCompact.{u})
  .inf (Q := @QuasiSeparated)

/-- If `f ≫ g` and `g` are of finite presentation, then so is `f`. -/
instance : MorphismProperty.HasOfPostcompProperty
    (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated : MorphismProperty Scheme.{u})
    (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated) where
  of_postcomp f g := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦
    ⟨⟨locallyOfFinitePresentation_of_comp f g, .of_comp f g⟩, .of_comp f g⟩

namespace Scheme

/-- The category of schemes of finite presentation over `S`: the full subcategory of the schemes
over `S` whose structure morphism is locally of finite presentation, quasi-compact and
quasi-separated. -/
protected abbrev FinitePresentation (S : Scheme.{u}) :=
  (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated :
    MorphismProperty Scheme.{u}).Over ⊤ S

namespace FinitePresentation

variable {S : Scheme.{u}}

instance (X : S.FinitePresentation) : LocallyOfFinitePresentation X.hom := X.prop.1.1

instance (X : S.FinitePresentation) : QuasiCompact X.hom := X.prop.1.2

instance (X : S.FinitePresentation) : QuasiSeparated X.hom := X.prop.2

/-- A scheme of finite presentation over `S`, given by its structure morphism. -/
abbrev mk {X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] : S.FinitePresentation :=
  MorphismProperty.Over.mk ⊤ f ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- **A morphism over `S` between schemes of finite presentation over `S` is of finite
presentation.** -/
theorem prop_left {X Y : S.FinitePresentation} (f : X ⟶ Y) :
    LocallyOfFinitePresentation f.left ∧ QuasiCompact f.left ∧ QuasiSeparated f.left := by
  have h := MorphismProperty.of_postcomp
    (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated : MorphismProperty Scheme.{u})
    f.left Y.hom Y.prop (MorphismProperty.Over.w f ▸ X.prop)
  exact ⟨h.1.1, h.1.2, h.2⟩

end FinitePresentation

end Scheme

end AlgebraicGeometry
