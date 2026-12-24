/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Global sections of the vector bundle of a finite projective module

For a commutative ring `A`, a finite projective `A`-module `M` is the module of global sections of
the finite locally free sheaf `M~` on `Spec A`. This file states the identification `M ≅ Γ(M~, ⊤)`
for the underlying abelian groups, naturally in `M`, with the global sections given by the presheaf
of abelian groups of a module on a scheme
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveGlobalSectionsIso`). In this form
it applies to abelian sheaves, for instance to their cohomology.
-/

public section

open CategoryTheory Opposite

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable (A : CommRingCat.{u})

/-- The isomorphism of abelian groups `M ≅ Γ(M~, ⊤)`, natural in the finite projective `A`-module
`M`, where `M~` is the finite locally free sheaf on `Spec A` attached to `M`. -/
def finiteProjectiveGlobalSectionsIso :
    (finiteProjectiveModules A).ι ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
      (finiteProjectiveEquiv A).functor ⋙ ObjectProperty.ι _ ⋙
        Scheme.Modules.toPresheaf (Spec A) ⋙ (evaluation _ _).obj (op ⊤) :=
  Functor.isoWhiskerLeft (finiteProjectiveModules A).ι
    (Functor.isoWhiskerRight tilde.toTildeΓNatIso (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) ≪≫
      Functor.isoWhiskerLeft (tilde.functor A) (moduleSpecΓFunctorCompForget₂Iso A))

/-- The isomorphism `M ≅ Γ(M~, ⊤)` sends an element of `M` to the global section of `M~` which it
defines. -/
lemma finiteProjectiveGlobalSectionsIso_hom_app_apply
    (M : (finiteProjectiveModules A).FullSubcategory) (m : M.obj) :
    dsimp% (finiteProjectiveGlobalSectionsIso A).hom.app M m =
      (tilde M.obj).moduleSpecΓAddEquiv (tilde.toOpen M.obj ⊤ m) :=
  moduleSpecΓFunctorCompForget₂Iso_hom_app_apply (tilde M.obj) (tilde.toOpen M.obj ⊤ m)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
