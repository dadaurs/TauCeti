/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections

/-!
# big monoidal
-/

public section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace Modules

variable (F G : S.Modules)

/-- The product `s ⊗ t` of global sections `s` of `h^* F` and `t` of `h^* G`, as a global section of
`h^* (F ⊗ G)`. -/
private noncomputable def pullbackTmul {T : Scheme.{u}} (h : T ⟶ S)
    (s : Γ((pullback h).obj F, ⊤)) (t : Γ((pullback h).obj G, ⊤)) :
    Γ((pullback h).obj (F ⊗ G), ⊤) :=
  (μ (pullback h) F G).app ⊤ (tmulRight _ t s)

/-- Restriction on the big site is multiplicative. -/
theorem bigSectionsRestrict_μ_app_tmulRight {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) (t : Γ((pullback T'.hom).obj G, ⊤)) :
    bigSectionsRestrict (F ⊗ G) f ((μ (pullback T'.hom) F G).app ⊤ (tmulRight _ t s)) =
      (μ (pullback T.hom) F G).app ⊤
        (tmulRight _ (bigSectionsRestrict G f t) (bigSectionsRestrict F f s)) := by
  let c : pullback T'.hom ⋙ pullback f.left ⟶ pullback T.hom :=
    (pullbackComp f.left T'.hom).hom ≫ (pullbackCongr (Over.w f)).hom
  have hc (H : S.Modules) (x : Γ((pullback T'.hom).obj H, ⊤)) : bigSectionsRestrict H f x =
      (c.app H).app ⊤ (f.left.pullbackSectionsLE _ ⊤ ⊤ le_top x) :=
    (bigSectionsRestrict_apply H f x).trans
      (congrArg _ (f.left.pullbackSectionsLE_self _ ⊤ x).symm)
  have hδ := f.left.δ_app_pullbackSectionsLE_tmulRight _ _ ⊤ le_top t s
  sorry

variable (S) in
noncomputable def bigUnit : 𝟙_ (PresheafOfModulesOfCommRing.{u} (bigStructureSheaf S).obj) ⟶
    (bigPresheafFunctor S).obj (𝟙_ S.Modules) :=
  PresheafOfModulesOfCommRing.homMk
    (fun T ↦ ε (pullback T.unop.hom ⋙ sectionsFunctor ⊤)) sorry

noncomputable def bigTensor : (show (PresheafOfModulesOfCommRing.{u} (bigStructureSheaf S).obj) from
      F.bigPresheaf) ⊗ (show (PresheafOfModulesOfCommRing.{u} (bigStructureSheaf S).obj) from
      G.bigPresheaf) ⟶ (F ⊗ G).bigPresheaf :=
  PresheafOfModulesOfCommRing.homMk
    (fun T ↦ μ (pullback T.unop.hom ⋙ sectionsFunctor ⊤) F G) sorry

end Modules

noncomputable instance : Functor.LaxMonoidal
    (D := PresheafOfModulesOfCommRing.{u} (bigStructureSheaf S).obj) (bigPresheafFunctor S) :=
  Functor.LaxMonoidal.ofTensorHom 
    (D := PresheafOfModulesOfCommRing.{u} (bigStructureSheaf S).obj) (Modules.bigUnit S)
    Modules.bigTensor
    (fun f g ↦ PresheafOfModules.hom_ext fun T ↦
        μ_natural (F := Modules.pullback T.unop.hom ⋙ Modules.sectionsFunctor ⊤) f g)
    (fun M N P ↦ PresheafOfModules.hom_ext fun T ↦
        associativity (F := Modules.pullback T.unop.hom ⋙ Modules.sectionsFunctor ⊤) M N P)
    (fun M ↦ PresheafOfModules.hom_ext fun T ↦
        left_unitality (F := Modules.pullback T.unop.hom ⋙ Modules.sectionsFunctor ⊤) M)
    (fun M ↦ PresheafOfModules.hom_ext fun T ↦
        right_unitality (F := Modules.pullback T.unop.hom ⋙ Modules.sectionsFunctor ⊤) M)

end AlgebraicGeometry.Scheme
