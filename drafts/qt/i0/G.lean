import Mathlib
open CategoryTheory
universe u
example (R : (AsSmall.{u} SimplexCategory)ᵒᵖᵒᵖ ⥤ RingCat.{u}) :
    IsGrothendieckAbelian.{u} (PresheafOfModules.{u} R) := inferInstance
example (R : SimplexCategoryᵒᵖᵒᵖ ⥤ RingCat.{0}) :
    IsGrothendieckAbelian.{0} (PresheafOfModules.{0} R) := inferInstance
example (R : SimplexCategoryᵒᵖᵒᵖ ⥤ RingCat.{u}) :
    IsGrothendieckAbelian.{u} (PresheafOfModules.{u} R) := inferInstance
