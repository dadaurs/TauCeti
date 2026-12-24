/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq

/-!
# Horizontal inverses of 2-commutative squares

Let `T : C₁ ≌ C₂` and `B : C₃ ≌ C₄` be equivalences, let `L : C₁ ⥤ C₃` and `R : C₂ ⥤ C₄` be
functors and let `α : T.functor ⋙ R ≅ L ⋙ B.functor` be an isomorphism. Mathlib's
`CategoryTheory.CatCommSq.hInv` constructs from `α` an isomorphism
`β : T.inverse ⋙ L ≅ R ⋙ B.inverse` as a composite of units, counits and the inverse of `α`. This
file characterizes `β` by its image under `B.functor`.

## Main results

* `CategoryTheory.CatCommSq.map_hInv_iso_hom_app_comp_counitIso_hom_app`: up to the counits of `T`
  and `B`, the image of `β` under `B.functor` is the inverse of `α`.
-/

public section

namespace CategoryTheory.CatCommSq

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  (T : C₁ ≌ C₂) (L : C₁ ⥤ C₃) (R : C₂ ⥤ C₄) (B : C₃ ≌ C₄)

/-- Up to the counits of the horizontal equivalences `T` and `B`, the image under `B.functor` of the
isomorphism of the horizontal inverse of a 2-commutative square is the inverse of the isomorphism of
the square. As `B.functor` is faithful, this determines the former isomorphism. -/
@[reassoc]
theorem map_hInv_iso_hom_app_comp_counitIso_hom_app (s : CatCommSq T.functor L R B.functor)
    (X : C₂) :
    B.functor.map ((hInv T L R B s).iso.hom.app X) ≫ B.counitIso.hom.app (R.obj X) =
      s.iso.inv.app (T.inverse.obj X) ≫ R.map (T.counitIso.hom.app X) := by
  simp

end CategoryTheory.CatCommSq
