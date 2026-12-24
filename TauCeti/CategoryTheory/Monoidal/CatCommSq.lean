/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Horizontal inverses of monoidal 2-commutative squares

Consider a square of functors between monoidal categories
```
C₁ --T--> C₂
|         |
L         R
v         v
C₃ --B--> C₄
```
which commutes up to an isomorphism `T ⋙ R ≅ L ⋙ B`, and suppose that `T` and `B` are
equivalences. Mathlib's `CategoryTheory.CatCommSq.hInv` is the induced square, given by an
isomorphism `T.inverse ⋙ L ≅ R ⋙ B.inverse`. If the functors, the two equivalences and the given
isomorphism are monoidal, then the induced isomorphism is monoidal.

## Main results

* `CategoryTheory.CatCommSq.isMonoidal_hInv_iso_hom`: the induced isomorphism is monoidal.
-/

public section

namespace CategoryTheory.CatCommSq

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃] [MonoidalCategory C₄]
  (T : C₁ ≌ C₂) (L : C₁ ⥤ C₃) (R : C₂ ⥤ C₄) (B : C₃ ≌ C₄)
  [T.functor.Monoidal] [T.inverse.Monoidal] [T.IsMonoidal]
  [B.functor.Monoidal] [B.inverse.Monoidal] [B.IsMonoidal] [L.Monoidal] [R.Monoidal]

/-- If the isomorphism of a 2-commutative square of strong monoidal functors is monoidal and its
horizontal functors are monoidal equivalences, then the isomorphism of the square formed by the
inverses of these equivalences is monoidal. -/
instance isMonoidal_hInv_iso_hom (s : CatCommSq T.functor L R B.functor)
    [hs : NatTrans.IsMonoidal s.iso.hom] : NatTrans.IsMonoidal (hInv T L R B s).iso.hom := by
  have : NatTrans.IsMonoidal T.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal T.counit)
  have : NatTrans.IsMonoidal B.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal B.unit)
  unfold hInv
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

end CategoryTheory.CatCommSq
