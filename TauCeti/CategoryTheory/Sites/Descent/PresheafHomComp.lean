/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# The presheaves of morphisms of a restricted pseudofunctor

Let `q : D ⥤ C` be a functor and `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor. The restriction
`q.op.toPseudofunctor.comp F` of `F` along `q` has the fibres of `F` over the objects `q.obj S`, and
its pullback along a morphism `g` of `D` is that of `F` along `q.map g`. For `M` and `N` in the
fibre over `S : D`, the presheaf of morphisms `T ↦ Hom(M|_T, N|_T)` on `Over S` attached to the
restriction is therefore the presheaf of morphisms on `Over (q.obj S)` attached to `F`, restricted
along `Over.post q : Over S ⥤ Over (q.obj S)`
(`CategoryTheory.Pseudofunctor.presheafHomCompIso`).

The presheaves of morphisms are Mathlib's `CategoryTheory.Pseudofunctor.presheafHom`, by Joël Riou
and Christian Merten.
-/

public section

open CategoryTheory Opposite Bicategory

universe v₁ v₂ v' u₁ u₂ u'

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] (q : D ⥤ C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The presheaf of morphisms from `M` to `N` for the restriction `q.op.toPseudofunctor.comp F` is
the presheaf of morphisms for `F`, restricted along `Over.post q`. The components of the
isomorphism are identities. -/
def presheafHomCompIso {S : D} (M N : F.obj (.mk (op (q.obj S)))) :
    (q.op.toPseudofunctor.comp F).presheafHom (S := S) M N ≅
      (Over.post (X := S) q).op ⋙ F.presheafHom (S := q.obj S) M N :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {T₁ T₂} f ↦ by
    ext φ
    exact LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp q (F := F) φ f.unop.left
      T₂.unop.hom T₂.unop.hom (Over.w f.unop) (Over.w f.unop)

/-- The isomorphism `presheafHomCompIso` is the identity on morphisms: a morphism between the
pullbacks of `M` and `N` for the restriction of `F` along `q` is one for `F`. -/
-- The source and the target of the isomorphism agree at `T` by definition, but not reducibly. So
-- the lemma is stated for elements, and not as an equality with an identity morphism.
@[simp]
lemma presheafHomCompIso_hom_app_apply {S : D} (M N : F.obj (.mk (op (q.obj S)))) (T : (Over S)ᵒᵖ)
    (φ : ((q.op.toPseudofunctor.comp F).presheafHom (S := S) M N).obj T) :
    dsimp% (presheafHomCompIso q F M N).hom.app T φ = φ :=
  (rfl)

/-- The inverse of `presheafHomCompIso` is the identity on morphisms. -/
@[simp]
lemma presheafHomCompIso_inv_app_apply {S : D} (M N : F.obj (.mk (op (q.obj S)))) (T : (Over S)ᵒᵖ)
    (φ : ((Over.post (X := S) q).op ⋙ F.presheafHom (S := q.obj S) M N).obj T) :
    dsimp% (presheafHomCompIso q F M N).inv.app T φ = φ :=
  (rfl)

end CategoryTheory.Pseudofunctor
