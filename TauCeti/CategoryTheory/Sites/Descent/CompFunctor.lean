/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over.Post
public import TauCeti.CategoryTheory.Sites.Descent.Precomposition

/-!
# Descent relative to a presieve for the restriction along a functor

Let `q : D ⥤ C` be a functor and `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor. The
restriction of `F` along `q` is the pseudofunctor `q.op.toPseudofunctor.comp F` on `D`: its fibre
over `X : D` is the fibre of `F` over `q.obj X`, and its pullback along a morphism `g` of `D` is
the pullback of `F` along `q.map g`.

Suppose that `q` is representably flat on the slice over `S : D`, for instance that `D` has
pullbacks and `q` preserves them (`CategoryTheory.Over.representablyFlat_post`). Then descent data
for `F` relative to the image under `q` of a family of morphisms to `S` are equivalent to descent
data for the restriction relative to the family itself
(`CategoryTheory.Pseudofunctor.DescentData.isEquivalence_precomp`). So the restriction satisfies
descent of morphisms, respectively effective descent, relative to a presieve `R` on `S` if and only
if `F` does relative to the image presieve `R.map q`
(`Pseudofunctor.isPrestackFor_toPseudofunctor_comp_iff`,
`Pseudofunctor.isStackFor_toPseudofunctor_comp_iff`), with the versions for families of morphisms
`Pseudofunctor.isPrestackFor_toPseudofunctor_comp_ofArrows_iff` and
`Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff`. The corresponding statements for
Grothendieck topologies are `Pseudofunctor.isPrestack_comp_of_flat_post` and
`Pseudofunctor.isStack_comp`.

The descent data, `IsPrestackFor` and `IsStackFor` used here are Mathlib's, by Joël Riou and
Christian Merten.
-/

public section

universe t v₁ u₁ v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D] (q : D ⥤ C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : D} [RepresentablyFlat (Over.post (X := S) q)]

section

variable {ι : Type t} {X : ι → D} (f : ∀ i, X i ⟶ S)

/-- Let `q : D ⥤ C` be representably flat on the slice over `S`. The restriction
`q.op.toPseudofunctor.comp F` satisfies descent of morphisms relative to a family `f` of morphisms
to `S` if and only if `F` does relative to the image family `q.map (f i)`. -/
lemma isPrestackFor_toPseudofunctor_comp_ofArrows_iff :
    (q.op.toPseudofunctor.comp F).IsPrestackFor (Presieve.ofArrows X f) ↔
      F.IsPrestackFor (Presieve.ofArrows _ (fun i ↦ q.map (f i))) := by
  rw [isPrestackFor_ofArrows_iff, isPrestackFor_ofArrows_iff]
  let e := DescentData.toDescentDataCompPrecompIso q F f
  exact ⟨fun ⟨h⟩ ↦ ⟨.ofCompFaithful (G := DescentData.precomp q F f) (h.ofIso e.symm)⟩,
    fun ⟨h⟩ ↦ ⟨(h.comp (.ofFullyFaithful (DescentData.precomp q F f))).ofIso e⟩⟩

/-- Let `q : D ⥤ C` be representably flat on the slice over `S`. The restriction
`q.op.toPseudofunctor.comp F` has effective descent relative to a family `f` of morphisms to `S` if
and only if `F` does relative to the image family `q.map (f i)`. -/
lemma isStackFor_toPseudofunctor_comp_ofArrows_iff :
    (q.op.toPseudofunctor.comp F).IsStackFor (Presieve.ofArrows X f) ↔
      F.IsStackFor (Presieve.ofArrows _ (fun i ↦ q.map (f i))) := by
  rw [isStackFor_ofArrows_iff, isStackFor_ofArrows_iff]
  refine (Functor.isEquivalence_iff_of_iso
    (DescentData.toDescentDataCompPrecompIso q F f)).symm.trans ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact Functor.isEquivalence_of_comp_right _ (DescentData.precomp q F f)
  · exact Functor.isEquivalence_trans _ _

end

/-- Let `q : D ⥤ C` be representably flat on the slice over `S`. The restriction
`q.op.toPseudofunctor.comp F` satisfies descent of morphisms relative to a presieve `R` on `S` if
and only if `F` does relative to the image presieve `R.map q`. -/
lemma isPrestackFor_toPseudofunctor_comp_iff (R : Presieve S) :
    (q.op.toPseudofunctor.comp F).IsPrestackFor R ↔ F.IsPrestackFor (R.map q) := by
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Presieve.map_ofArrows]
  exact isPrestackFor_toPseudofunctor_comp_ofArrows_iff q F f

/-- Let `q : D ⥤ C` be representably flat on the slice over `S`. The restriction
`q.op.toPseudofunctor.comp F` has effective descent relative to a presieve `R` on `S` if and only
if `F` does relative to the image presieve `R.map q`. -/
lemma isStackFor_toPseudofunctor_comp_iff (R : Presieve S) :
    (q.op.toPseudofunctor.comp F).IsStackFor R ↔ F.IsStackFor (R.map q) := by
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Presieve.map_ofArrows]
  exact isStackFor_toPseudofunctor_comp_ofArrows_iff q F f

end CategoryTheory.Pseudofunctor
