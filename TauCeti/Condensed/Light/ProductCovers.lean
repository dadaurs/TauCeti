/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ProductContinuity
public import TauCeti.Condensed.Light.Hypersheaf
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.Topology.Category.LightProfinite.Limits

/-!
# Products of light profinite sets and covers

For light profinite sets `R j`, the functor `T ↦ T × ∏ j, R j` takes finite disjoint unions to
finite disjoint unions and hypercovers to hypercovers. Both statements follow from the fact that
the projection `T × ∏ j, R j ⟶ T` is a cartesian natural transformation: finite disjoint unions are
universal, and hypercovers are stable under base change.

## Main results

* `LightProfinite.nonempty_isColimit_of_equifibered`, `LightProfinite.IsHypercover.of_equifibered`:
  finite disjoint unions and hypercovers are stable under base change.
* `LightProfinite.nonempty_isColimit_partialProduct`: disjoint unions.
* `LightProfinite.IsHypercover.partialProduct`: hypercovers.
* `LightProfinite.exists_coverCones_partialProduct`: both, for the cones that define light condensed
  objects.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
-/

public section

universe v u

open CategoryTheory Limits Opposite Simplicial SSet TauCeti

namespace LightProfinite

variable {S : Type} [Finite S] [DecidableEq S] (R : S → LightProfinite.{u}) (i : S)

/-- **Finite disjoint unions are universal.** Let `α : F ⟶ G` be a cartesian natural transformation
between functors to light profinite sets. If `G` takes a finite cofan to a disjoint union, then so
does `F`. -/
theorem nonempty_isColimit_of_equifibered {A : Type*} [Category* A] {F G : A ⥤ LightProfinite.{u}}
    {α : F ⟶ G} (hα : α.Equifibered) {I : Type} [Finite I] {T : I → A} (c : Cofan T)
    (hc : IsColimit (Cofan.mk (G.obj c.pt) fun k ↦ G.map (c.inj k))) :
    Nonempty (IsColimit (Cofan.mk (F.obj c.pt) fun k ↦ F.map (c.inj k))) :=
  FinitaryPreExtensive.isUniversal_finiteCoproducts hc _ (Discrete.natTrans fun k ↦ α.app (T k.as))
    (α.app c.pt) (by
      ext k : 2
      exact (α.naturality (c.inj k.as)).symm)
    (.of_discrete _) fun k ↦ hα (c.inj k.as)

/-- Products with light profinite sets preserve finite disjoint unions. -/
theorem nonempty_isColimit_partialProduct {I : Type} [Finite I] {T : I → LightProfinite.{u}}
    (c : Cofan T) (hc : IsColimit c) :
    Nonempty (IsColimit (Cofan.mk ((partialProduct R i).obj c.pt)
      fun k ↦ (partialProduct R i).map (c.inj k))) :=
  nonempty_isColimit_of_equifibered (equifibered_partialProductπ R i) c
    (hc.ofIsoColimit (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _))

/-- The underlying set of a light profinite set is the set of its maps from the point. -/
instance : PreservesLimits (forget LightProfinite.{u}) :=
  let e (X : LightProfinite.{u}) : (LightProfinite.of PUnit.{u + 1} ⟶ X) ≃ X :=
    { toFun f := f PUnit.unit
      invFun x := CompHausLike.ofHom _ (.const _ x)
      left_inv _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      right_inv _ := rfl }
  preservesLimits_of_natIso (F := coyoneda.obj (op (LightProfinite.of PUnit.{u + 1})))
    (NatIso.ofComponents (fun X ↦ (e X).toIso) fun _ ↦ rfl)

/-- **Hypercovers are stable under base change.** Let `α : F ⟶ G` be a cartesian natural
transformation between functors to light profinite sets. If `G` takes an augmented simplicial object
to a hypercover, then so does `F`. -/
theorem IsHypercover.of_equifibered {A : Type*} [Category* A] {F G : A ⥤ LightProfinite.{u}}
    {α : F ⟶ G} (hα : α.Equifibered) {X : SimplicialObject.Augmented A}
    (hX : IsHypercover (((SimplicialObject.Augmented.whiskering _ _).obj G).obj X)) :
    IsHypercover (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X) := by
  let U := forget LightProfinite.{u}
  let W := (SimplicialObject.Augmented.whiskering _ _).obj U
  have h : IsPullback (Functor.whiskerRight (Functor.whiskerLeft X.left α) U)
      (W.obj (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)).hom
      (W.obj (((SimplicialObject.Augmented.whiskering _ _).obj G).obj X)).hom
      ((SimplicialObject.const (Type u)).map (U.map (α.app X.right))) :=
    IsPullback.of_forall_isPullback_app fun n ↦ ((hα (X.hom.app n)).map U).flip
  rw [isHypercover_iff] at hX ⊢
  exact fun n ↦ @IsPullback.hasLiftingProperty _ _ _ _ _ _ _ _ _ _ h _ _ _ (hX n)

/-- Products with light profinite sets preserve hypercovers. -/
theorem IsHypercover.partialProduct {X : SimplicialObject.Augmented LightProfinite.{u}}
    (hX : IsHypercover X) : IsHypercover (((SimplicialObject.Augmented.whiskering _ _).obj
      (TauCeti.partialProduct R i)).obj X) :=
  .of_equifibered (equifibered_partialProductπ R i) hX

/-- **Products with light profinite sets preserve the cones that define light condensed objects.**
-/
theorem exists_coverCones_partialProduct ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ) :
    ∀ e ∈ coverCones q, ∃ q' : J ⟶ nerve LightProfinite.{u}ᵒᵖ, ∃ e' ∈ coverCones q',
      (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R i).op := by
  rintro e (h | h)
  · obtain ⟨c, hc⟩ := h
    obtain ⟨hc'⟩ := nonempty_isColimit_partialProduct R i c hc
    refine ⟨_, _, .inl (.mk _ hc'), nerve.objEquiv_coneVertex_comp _ _ _ ?_ rfl fun _ ↦ HEq.rfl⟩
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
    rintro ⟨⟨k⟩⟩ ⟨⟨_⟩⟩ ⟨⟨⟨_⟩⟩⟩
    exact heq_of_eq ((partialProduct R i).op.map_id _).symm
  · obtain ⟨X, hX⟩ := h
    exact ⟨_, _, .inr (.mk _ (hX.partialProduct R i)),
      nerve.objEquiv_coneVertex_comp _ _ _ rfl rfl fun _ ↦ HEq.rfl⟩

end LightProfinite

end
