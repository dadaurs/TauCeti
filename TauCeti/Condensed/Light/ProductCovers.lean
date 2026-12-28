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

/-- Products with light profinite sets preserve finite disjoint unions. -/
theorem nonempty_isColimit_partialProduct {I : Type} [Finite I] {T : I → LightProfinite.{u}}
    (c : Cofan T) (hc : IsColimit c) :
    Nonempty (IsColimit (Cofan.mk ((partialProduct R i).obj c.pt)
      fun k ↦ (partialProduct R i).map (c.inj k))) := by
  have h (k : Discrete I) := (equifibered_partialProductπ R i (c.ι.app k))
  obtain ⟨h'⟩ := FinitaryPreExtensive.isUniversal_finiteCoproducts hc
    ((partialProduct R i).mapCocone c) (Functor.whiskerLeft _ (partialProductπ R i))
    ((partialProductπ R i).app c.pt) (by
      ext k : 2
      exact ((partialProductπ R i).naturality (c.ι.app k)).symm)
    ((equifibered_partialProductπ R i).whiskerLeft _) h
  exact ⟨(IsColimit.precomposeHomEquiv
    (Discrete.natIso fun k ↦ Iso.refl ((partialProduct R i).obj (T k.as))) _ (h'.ofIsoColimit
      (Cocone.ext (Iso.refl _))))⟩

/-- The underlying set of a light profinite set is the set of its maps from the point. -/
instance : PreservesLimits (forget LightProfinite.{u}) :=
  let e (X : LightProfinite.{u}) : (LightProfinite.of PUnit.{u + 1} ⟶ X) ≃ X :=
    { toFun f := f PUnit.unit
      invFun x := CompHausLike.ofHom _ (.const _ x)
      left_inv _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      right_inv _ := rfl }
  preservesLimits_of_natIso (F := coyoneda.obj (op (LightProfinite.of PUnit.{u + 1})))
    (NatIso.ofComponents (fun X ↦ (e X).toIso) fun _ ↦ rfl)

/-- Products with light profinite sets preserve hypercovers. -/
theorem IsHypercover.partialProduct {X : SimplicialObject.Augmented LightProfinite.{u}}
    (hX : IsHypercover X) : IsHypercover (((SimplicialObject.Augmented.whiskering _ _).obj
      (TauCeti.partialProduct R i)).obj X) := by
  let F := forget LightProfinite.{u}
  let α := partialProductπ R i
  let W := (SimplicialObject.Augmented.whiskering _ _).obj F
  have h : IsPullback (Functor.whiskerRight (Functor.whiskerLeft X.left α) F)
      (W.obj (((SimplicialObject.Augmented.whiskering _ _).obj
        (TauCeti.partialProduct R i)).obj X)).hom (W.obj X).hom
      ((SimplicialObject.const (Type u)).map (F.map (α.app X.right))) :=
    IsPullback.of_forall_isPullback_app fun n ↦
      ((equifibered_partialProductπ R i (X.hom.app n)).map F).flip
  rw [isHypercover_iff] at hX ⊢
  exact fun n ↦ @IsPullback.hasLiftingProperty _ _ _ _ _ _ _ _ _ _ h _ _ _ (hX n)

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
