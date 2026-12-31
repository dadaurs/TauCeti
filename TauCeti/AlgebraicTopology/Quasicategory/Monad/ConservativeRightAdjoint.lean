/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
public import TauCeti.AlgebraicTopology.Quasicategory.SplitDiagram
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonadicTensor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitExistence
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily
import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# Functors with a conservative right adjoint

Let `F : C ⟶ D` be a functor with a conservative right adjoint which preserves small colimits, for
example the functor which sends an object to the free module over an algebra. A functor `P : D ⟶ E`
which preserves realizations then preserves small colimits, if `F ≫ P` does. If in addition `F ≫ P`
preserves `κ`-compact objects, then so does `P`.

## Main definitions and results

* `SSet.HasConservativeRightAdjoint`
* `SSet.HasConservativeRightAdjoint.preservesColimitsOfSize`
* `SSet.HasConservativeRightAdjoint.isCardinalCompact_app`

## References

* J. Lurie, *Higher Algebra*, Corollary 4.2.3.7 and Proposition 4.7.3.14.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet.QCat

namespace SSet

/-- A functor which preserves small colimits preserves realizations. -/
lemma PreservesColimitsOfSize.preservesColimitsOfShapes_simplicialShape {X Y : SSet.{max w u}}
    {p : X ⟶ Y} (h : PreservesColimitsOfSize.{w, u} p) :
    PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{max w u}) p := fun _ φ hφ ↦ by
  let i : smallShape.{w, u} (SSet.uliftFunctor.{w}.obj (nerve SimplexCategoryᵒᵖ)) ≅
      simplicialShape.{max w u} := SSet.uliftFunctorCompIso.{0, w, u}.app _
  exact (isColimitCocone_map_comp_iff i.hom _).1 ((preservesColimitsOfShapes_smallShape_iff.{w, u}
    p).2 h _ _ ((isColimitCocone_map_comp_iff i.hom φ).2 hφ))

/-- The functor `F` has a conservative right adjoint which preserves small colimits. -/
@[expose]
def HasConservativeRightAdjoint {C D : QCat.{w + 1}} (F : C ⟶ D) : Prop :=
  ∃ G : D ⟶ C, Nonempty (Bicategory.Adjunction F G) ∧
    (∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), (e.map G.hom).IsEquivalence → e.IsEquivalence) ∧
      PreservesColimitsOfSize.{w, w + 1} G.hom

namespace HasConservativeRightAdjoint

section

variable {C D D' : QCat.{w + 1}} {F : C ⟶ D}

/-- The property is invariant under natural equivalences. -/
lemma of_iso (hF : HasConservativeRightAdjoint.{w} F) {F' : C ⟶ D} (i : F ≅ F') :
    HasConservativeRightAdjoint.{w} F' := by
  obtain ⟨G, ⟨adj⟩, h, hG⟩ := hF
  exact ⟨G, ⟨adj.ofIsoLeft i⟩, h, hG⟩

/-- The property is invariant under composition with equivalences. -/
lemma comp (hF : HasConservativeRightAdjoint.{w} F) {p : D ⟶ D'}
    (hp : IsCategoricalEquivalence p) : HasConservativeRightAdjoint.{w} (F ≫ p) := by
  obtain ⟨G, ⟨adj⟩, h, hG⟩ := hF
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence p).1 hp
  let a := (Bicategory.Equivalence.mkOfAdjointifyCounit e.unit e.counit).adj
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have := he.isFullyFaithful
  refine ⟨e.inv ≫ G, ⟨adj.comp a⟩, fun x y f hf ↦ ?_,
    (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 (PreservesColimitsOfShapes.comp
      (he.preservesColimitsOfShapes _)
        ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).2 hG))⟩
  exact (Edge.isEquivalence_map_iff_of_isFullyFaithful e.inv.hom f).1
    (h _ ((Edge.isEquivalence_iff_of_edge_eq rfl).1 hf))

/-- The property is invariant under precomposition with equivalences. -/
lemma comp_left {p : D' ⟶ C} (hF : HasConservativeRightAdjoint.{w} F)
    (hp : IsCategoricalEquivalence p) : HasConservativeRightAdjoint.{w} (p ≫ F) := by
  obtain ⟨G, ⟨adj⟩, h, hG⟩ := hF
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence p).1 hp
  let a := (Bicategory.Equivalence.mkOfAdjointifyCounit e.unit e.counit).adj
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have := he.isFullyFaithful
  refine ⟨G ≫ e.inv, ⟨a.comp adj⟩, fun x y f hf ↦ h f ?_,
    (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 (PreservesColimitsOfShapes.comp
      ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).2 hG)
        (he.preservesColimitsOfShapes _))⟩
  exact (Edge.isEquivalence_map_iff_of_isFullyFaithful e.inv.hom _).1
    ((Edge.isEquivalence_iff_of_edge_eq rfl).1 hf)

/-- Cancellation of an equivalence. -/
lemma of_comp {F : C ⟶ D} {p : D ⟶ D'} (hF : HasConservativeRightAdjoint.{w} (F ≫ p))
    (hp : IsCategoricalEquivalence p) : HasConservativeRightAdjoint.{w} F := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence p).1 hp
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  exact (hF.comp he).of_iso (Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso F e.unit.symm ≪≫ Bicategory.rightUnitor F)

end

/-- **Functors which preserve small colimits.** -/
theorem preservesColimitsOfSize {C D : QCat.{w + 1}} {F : C ⟶ D}
    (hF : HasConservativeRightAdjoint.{w} F) [HasColimitsOfSize.{w, w + 1} C.obj]
    [HasColimitsOfSize.{w, w + 1} D.obj] {E : SSet.{w + 1}} [E.Quasicategory] {P : D.obj ⟶ E}
    (hP : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{w + 1}) P)
    (hFP : PreservesColimitsOfSize.{w, w + 1} (F.hom ≫ P)) :
    PreservesColimitsOfSize.{w, w + 1} P := by
  obtain ⟨G, ⟨adj⟩, h, hG⟩ := hF
  refine (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1
    (adj.preservesColimitsOfShapes_of_comp_of_isBarrBeck h
      HasColimitsOfSize.hasColimitsOfShapes_simplicialShape.{w, w + 1}
      hG.preservesColimitsOfShapes_simplicialShape
      (hasColimitsOfShapes_smallShape_iff.{w, w + 1}.2 inferInstance) hP
      ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).2 hFP))

/-- **Functors which preserve compact objects.** Let `κ` be uncountable, and let `C` and `D` be
`κ`-accessible quasicategories with small colimits. If `P : D ⟶ E` preserves small colimits and
`F ≫ P` preserves `κ`-compact objects, then `P` preserves `κ`-compact objects. -/
theorem isCardinalCompact_app {κ : Cardinal.{w}} {C D : QCat.{w + 1}} {F : C ⟶ D}
    (hF : HasConservativeRightAdjoint.{w} F) (hκ' : Cardinal.aleph0 < κ)
    [IsCardinalAccessible C.obj κ] [IsCardinalAccessible D.obj κ]
    [HasColimitsOfSize.{w, w + 1} D.obj] {E : SSet.{w + 1}} [E.Quasicategory]
    [HasColimitsOfSize.{w, w + 1} E]
    (P : D.obj ⟶ E) [PreservesColimitsOfSize.{w, w + 1} P]
    (hFP : ∀ c, IsCardinalCompact c κ → IsCardinalCompact (P.app _ (F.hom.app _ c)) κ)
    (x : D.obj _⦋0⦌) (hx : IsCardinalCompact x κ) : IsCardinalCompact (P.app _ x) κ := by
  obtain ⟨G, ⟨adj⟩, h, hG⟩ := hF
  have hκ : κ.IsRegular := IsCardinalAccessible.isRegular C.obj
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : IsLocallySmall.{w} D.obj := IsCardinalAccessible.isLocallySmall κ
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1} G.hom κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} E κ
  refine (adj.isCardinalAccessible_of_isEquivalence_of_map.{w, w + 1} hκ hκ' h).2.2
    (fun y ↦ IsCardinalCompact (P.app _ y) κ) hFP (fun x y hxy H ↦ ?_)
      (fun K hK p c hp hc ↦ ?_) x hx
  · obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 hxy
    exact (he.map P).isCardinalCompact_iff.2 H
  · have := small_of_hasCardinalLT.{w, w + 1} hK
    have h := IsCardinalCompact.of_isColimit (κ := κ) hK (d := p ≫ P) hp
      (PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} P
        (Category.id_comp _) hc)
    rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h

/-- The functor itself preserves small colimits. -/
theorem preservesColimitsOfShapes_smallShape {C D : QCat.{w + 1}} {F : C ⟶ D}
    (hF : HasConservativeRightAdjoint.{w} F) :
    PreservesColimitsOfShapes smallShape.{w, w + 1} F.hom :=
  hF.choose_spec.1.some.preservesColimitsOfShapes_left _

/-- The functor itself preserves `κ`-compact objects. -/
theorem isCardinalCompact_obj {κ : Cardinal.{w}} {C D : QCat.{w + 1}} {F : C ⟶ D}
    (hF : HasConservativeRightAdjoint.{w} F) (hκ : κ.IsRegular)
    [HasColimitsOfSize.{w, w + 1} D.obj] (x : C.obj _⦋0⦌) (hx : IsCardinalCompact x κ) :
    IsCardinalCompact (F.hom.app _ x) κ := by
  obtain ⟨G, ⟨adj⟩, -, hG⟩ := hF
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1} G.hom κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D.obj κ
  exact adj.isCardinalCompact_obj x κ

end HasConservativeRightAdjoint

end SSet

end
