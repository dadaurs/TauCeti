/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableOperators
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OperatorQuasiInverse
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer

/-!
# Presentable quasicategories and their compact objects, monoidally

Let `κ` be a regular cardinal. The quasicategory `PresentableTensor κ` over finite pointed sets has
as objects the finite sequences of `κ`-presentable quasicategories, and as morphisms the functors of
several variables which preserve small colimits in each variable and `κ`-compact objects. Passage
to the full subcategories of `κ`-compact objects is a map to `RexTensor κ`. We show that it has a
quasi-inverse over finite pointed sets, and that the latter defines a map of `∞`-operads to the
`∞`-operad of all functors of several variables which preserve small colimits in each variable. So
commutative algebras in `RexTensor κ` can be realized by functors between presentable
quasicategories.

## Main definitions

* `SSet.PresentableTensor κ`, with its projection `SSet.PresentableTensor.proj κ`.
* `SSet.PresentableTensor.toRexTensor κ`: passage to `κ`-compact objects.
* `SSet.PresentableTensor.ι κ`: the inclusion into all functors which preserve small colimits.

## Main results

* `SSet.PresentableTensor.exists_quasiInverse`: the Gabriel–Ulmer duality, monoidally.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.10.
* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

open QCat

namespace PresentableTensor

variable (κ : Cardinal.{w})

instance : MultilinearOperators.IsLinearPart smallShape.{w, u} (objects.{w, u} κ)
    (cardinalPresentableObjects.{w, u} κ) preservesSmallColimits.{w, max w u} where
  of_prop {X} hX := ⟨X.property, hX⟩
  exists_prop hX := hX
  functor_iff _ _ f := (preservesSmallColimits_iff.{w, u} f).trans
    (preservesColimitsOfShapes_smallShape_iff f.hom).symm

end PresentableTensor

/-- The quasicategory over finite pointed sets of the `κ`-presentable quasicategories and the
functors of several variables which preserve small colimits in each variable and `κ`-compact
objects. -/
noncomputable abbrev PresentableTensor (κ : Cardinal.{w}) : SSet.{max w u + 1} :=
  SimplicialNerve (WideSubcategory (PresentableTensor.compactRestriction.{w, u} κ).preserving)

namespace PresentableTensor

variable (κ : Cardinal.{w})

/-- The inclusion into the quasicategory of all functors of several variables which preserve small
colimits in each variable. -/
noncomputable abbrev ι : PresentableTensor.{w, u} κ ⟶
    SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)) :=
  simplicialNerveMap (WideSubcategory.simplicialInclusion
    (compactRestriction.{w, u} κ).preserving)

/-- The projection to finite pointed sets. -/
noncomputable abbrev proj : PresentableTensor.{w, u} κ ⟶ nerve FinPointed.{max w u + 1} :=
  ι κ ≫ projection (MultilinearOperators.toFinPointed smallShape.{w, u} (objects.{w, u} κ))

/-- Passage to the full subcategories of `κ`-compact objects. -/
noncomputable abbrev toRexTensor : PresentableTensor.{w, u} κ ⟶ RexTensor.{w, u} κ :=
  simplicialNerveMap (compactRestriction.{w, u} κ).restriction

lemma toRexTensor_proj : toRexTensor κ ≫ RexTensor.proj κ = proj.{w, u} κ :=
  OperatorRestriction.simplicialNerveMap_restriction_projection
    (compactRestriction.{w, u} κ)

variable {κ}

private lemma inert_hom_of_eq {σ τ : ComposableArrows FinPointed.{u} 1} (h : σ = τ)
    (hτ : FinPointed.inert τ.hom) : FinPointed.inert σ.hom :=
  h ▸ hτ

/-- **CoCartesian edges over inert maps are detected on compact objects.** -/
theorem isCoCartesian_map_ι {x y : PresentableTensor.{w, u} κ _⦋0⦌} (e : Edge x y)
    (he : FinPointed.inert (e.map (proj κ)).edge.hom)
    (h : (e.map (toRexTensor κ)).IsCoCartesian (RexTensor.proj κ)) :
    (e.map (ι κ)).IsCoCartesian
      (projection (MultilinearOperators.toFinPointed smallShape.{w, u} (objects.{w, u} κ))) := by
  obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
  obtain ⟨Y, rfl⟩ := (vertexEquiv _).symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  refine (compactRestriction.{w, u} κ).isCoCartesian_of_restriction
    (PQ₀ := cardinalPresentableObjects.{w, u} κ) (W₀ := preservesSmallColimits.{w, max w u})
    (fun {A B} hA hB k hk _ _ k₀ h₀ h ↦ ?_) f ?_ h
  · exact isCategoricalEquivalence_of_compactPart hA hB ((preservesSmallColimits_iff.{w, u} k).1 hk)
      (k₀ := k₀) h₀ h
  · have h := inert_hom_of_eq (((congrArg ((projection _).app _) ((congrArg Edge.edge
      (edgeMk_map_simplicialNerveMap _ f)).trans ((Edge.ofEq_edge _ _ _).trans
        (congrArg (fun k ↦ (edgeMk k).edge)
        ((Equiv.symm_apply_eq _).2 (WideSubcategory.eHomEquiv_ι f)))))).trans
          (projection_app_edgeMk_edge _ _)).symm) he
    have h' := (FinPointed.Hom.isInert_iff _).1 ((FinPointed.inert_iff _).1 h)
    exact (FinPointed.Hom.isInert_iff _).2 h'

/-- **Gabriel–Ulmer duality for functors of several variables.** Passage to `κ`-compact objects has
a quasi-inverse over finite pointed sets, which defines a map of `∞`-operads to the `∞`-operad of
all functors of several variables which preserve small colimits in each variable. -/
theorem exists_quasiInverse {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    ∃ (s : RexTensor.{w, w + 1} κ ⟶ PresentableTensor.{w, w + 1} κ)
      (H : Homotopy (𝟙 _) (s ≫ toRexTensor κ))
      (F : InfinityOperad.Hom (RexTensor.proj.{w, w + 1} κ) (projection
        (MultilinearOperators.toFinPointed smallShape.{w, w + 1} (objects.{w, w + 1} κ)))),
      F.hom = s ≫ ι κ ∧ H.h ≫ RexTensor.proj κ = fst _ _ ≫ RexTensor.proj κ ∧
      ∀ x, (H.component x).IsEquivalence := by
  have : CoCartesianFibration (RexTensor.proj.{w, w + 1} κ) :=
    (RexTensor.symmetricMonoidal.{w, w + 1} hκ').toCoCartesianFibration
  obtain ⟨s, H, hH, hH'⟩ := (compactRestriction.{w, w + 1} κ).exists_quasiInverse
    (IsRexObject.{w, w + 1} κ) (preservesCardinalSmallColimits.{w, w + 1} κ) fun A hA ↦ by
      obtain ⟨_, hA⟩ := hA
      obtain ⟨D, hD, f, hf⟩ := hA.exists_isCategoricalEquivalence_compactPart hκ
      exact ⟨D.obj, (compactPart D κ).property, ⟨D.property, hD⟩, f, hf⟩
  have hs : s ≫ proj κ = RexTensor.proj κ := by
    rw [← toRexTensor_proj, ← Category.assoc, ← H.h₁, Category.assoc, hH]
    exact ι₁_fst_assoc _ _
  refine ⟨s, H, ⟨s ≫ ι κ, (Category.assoc _ _ _).trans hs, fun {x y} e he hi ↦ ?_⟩, rfl, hH, hH'⟩
  refine Edge.IsCoCartesian.of_edge_eq (f := (e.map s).map (ι κ)) ?_ rfl
  refine isCoCartesian_map_ι (e.map s) ?_ ?_
  · exact inert_hom_of_eq (congrArg (fun q ↦ q.app _ e.edge) hs) hi
  · exact (he.of_comp_eq_comp (hH' x) (hH' y) (H.homMk_component_naturality e))

end PresentableTensor

end SSet

end
