/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.OfMono
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FunctorEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Category
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.HomotopyClass
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Colimit

/-!
# `κ`-presentable quasicategories and small quasicategories with `κ`-small colimits

Fix a regular cardinal `κ`. We define two subcategories of `Cat∞`.

* `SSet.PrLCardinal κ` is the quasicategory of `κ`-presentable quasicategories, that is of
  `κ`-accessible quasicategories with small colimits. Its morphisms are the functors that preserve
  small colimits and `κ`-compact objects.
* `SSet.RexCardinal κ` is the quasicategory of essentially small, idempotent complete
  quasicategories with `κ`-small colimits. Its morphisms are the functors that preserve `κ`-small
  colimits.

Passage to the full subcategory of `κ`-compact objects defines a functor
`SSet.compactObjectsFunctor κ : PrLCardinal κ ⟶ RexCardinal κ`, and we prove that it is fully
faithful (`SSet.isFullyFaithful_compactObjectsFunctor`). This is one half of Gabriel–Ulmer duality.

Both quasicategories live over a fixed ambient universe `max w u`. An object of `RexCardinal κ` is
only required to be equivalent to a `w`-small quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.5.7.7 and Proposition 5.5.7.8.
* P. Scholze, *Geometry and Higher Category Theory*, Lectures II and III.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve Simplicial

universe w u

namespace SSet

open QCat

variable (κ : Cardinal.{w})

/-- The property of being `κ`-presentable: `κ`-accessible with small colimits. -/
@[expose] def cardinalPresentableObjects : ObjectProperty QCat.{max w u} :=
  fun C ↦ IsCardinalAccessible C.obj κ ∧ HasColimitsOfSize.{w, u} C.obj

/-- The property of being an essentially `w`-small idempotent complete quasicategory with `κ`-small
colimits. -/
structure IsRexObject (A : QCat.{u}) : Prop where
  /-- The mapping spaces are essentially small. -/
  isLocallySmall : IsLocallySmall.{w} A.obj
  /-- There is a small set of equivalence classes of objects. -/
  essentiallySmall : EssentiallySmall.{w} A.obj.HomotopyCategory
  /-- Coherent idempotents split. -/
  isIdempotentComplete : A.obj.IsIdempotentComplete
  /-- Diagrams indexed by `κ`-small simplicial sets have colimits. -/
  hasCardinalSmallColimits : A.obj.HasCardinalSmallColimits κ

/-- The quasicategory of `κ`-presentable quasicategories and functors that preserve small colimits
and `κ`-compact objects. -/
noncomputable abbrev PrLCardinal : SSet.{max w u + 1} :=
  CatInftyΔ.nerve (cardinalPresentableObjects.{w, u} κ) (preservesColimitsAndCompactObjects κ)

/-- The quasicategory of essentially small idempotent complete quasicategories with `κ`-small
colimits and functors that preserve `κ`-small colimits. -/
noncomputable abbrev RexCardinal : SSet.{u + 1} :=
  CatInftyΔ.nerve (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)

variable {κ}

/-- A `κ`-presentable quasicategory is presentable. -/
theorem cardinalPresentableObjects.isPresentable {C : QCat.{max w u}}
    (h : cardinalPresentableObjects.{w, u} κ C) : IsPresentable.{w, u} C.obj where
  exists_cardinal := ⟨κ, h.1⟩
  toHasColimitsOfSize := h.2

/-- The `κ`-compact objects of a `κ`-presentable quasicategory form an essentially small idempotent
complete quasicategory with `κ`-small colimits. -/
theorem cardinalPresentableObjects.isRexObject_compactPart {C : QCat.{max w u}}
    (h : cardinalPresentableObjects.{w, u} κ C) : IsRexObject κ (compactPart C κ) := by
  obtain ⟨_, _⟩ := h
  have := IsCardinalAccessible.isLocallySmall (C := C.obj) (κ := κ)
  have := isIdempotentComplete_of_hasColimitsOfSize.{w, u} C.obj
  refine ⟨?_, IsCardinalAccessible.essentiallySmall_compactObjects C.obj κ,
    isIdempotentComplete_compactObjects C.obj κ,
    IsCardinalAccessible.hasCardinalSmallColimits_compactObjects C.obj κ⟩
  change IsLocallySmall.{w} (C.obj.compactObjects κ : SSet)
  rw [compactObjects_eq]
  infer_instance

variable (κ)

instance (C : QCat.{u}) : Mono (compactPartι C κ).hom :=
  inferInstanceAs (Mono (C.obj.compactObjects κ).ι)

/-- Restriction to `κ`-compact objects on functor quasicategories, for `κ`-presentable
quasicategories. -/
private noncomputable def restrictToCompact' (C D : QCat.{max w u})
    (hC : cardinalPresentableObjects.{w, u} κ C) (hD : cardinalPresentableObjects.{w, u} κ D) :
    (functorsOfProperty (preservesColimitsAndCompactObjects.{w} κ) C D : SSet) ⟶
      functorsOfProperty (preservesCardinalSmallColimits.{w} κ) (compactPart C κ)
        (compactPart D κ) :=
  have := hC.1
  have := hC.2
  have := hD.1
  have := hD.2
  restrictToCompact κ C D

/-- The simplicial functor that sends a `κ`-presentable quasicategory to its full subcategory of
`κ`-compact objects. -/
noncomputable def compactObjectsSimplicialFunctor :
    EnrichedFunctor SSet.{max w u}
      (CatInftyΔ.subcategory (cardinalPresentableObjects.{w, u} κ)
        (preservesColimitsAndCompactObjects κ))
      (CatInftyΔ.subcategory (IsRexObject.{w, max w u} κ) (preservesCardinalSmallColimits κ)) :=
  CatInftyΔ.ofMono (fun C ↦ compactPart C κ) (fun _ h ↦ h.isRexObject_compactPart)
    (fun C ↦ compactPartι C κ) (restrictToCompact' κ) fun C D hC hD ↦ by
      have := hC.1
      have := hC.2
      have := hD.1
      have := hD.2
      exact restrictToCompact_ι

/-- The functor `C ↦ C^κ` from the quasicategory of `κ`-presentable quasicategories to the
quasicategory of small idempotent complete quasicategories with `κ`-small colimits. -/
noncomputable def compactObjectsFunctor :
    PrLCardinal.{w, u} κ ⟶ RexCardinal.{w, max w u} κ :=
  simplicialNerveMap (compactObjectsSimplicialFunctor κ)

/-- On objects, `compactObjectsFunctor κ` takes the full subcategory of `κ`-compact objects. -/
@[simp]
theorem compactObjectsFunctor_app_vertex {C : QCat.{max w u}}
    (h : cardinalPresentableObjects.{w, u} κ C) :
    (compactObjectsFunctor.{w, u} κ).app _ (CatInftyΔ.vertex _ _ C h) =
      CatInftyΔ.vertex _ _ (compactPart C κ) h.isRexObject_compactPart :=
  (simplicialNerveMap_app_vertexEquiv_symm (compactObjectsSimplicialFunctor κ) _).trans
    (congrArg (vertexEquiv _).symm (CatInftyΔ.ofMono_obj _ _ _ _ _ _))

/-- On edges, `compactObjectsFunctor κ` takes the restriction of a functor to `κ`-compact objects.
-/
theorem exists_edgeMk_map_compactObjectsFunctor {C D : QCat.{max w u}}
    (hC : cardinalPresentableObjects.{w, u} κ C) (hD : cardinalPresentableObjects.{w, u} κ D)
    (F : C ⟶ D) (hF : preservesColimitsAndCompactObjects.{w} κ F) :
    ∃ (G : compactPart C κ ⟶ compactPart D κ) (hG : preservesCardinalSmallColimits.{w} κ G),
      G ≫ compactPartι D κ = compactPartι C κ ≫ F ∧
      ((edgeMk (CatInftyΔ.homMk _ (preservesColimitsAndCompactObjects.{w} κ) hC hD F hF)).map
        (compactObjectsFunctor.{w, u} κ)).edge =
      (edgeMk (CatInftyΔ.homMk (IsRexObject.{w, max w u} κ) (preservesCardinalSmallColimits.{w} κ)
        hC.isRexObject_compactPart hD.isRexObject_compactPart G hG)).edge :=
  CatInftyΔ.exists_edgeMk_map_ofMono (fun C ↦ compactPart C κ)
    (fun _ h ↦ h.isRexObject_compactPart) (fun C ↦ compactPartι C κ) (restrictToCompact' κ)
    (fun C D hC hD ↦ by
      have := hC.1
      have := hC.2
      have := hD.1
      have := hD.2
      exact restrictToCompact_ι) hC hD F hF

/-- **Gabriel–Ulmer duality, full faithfulness.** The functor `C ↦ C^κ` from `κ`-presentable
quasicategories to small idempotent complete quasicategories with `κ`-small colimits is fully
faithful. -/
theorem isFullyFaithful_compactObjectsFunctor : IsFullyFaithful (compactObjectsFunctor.{w, u} κ) :=
  CatInftyΔ.isFullyFaithful_simplicialNerveMap_ofMono _ _ _ _ _ fun C D hC hD ↦ by
    have := hC.1
    have := hC.2
    have := hD.1
    have := hD.2
    exact rlp_restrictToCompact

/-- **Gabriel–Ulmer duality on mapping spaces.** The functor `C ↦ C^κ` induces weak homotopy
equivalences `Hom(C, D) ⟶ Hom(C^κ, D^κ)` of mapping spaces. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_map_compactObjectsFunctor
    (x y : PrLCardinal.{w, u} κ _⦋0⦌) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y (compactObjectsFunctor.{w, u} κ)) :=
  CatInftyΔ.isWeakHomotopyEquivalence_rightMappingSpace_map_simplicialNerveMap_ofMono _ _ _ _ _
    (fun C D hC hD ↦ by
      have := hC.1
      have := hC.2
      have := hD.1
      have := hD.2
      exact rlp_restrictToCompact) x y

end SSet
