/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.PrecompEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.InternalHomComparison
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.SmallTrivialFibration

/-!
# Left adjoints out of a `κ`-presentable quasicategory and its compact objects

Let `C` be a `κ`-presentable quasicategory and `j : A ⟶ C` a functor which restricts to an
equivalence from `A` to the `κ`-compact objects of `C`. We show that restriction along `j` is an
equivalence from the category of left adjoint functors `C ⟶ M` to the category of functors `A ⟶ M`
that preserve `κ`-small colimits, for every locally small quasicategory `M` with small colimits.

## Main results

* `SSet.QCat.IsCompactModel`: functors which restrict to an equivalence to the compact objects.
* `SSet.QCat.IsCompactModel.isPrecompEquivalence`: the universal property.
* `SSet.QCat.IsCompactModel.exists_mono`: a functor that preserves colimits and compact objects can
  be represented by a monomorphism between small models of the compact objects.
-/

public section

universe w u

open CategoryTheory Simplicial Bicategory MonoidalClosed MorphismProperty

namespace SSet.QCat

variable {κ : Cardinal.{w}}

/-- A functor `j : A ⟶ C` is a model for the `κ`-compact objects of `C` if it is the composite of an
equivalence from `A` to the `κ`-compact objects with the inclusion. -/
@[expose]
def IsCompactModel (κ : Cardinal.{w}) {A C : QCat.{u}} (j : A ⟶ C) : Prop :=
  ∃ a : A ⟶ compactPart C κ, IsCategoricalEquivalence a ∧ a ≫ compactPartι C κ = j

/-- A functor preserves `κ`-compact objects if and only if it sends the objects of a model for the
`κ`-compact objects to `κ`-compact objects. -/
lemma IsCompactModel.preservesCompactObjects_iff {A C D : QCat.{u}} {j : A ⟶ C}
    (hj : IsCompactModel κ j) (F : C ⟶ D) : PreservesCompactObjects F κ ↔
      ∀ a : A.obj _⦋0⦌, IsCardinalCompact ((j ≫ F).hom.app _ a) κ := by
  obtain ⟨a, ha, rfl⟩ := hj
  refine ⟨fun h x ↦ h _ ((mem_compactObjects_obj_zero_iff _).1 (a.hom.app _ x).property),
    fun h x hx ↦ ?_⟩
  obtain ⟨y, e, he⟩ := ((isCategoricalEquivalence_iff _).1 ha).2
    ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  exact ((he.map (compactPartι C κ).hom).map F.hom).isCardinalCompact_iff.1 (h y)

/-- Restriction along an equivalence, for functors that preserve `κ`-small colimits. -/
lemma IsCategoricalEquivalence.isPrecompEquivalence_preservesCardinalSmallColimits
    {A A' M : QCat.{u}} {a : A ⟶ A'} (ha : IsCategoricalEquivalence a) :
    IsPrecompEquivalence a (fun f : A' ⟶ M ↦ PreservesCardinalSmallColimits f.hom κ)
      fun f ↦ PreservesCardinalSmallColimits f.hom κ := by
  have : PreservesCardinalSmallColimits a.hom κ := ha.preservesCardinalSmallColimits
  exact isPrecompEquivalence_of_isCategoricalEquivalence (rexFunctors.restrict_ι _)
    (ha.rexFunctors_restrict M.obj) (fun _ ↦ by rw [Equiv.apply_symm_apply])
    fun _ ↦ by rw [Equiv.apply_symm_apply]

/-- **Left adjoints are determined by their restriction to compact objects.** Let `C` be a
`κ`-presentable quasicategory and `M` a locally small quasicategory with small colimits. Restriction
to the `κ`-compact objects is an equivalence from left adjoint functors `C ⟶ M` to functors that
preserve `κ`-small colimits. -/
theorem IsCompactModel.isPrecompEquivalence {A C M : QCat.{w + 1}} {j : A ⟶ C}
    (hj : IsCompactModel κ j) (hC : cardinalPresentableObjects.{w, w + 1} κ C)
    [IsLocallySmall.{w} M.obj] [HasColimitsOfSize.{w, w + 1} M.obj] :
    IsPrecompEquivalence j (fun f : C ⟶ M ↦ IsLeftAdjoint f)
      fun f ↦ PreservesCardinalSmallColimits f.hom κ := by
  obtain ⟨a, ha, rfl⟩ := hj
  have := hC.1
  have := hC.2
  have := hC.isPresentable
  refine ha.isPrecompEquivalence_preservesCardinalSmallColimits.trans ?_
    fun e ↦ (preservesCardinalSmallColimits_iff_of_iso e).1
  obtain ⟨q, hq, hq'⟩ := exists_restrict_presentableLeftFunctors.{w} (κ := κ) C M
  exact isPrecompEquivalence_of_isCategoricalEquivalence hq hq'
    (fun f ↦ by
      rw [← homEquiv'_eq, Equiv.symm_apply_apply]
      exact (preservesSmallColimits_iff_isLeftAdjoint.{w, w + 1} f).symm)
    fun _ ↦ by rw [Equiv.apply_symm_apply]

/-- **Replacement by monomorphisms.** Let `j : A ⟶ C` be a small model for the `κ`-compact objects
of `C`, and `L : C ⟶ D` a functor that preserves small colimits and `κ`-compact objects. There are a
small model `k : E ⟶ D` for the `κ`-compact objects of `D` and a monomorphism `A ⟶ E` that
represents `L`. -/
theorem IsCompactModel.exists_mono {C D : QCat.{max w u}}
    (hC : cardinalPresentableObjects.{w, u} κ C) (hD : cardinalPresentableObjects.{w, u} κ D)
    {A : SSet.{w}} [Quasicategory (uliftFunctor.{u}.obj A)]
    {j : (⟨uliftFunctor.{u}.obj A, inferInstance⟩ : QCat.{max w u}) ⟶ C} (hj : IsCompactModel κ j)
    {L : C ⟶ D} (hL : preservesColimitsAndCompactObjects.{w} κ L) :
    ∃ (E : SSet.{w}) (_ : Quasicategory (uliftFunctor.{u}.obj E)) (i : A ⟶ E)
      (k : (⟨uliftFunctor.{u}.obj E, inferInstance⟩ : QCat.{max w u}) ⟶ D), Mono i ∧
      IsCompactModel κ k ∧ PreservesCardinalSmallColimits (uliftFunctor.{u}.map i) κ ∧
      Nonempty ((ObjectProperty.homMk (uliftFunctor.{u}.map i) :
        (⟨uliftFunctor.{u}.obj A, inferInstance⟩ : QCat.{max w u}) ⟶ _) ≫ k ≅ j ≫ L) := by
  obtain ⟨a, ha, rfl⟩ := hj
  let G := a ≫ compactPartMap L hL.2
  have hG : PreservesCardinalSmallColimits G.hom κ := by
    have := hC.1
    have := hC.2
    have := hD.1
    have := hD.2
    have := (preservesSmallColimits_iff.{w, u} _).1 hL.1
    have : PreservesCardinalFilteredColimits L.hom κ :=
      PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} _ κ
    exact (preservesCardinalSmallColimits κ).comp_mem _ _ ha.preservesCardinalSmallColimits
      ((preservesColimitsAndCompactObjects_iff L _ (compactPartMap_ι L hL.2)).1 hL)
  obtain ⟨B, _, f, hf, -⟩ := hD.isRexObject_compactPart.exists_small_model.{w, u}
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  obtain ⟨φ, hφ⟩ := uliftFunctor.{u, w}.map_surjective (G ≫ e.inv).hom
  obtain ⟨E, i, r, hi, rfl, hr⟩ := exists_mono_rlp_uliftFunctor_map.{w, u} φ
  have : Quasicategory (uliftFunctor.{u}.obj E) := by
    have := (rlp_monomorphisms_iff.1 hr).1
    exact quasicategory_of_innerFibration (uliftFunctor.{u}.map r)
  let R : (⟨uliftFunctor.{u}.obj E, inferInstance⟩ : QCat.{max w u}) ⟶
    ⟨uliftFunctor.{u}.obj B, inferInstance⟩ := ObjectProperty.homMk (uliftFunctor.{u}.map r)
  let I : (⟨uliftFunctor.{u}.obj A, inferInstance⟩ : QCat.{max w u}) ⟶
    ⟨uliftFunctor.{u}.obj E, inferInstance⟩ := ObjectProperty.homMk (uliftFunctor.{u}.map i)
  have hR : IsCategoricalEquivalence (R ≫ e.hom) := .comp (.of_rlp_monomorphisms hr) hf
  have hI : I ≫ R = G ≫ e.inv := by
    ext1
    exact (Functor.map_comp _ _ _).symm.trans hφ
  have h : I ≫ R ≫ e.hom ≅ G := eqToIso (congrArg (· ≫ e.hom) hI) ≪≫
    whiskerLeftIso G e.counit ≪≫ ρ_ G
  exact ⟨E, inferInstance, i, (R ≫ e.hom) ≫ compactPartι D κ, hi, ⟨_, hR, rfl⟩,
    (hR.preservesCardinalSmallColimits_comp_right_iff (f := I.hom)).1
      ((preservesCardinalSmallColimits_iff_of_iso h).2 hG), 
      ⟨(Bicategory.associator I _ _).symm ≪≫ whiskerRightIso h _ ≪≫ Bicategory.associator a _ _ ≪≫
        whiskerLeftIso a (eqToIso (compactPartMap_ι L hL.2)) ≪≫
          (Bicategory.associator a _ _).symm⟩⟩

end SSet.QCat

end
