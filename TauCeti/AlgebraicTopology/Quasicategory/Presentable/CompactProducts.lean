/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableMonoidModel
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorClosed
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Algebra
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Products of compact objects in strict models

Let `C` be a `κ`-presentably symmetric monoidal quasicategory with a strict model `L`. The
operations
`L⟨n⟩ ⟶ L⟨1⟩` send `n`-tuples of `κ`-compact objects to `κ`-compact objects.

## Main definitions

* `SSet.PreservesCompactProducts κ M`

## Main results

* `SSet.PresentableMonoidModel.preservesCompactProducts`

## References

* J. Lurie, *Higher Algebra*, Lemma 5.3.2.12.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.SymmetricMonoidal SSet.InfinityOperad

namespace SSet

open HomotopyCategory QCat

/-- The operations of a homotopy commutative monoid `M` send tuples of `κ`-compact objects to
`κ`-compact objects. -/
@[expose]
def PreservesCompactProducts (κ : Cardinal.{w}) (M : FinPointed.{u} ⥤ SSet.{u}) : Prop :=
  ∀ ⦃n : FinPointed.{u}⦄ (f : n ⟶ .mk 1) (y : (M.obj n) _⦋0⦌),
    (∀ i, IsCardinalCompact ((M.map (FinPointed.ρ i)).app _ y) κ) →
      IsCardinalCompact ((M.map f).app _ y) κ

variable {κ : Cardinal.{w}}

/-- The condition that products of compact objects are compact is invariant under natural
equivalences. -/
theorem PreservesCompactProducts.of_natTrans {M N : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)] (α : N ⟶ M)
    (hα : ∀ n, IsCategoricalEquivalence (X := ⟨N.obj n, inferInstance⟩)
      (Y := ⟨M.obj n, inferInstance⟩) (ObjectProperty.homMk (α.app n)))
    (h : PreservesCompactProducts κ M) : PreservesCompactProducts κ N := by
  have hc {n} (f : n ⟶ .mk 1) (y : (N.obj n) _⦋0⦌) :
      IsCardinalCompact ((M.map f).app _ ((α.app n).app _ y)) κ ↔
        IsCardinalCompact ((N.map f).app _ y) κ := by
    rw [← (hα (.mk 1)).isCardinalCompact_iff]
    exact iff_of_eq (congrArg (IsCardinalCompact · κ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) (op ⦋0⦌)) y).symm)
  intro n f y hy
  exact (hc f y).1 (h f _ fun i ↦ (hc _ y).2 (hy i))

/-- The condition that products of compact objects are compact descends along universe lifts. -/
theorem PreservesCompactProducts.of_uliftMonoid {L : FinPointed.{max w u} ⥤ SSet.{max w u}}
    [∀ n, Quasicategory (L.obj n)] [IsCardinalAccessible (L.obj (.mk 1)) κ]
    (h : PreservesCompactProducts κ (uliftMonoid.{max w u, v} L)) :
    PreservesCompactProducts κ L := by
  intro n f y hy
  let n' : FinPointed.{max w u v} := .mk n.len
  have hv (g : n ⟶ .mk 1) : IsCardinalCompact (((uliftMonoid.{max w u, v} L).map
      (show n' ⟶ .mk 1 from .mk g.toFun g.map_zero)).app (op ⦋0⦌)
        ((L.obj n).uliftFunctorObjEquiv.{v} _ y)) κ ↔ IsCardinalCompact ((L.map g).app _ y) κ := by
    rw [← isCardinalCompact_uliftFunctorObjEquiv_iff.{w, v, u}]
    exact iff_of_eq (congrArg (IsCardinalCompact · κ)
      (uliftFunctor_map_uliftFunctorObjEquiv (L.map g) _ y))
  refine (hv f).1 (h _ _ fun i ↦ ?_)
  have hi : (show n' ⟶ .mk 1 from .mk (FinPointed.ρ (n := n) i).toFun (FinPointed.Hom.map_zero _)) =
      FinPointed.ρ (n := n') i := FinPointed.hom_ext fun j ↦
        (FinPointed.ρ_toFun (n := n) i j).trans (FinPointed.ρ_toFun (n := n') i j).symm
  rw [← hi]
  exact (hv (FinPointed.ρ i)).2 (hy i)

/-- The products of compact objects are compact in the strict model of a symmetric monoidal
quasicategory in which the compact objects are closed under the tensor product. -/
theorem preservesCompactProducts_strictModel {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsTensorClosed q fun x ↦ IsCardinalCompact x κ) :
    PreservesCompactProducts κ (strictModel q) := by
  have := quasicategory_of_innerFibration q
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  have hP : IsClosedUnderEquivalences
      fun x : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ ↦ IsCardinalCompact x κ :=
    isClosedUnderEquivalences_iff.2 fun _ _ _ he hx ↦ he.isCardinalCompact_iff.1 hx
  intro n f y hy
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have hv (g : (strictModel q).obj n ⟶ (strictModel q).obj (.mk 1)) :
      IsCardinalCompact (((g ≫ strictModel.eval q (.mk 1))).app _ y) κ ↔
        IsCardinalCompact (g.app _ y) κ := he.isCardinalCompact_iff _ κ
  have h (g : n ⟶ .mk 1) := strictModel.isCoCartesianPushforward_map (q := q) g (𝟙 _)
  simp only [Category.id_comp] at h
  have h₁ := (mem_fullSubcategory_iff_of_isCoCartesianPushforward (fun i ↦ h (FinPointed.ρ i)) (by
    rw [Category.assoc, fiber.ι_comp, comp_const]) hP y).2 fun i ↦ (hv _).2 (hy i)
  obtain ⟨c, hc, hc'⟩ := (h f).exists_edge y
  have h₂ := hq.mem_of_isCoCartesian h₁ c hc
  rw [← hv, ← (h f).prop_basePoint hP hc hc' (fiber.app_coe_obj₀ q _)]
  exact (mem_fullSubcategory_obj_zero_iff _).1 h₂ (Edge.id _)
    ((Edge.isEquivalence_id _).isCoCartesian q) (by
      rw [Edge.map_id]
      exact moduleFamily.inert_id _) _

namespace PresentableMonoidModel

variable {X : SSet.{max (w + 1) v}} {q : X ⟶ nerve FinPointed.{max (w + 1) v}}
  (hq : IsCardinalPresentablyMonoidal κ q) (L : PresentableMonoidModel κ q)

include hq

/-- **Products of compact objects are compact.** -/
theorem preservesCompactProducts : PreservesCompactProducts κ L.diagram := by
  have := hq.innerFibration
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : IsCardinalAccessible (L.diagram.obj (.mk 1)) κ := (L.presentable hq).choose_spec.1
  exact .of_uliftMonoid.{w, max (w + 1) v, w + 1}
    (.of_natTrans L.comparison (L.isCategoricalEquivalence hq)
      (preservesCompactProducts_strictModel hq.isTensorClosed))

end PresentableMonoidModel

end SSet

end
