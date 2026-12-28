/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families

/-!
# The Segal condition in terms of models of the fibres

Let `q : Y ⟶ B` be an inner fibration and `e i : s ⟶ r i` a family of edges of `B`. Suppose given
quasicategories `Z` and `W i` with equivalences to the fibres over `s` and `r i`, and functors
`u i : Z ⟶ W i` which correspond to pushforward along `e i`. Then `q` satisfies the Segal condition
along the family exactly when the functor from `Z` to the product of the `W i` is an equivalence.
In particular the Segal condition can be transferred between two fibrations, over different bases,
with equivalent fibres and the same pushforward functors.

## Main statements

* `SSet.IsPushforward.exists_isEquivalence`: uniqueness of pushforwards of families.
* `SSet.isSegalAlong_iff_isCategoricalEquivalence_piLift`: the criterion.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {Y B : SSet.{u}} {q : Y ⟶ B}

/-- Two pushforwards of a family of objects along the same edge are equivalent. -/
theorem IsPushforward.exists_isEquivalence [InnerFibration q] {A : SSet.{u}} {e : B _⦋1⦌}
    {t : B _⦋0⦌} {u : A ⟶ Y} {v w : A ⟶ (fiber q t : SSet)}
    (hv : IsPushforward q e u (v ≫ (fiber q t).ι)) (hw : IsPushforward q e u (w ≫ (fiber q t).ι))
    (ht : B.δ 0 e = t) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm v) ((ihomObj₀Equiv _ _).symm w), α.IsEquivalence := by
  subst ht
  obtain ⟨H, hH, hc⟩ := hv
  obtain ⟨H', hH', hc'⟩ := hw
  exact H.exists_isEquivalence_of_isCoCartesian (e := Edge.mk' e) H' hH hH'
    (fun x ↦ (hc x).of_edge_eq (H.component_edge x))
    fun x ↦ (hc' x).of_edge_eq (H'.component_edge x)

variable [CoCartesianFibration q] {ι : Type v} {s : B _⦋0⦌} {r : ι → B _⦋0⦌}
  {e : ∀ i, B.Edge s (r i)}
  [HasProduct fun i ↦ (fiber q (r i) : SSet)] {Z : QCat.{u}} {W : ι → QCat.{u}}
  [HasProduct fun i ↦ (W i).obj]

/-- The Segal condition holds along a family of edges exactly when the pushforward functors,
transported to models of the fibres, exhibit the model of the source as the product of the models
of the targets. -/
theorem isSegalAlong_iff_isCategoricalEquivalence_piLift {a : Z.obj ⟶ (fiber q s : SSet)}
    (ha : QCat.IsCategoricalEquivalence (X := Z) (Y := ⟨fiber q s, inferInstance⟩)
      (ObjectProperty.homMk a))
    {b : ∀ i, (W i).obj ⟶ (fiber q (r i) : SSet)}
    (hb : ∀ i, QCat.IsCategoricalEquivalence (X := W i) (Y := ⟨fiber q (r i), inferInstance⟩)
      (ObjectProperty.homMk (b i)))
    {u : ∀ i, Z.obj ⟶ (W i).obj}
    (hu : ∀ i, IsPushforward q (e i).edge (a ≫ (fiber q s).ι) (u i ≫ b i ≫ (fiber q (r i)).ι)) :
    IsSegalAlong q e ↔ QCat.IsCategoricalEquivalence (X := Z)
      (Y := ⟨∏ᶜ fun i ↦ (W i).obj, inferInstance⟩) (ObjectProperty.homMk (Pi.lift u)) := by
  let T i := (CoCartesianFibration.exists_transport q (e i)).some
  rw [isSegalAlong_iff_isCategoricalEquivalence_piFunctor T]
  have key : ∃ α : Edge ((ihomObj₀Equiv _ _).symm (a ≫ CoCartesianTransport.piFunctor T))
      ((ihomObj₀Equiv _ _).symm (Pi.lift u ≫ Limits.Pi.map b)), α.IsEquivalence := by
    apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber q (r i) : SSet))
    intro i
    rw [Category.assoc, Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc,
      CoCartesianTransport.piFunctor_π]
    refine IsPushforward.exists_isEquivalence (e := (e i).edge) (u := a ≫ (fiber q s).ι)
      ?_ ?_ (e i).tgt_eq
    · simpa only [Category.assoc] using (T i).isPushforward.precomp a
    · simpa only [Category.assoc] using hu i
  obtain ⟨α, hα⟩ := key
  obtain ⟨i⟩ := QCat.nonempty_iso_of_isEquivalence (X := Z)
    (Y := ⟨∏ᶜ fun i ↦ (fiber q (r i) : SSet), inferInstance⟩)
    (f := ObjectProperty.homMk (a ≫ CoCartesianTransport.piFunctor T))
    (g := ObjectProperty.homMk (Pi.lift u ≫ Limits.Pi.map b)) hα
  have hb' := QCat.IsCategoricalEquivalence.piMap hb
  constructor
  · exact fun h ↦ hb'.of_comp_right (.of_iso i (ha.comp h))
  · exact fun h ↦ ha.of_comp_left (.of_iso i.symm (h.comp hb'))

end SSet
