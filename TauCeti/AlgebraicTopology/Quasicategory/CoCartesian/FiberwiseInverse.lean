/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseTotal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RectificationHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.LiftEquivalence

/-!
# Inverses of fibrewise equivalences over the base

A functor of coCartesian fibrations over a quasicategory factors through every fibrewise equivalence
with the same target, up to equivalence over the base. In particular a fibrewise equivalence has an
inverse, up to equivalence over the base.

## Main results

* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.exists_comp_iso`
* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.exists_inverse_iso`
* `SSet.CoCartesianFunctor.nonempty_fiberMap_iso`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.1.5.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory LiftCategory

namespace CoCartesianFunctor

variable {X Y Z S : SSet.{u}} [S.Quasicategory] {x : X ⟶ S} {y : Y ⟶ S} {z : Z ⟶ S}
  [CoCartesianFibration y] [CoCartesianFibration z]

/-- Factoring a functor through an equivalence. -/
theorem IsFiberwiseEquivalence.exists_comp_iso
    {F : CoCartesianFunctor y z} (hF : F.IsFiberwiseEquivalence) (T : CoCartesianFunctor x z) :
    ∃ G : CoCartesianFunctor x y, Nonempty (of (p := z) (r := x) (G.hom ≫ F.hom)
      (by rw [Category.assoc, F.hom_comp, G.hom_comp]) ≅ of T.hom T.hom_comp) := by
  have := hF.isEquivalence_push x
  let e := (push F.hom F.hom_comp x).objObjPreimageIso (of T.hom T.hom_comp)
  obtain ⟨H, hH, hH'⟩ := exists_homClass_eq e.inv
  have hi : IsIso (homClass H hH) := hH' ▸ e.isIso_inv
  refine ⟨⟨_, ((push F.hom F.hom_comp x).objPreimage (of T.hom T.hom_comp)).property,
    fun f hf ↦ ?_⟩, ⟨e⟩⟩
  refine (hF.isCoCartesian_map_iff _).1 ?_
  exact (T.isCoCartesian_map_of_homotopy H
    (isEquivalence_component_of_isIso (hH := hH) hi) f hf).of_edge_eq rfl

omit [CoCartesianFibration y] [CoCartesianFibration z] in
/-- Functors which are equivalent over the base induce isomorphic functors of the fibres. -/
theorem nonempty_fiberMap_iso [InnerFibration y] [InnerFibration z] {F G : CoCartesianFunctor y z}
    (e : of F.hom F.hom_comp ≅ of G.hom G.hom_comp) (s : S _⦋0⦌) :
    Nonempty ((ObjectProperty.homMk (F.fiberMap s) :
      (⟨fiber y s, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber z s, inferInstance⟩) ≅
        ObjectProperty.homMk (G.fiberMap s)) := by
  have := quasicategory_of_innerFibration z
  obtain ⟨H, hH, hH'⟩ := exists_homClass_eq e.hom
  obtain ⟨K, hK⟩ := exists_homotopy_fiberMap H hH
    (isEquivalence_component_of_isIso (hH := hH) (hH' ▸ e.isIso_hom)) s
  let K' : Homotopy (ObjectProperty.homMk (F.fiberMap s) :
      (⟨fiber y s, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber z s, inferInstance⟩).hom
        (ObjectProperty.homMk (G.fiberMap s) :
          (⟨fiber y s, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber z s, inferInstance⟩).hom := K
  have := K'.isIso_homotopyClass₂_iff_forall.2 hK
  exact ⟨asIso K'.homotopyClass₂⟩

/-- **Inverses of fibrewise equivalences.** -/
theorem IsFiberwiseEquivalence.exists_inverse_iso
    {F : CoCartesianFunctor y z} (hF : F.IsFiberwiseEquivalence) :
    ∃ G : CoCartesianFunctor z y, G.IsFiberwiseEquivalence ∧
      Nonempty (of (p := z) (r := z) (G.hom ≫ F.hom)
        (by rw [Category.assoc, F.hom_comp, G.hom_comp]) ≅ of (𝟙 Z) (Category.id_comp z)) ∧
      Nonempty (of (p := y) (r := y) (F.hom ≫ G.hom)
        (by rw [Category.assoc, G.hom_comp, F.hom_comp]) ≅ of (𝟙 Y) (Category.id_comp y)) := by
  have := quasicategory_of_innerFibration y
  have := quasicategory_of_innerFibration z
  obtain ⟨G, ⟨e⟩⟩ := hF.exists_comp_iso (.id z)
  have e' : of (p := z) (r := z) (G.hom ≫ F.hom)
      (by rw [Category.assoc, F.hom_comp, G.hom_comp]) ≅ of (𝟙 Z) (Category.id_comp z) :=
    e.trans (eqToIso (Subtype.ext (CoCartesianFunctor.id_hom z)))
  have := hF.isEquivalence_push y
  refine ⟨G, fun s ↦ ?_, ⟨e'⟩, ⟨(push F.hom F.hom_comp y).preimageIso
    ((precomp F.hom z F.hom_comp).mapIso e')⟩⟩
  obtain ⟨H, hH, hH'⟩ := exists_homClass_eq e'.inv
  have hi : IsIso (homClass H hH) := hH' ▸ e'.isIso_inv
  have h : (G.comp F).IsFiberwiseEquivalence :=
    isFiberwiseEquivalence_id.of_homotopy (F := .id z) (G := G.comp F)
      (.mk' H.h (H.h₀.trans (CoCartesianFunctor.id_hom z).symm)
        (H.h₁.trans (CoCartesianFunctor.comp_hom G F).symm)) hH fun k ↦
          (isEquivalence_component_of_isIso (hH := hH) hi k).of_edge_eq (by
            rw [Homotopy.component_edge, Homotopy.component_edge]; rfl)
  refine QCat.IsCategoricalEquivalence.of_comp_right (hF s) ?_
  have h' := h s
  rwa [comp_fiberMap] at h'

end CoCartesianFunctor

end SSet

end
