/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TransportComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Universe
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.VerticalPaths
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness

/-!
# Homotopy invariance of coCartesian fibrations

The base changes of a coCartesian fibration along two naturally equivalent maps are equivalent
(`SSet.CoCartesianFibration.exists_map_of_homotopy`). Together with the extension of coCartesian
fibrations along inner anodyne extensions, this shows that every coCartesian fibration `X ⟶ A` is
equivalent to the base change along a given weak categorical equivalence `j : A ⟶ B` of a
coCartesian fibration over the quasicategory `B`
(`SSet.CoCartesianFibration.exists_of_weakCategoricalEquivalences`). In both cases the equivalence
is given by a single map over the base which preserves coCartesian edges and is a categorical
equivalence on the fibres.

## References

* J. Lurie, *Higher Topos Theory*, Section 3.3.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X S T V W : SSet.{u}}

/-- A map `F : W ⟶ V` over `T` between coCartesian fibrations is an *equivalence of coCartesian
fibrations* if it preserves coCartesian edges and is a categorical equivalence on the fibres. -/
structure IsCoCartesianEquivalence (w : W ⟶ T) (v : V ⟶ T) [CoCartesianFibration w]
    [CoCartesianFibration v] (F : W ⟶ V) : Prop where
  comp : F ≫ v = w
  isCoCartesian_map {x y : W _⦋0⦌} (e : Edge x y) (he : e.IsCoCartesian w) :
    (e.map F).IsCoCartesian v
  isCategoricalEquivalence_fiberMap (t : T _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber w t, inferInstance⟩)
      (Y := ⟨fiber v t, inferInstance⟩) (ObjectProperty.homMk (fiber.map F comp t))

/-- **Homotopy invariance of base change.** Let `p : X ⟶ S` be a coCartesian fibration and let `h`
be a homotopy between `f, g : T ⟶ S` whose components are equivalences. Then the base changes of
`p` along `f` and `g` are equivalent. -/
theorem CoCartesianFibration.exists_map_of_homotopy (p : X ⟶ S) [CoCartesianFibration p]
    {f g : T ⟶ S} (h : Homotopy f g) (hh : ∀ t, (h.component t).IsEquivalence)
    {a : W ⟶ X} {w : W ⟶ T} (sqW : IsPullback a w p f) [CoCartesianFibration w]
    {b : V ⟶ X} {v : V ⟶ T} (sqV : IsPullback b v p g) [CoCartesianFibration v] :
    ∃ F : W ⟶ V, IsCoCartesianEquivalence w v F := by
  obtain ⟨H, h₀, h₁, h₂⟩ := exists_lift_homotopy p a (w ▷ _ ≫ h.h)
    (by rw [ι₀_comp_assoc, h.h₀, sqW.w])
  have hF : (ι₁ ≫ H) ≫ p = w ≫ g := by rw [Category.assoc, h₁, ι₁_comp_assoc, h.h₁]
  let F : W ⟶ V := sqV.lift (ι₁ ≫ H) w hF
  have hFb : F ≫ b = ι₁ ≫ H := sqV.lift_fst _ _ _
  have hFv : F ≫ v = w := sqV.lift_snd _ _ _
  refine ⟨F, hFv, fun e he ↦ ?_, fun t ↦ ?_⟩
  · refine (Edge.isCoCartesian_map_iff_of_isPullback sqV (e.map F)).1 ?_
    have he' := (Edge.isCoCartesian_map_iff_of_isPullback sqW e).2 he
    exact (e.isCoCartesian_map_ι₁ h₂ (he'.of_edge_eq (by rw [h₀]))).of_edge_eq (by rw [← hFb]; rfl)
  · -- On fibres, the map is a coCartesian transport along the component of `h` at `t`.
    let iW := fiber.isoOfIsPullback sqW t
    let iV := fiber.isoOfIsPullback sqV t
    let U : CoCartesianTransport p (h.component t) :=
      { functor := iW.inv ≫ fiber.map F hFv t ≫ iV.hom
        homotopy := (iW.inv ≫ (fiber w t).ι) ▷ _ ≫ H
        ι₀_homotopy := by
          rw [ι₀_comp_assoc, h₀, Category.assoc, Iso.inv_comp_eq,
            fiber.isoOfIsPullback_hom_ι]
        ι₁_homotopy := by
          rw [ι₁_comp_assoc, ← hFb]
          simp [iV]
        homotopy_comp := by
          rw [Category.assoc, h₁, ← comp_whiskerRight_assoc, Category.assoc, fiber.ι_comp,
            comp_const, Homotopy.component_edge, Equiv.symm_apply_apply]
          rw [← Category.assoc]
          exact congrArg (· ≫ h.h) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const])
            (by simp))
        isCoCartesian x := (h₂ ((iW.inv ≫ (fiber w t).ι).app _ x)).of_edge_eq (by
          rw [Edge.mk'_edge, Edge.mk'_edge, lift_whiskerRight_assoc, const_comp]) }
    refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso iW iV ?_).2
      (U.isCategoricalEquivalence_functor (hh t))
    simp [U]

/-- An equivalence of `Fun(K, S)` is a homotopy whose components are equivalences. -/
private lemma exists_homotopy_of_isEquivalence {K : SSet.{u}} {f g : K ⟶ S}
    (α : Edge ((ihomObj₀Equiv K S).symm f) ((ihomObj₀Equiv K S).symm g)) (hα : α.IsEquivalence) :
    ∃ h : Homotopy f g, ∀ t, (h.component t).IsEquivalence := by
  refine ⟨ihomEdgeEquiv _ _ α, fun t ↦ (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (hα.map (evalAt t S))⟩
  rw [Homotopy.component_edge, ← ihomEdgeEquiv_symm_map_evalAt_edge, Equiv.symm_apply_apply]

/-- **CoCartesian fibrations descend along weak categorical equivalences.** Let `j : A ⟶ B` be a
weak categorical equivalence to a quasicategory and `p : X ⟶ A` a coCartesian fibration. There is a
coCartesian fibration over `B` whose base change along `j` is equivalent to `p`. -/
theorem CoCartesianFibration.exists_of_weakCategoricalEquivalences {A B : SSet.{u}}
    [Quasicategory B] {j : A ⟶ B} (hj : weakCategoricalEquivalences j) (p : X ⟶ A)
    [CoCartesianFibration p] :
    ∃ (Y : SSet.{u}) (π : Y ⟶ B) (_ : CoCartesianFibration π), ∀ {V : SSet.{u}} {b : V ⟶ Y}
      {v : V ⟶ A} [CoCartesianFibration v], IsPullback b v π j →
      ∃ F : V ⟶ X, IsCoCartesianEquivalence v p F := by
  -- Factor `j` as an inner anodyne extension followed by a categorical equivalence `r`.
  let D := MorphismProperty.factorizationData innerAnodyneExtensions.{u} innerFibrations.{u} j
  have : InnerFibration D.p := ⟨D.hp⟩
  have : Quasicategory D.Z := quasicategory_of_innerFibration D.p
  have hi : IsLocalization D.i ∅ := by
    simpa using ((weakCategoricalEquivalences_iff_isLocalization _).1
      (weakCategoricalEquivalences.of_isIso (𝟙 A))).comp_innerAnodyneExtensions D.hi
  have hr := (hi.isCategoricalEquivalence_iff_isLocalization_comp D.p).2 (by
    rwa [D.fac, ← weakCategoricalEquivalences_iff_isLocalization])
  obtain ⟨E, hE⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 hr
  obtain ⟨α, hα⟩ := QCat.exists_isEquivalence_of_iso E.unit.symm
  let s : B ⟶ D.Z := E.inv.hom
  have key : ∃ h : Homotopy (E.hom.hom ≫ s) (𝟙 D.Z), ∀ t, (h.component t).IsEquivalence :=
    exists_homotopy_of_isEquivalence α hα
  rw [hE] at key
  obtain ⟨h, hh⟩ : ∃ h : Homotopy (D.p ≫ s) (𝟙 D.Z), ∀ t, (h.component t).IsEquivalence := key
  -- Extend the fibration to `D.Z` and restrict it to `B` along the inverse of `r`.
  obtain ⟨X', π', x, _, sq⟩ := exists_extension_of_innerAnodyneExtensions D.hi p
  have := CoCartesianFibration.of_isPullback (IsPullback.of_hasPullback π' s)
  refine ⟨_, pullback.snd π' s, inferInstance, fun {V b v} _ sq' ↦ ?_⟩
  have sq'' : IsPullback (b ≫ pullback.fst π' s) v π' (D.i ≫ D.p ≫ s) := by
    rw [D.fac_assoc]
    exact sq'.paste_horiz (IsPullback.of_hasPullback π' s)
  refine exists_map_of_homotopy π' (h.precomp D.i) (fun t ↦ ?_) sq'' (by rwa [Category.comp_id])
  rw [Homotopy.component_precomp]
  exact hh _

end SSet
