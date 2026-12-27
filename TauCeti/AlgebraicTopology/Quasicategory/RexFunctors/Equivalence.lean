/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# Functoriality of functors that preserve `κ`-small colimits

Postcomposition with a functor `g : D ⟶ D'` that preserves `κ`-small colimits is a functor
`SSet.rexFunctors.postcomp g : rexFunctors κ S D ⟶ rexFunctors κ S D'`, which preserves the same
colimits as `g`. Together with the restriction functors `SSet.rexFunctors.restrict` this makes
`rexFunctors κ S D` functorial in both variables. We show that categorical equivalences in either
variable induce categorical equivalences.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.rexFunctors_postcomp`: invariance in the target.
* `SSet.QCat.IsCategoricalEquivalence.rexFunctors_restrict`: invariance in the source.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.7.3 and Proposition 5.5.3.8.
-/

public section

universe w w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {κ : Cardinal.{w}} {κ' : Cardinal.{w'}}

namespace rexFunctors

variable {D D' S S' : SSet.{u}}

variable (S) in
/-- Postcomposition of functors that preserve `κ`-small colimits with a map that has this
property. -/
noncomputable def postcomp (g : D ⟶ D') [PreservesCardinalSmallColimits g κ] :
    (rexFunctors κ S D : SSet) ⟶ rexFunctors κ S D' :=
  fullEnhancedSubcategory.map ((ihom S).map g) fun x _ ↦ by
    rw [ihomObj₀Equiv_ihom_map_app]
    infer_instance

@[reassoc (attr := simp)]
lemma postcomp_ι (g : D ⟶ D') [PreservesCardinalSmallColimits g κ] :
    postcomp S g ≫ (rexFunctors κ S D').ι = (rexFunctors κ S D).ι ≫ (ihom S).map g :=
  fullEnhancedSubcategory.map_ι _ _

/-- Postcomposition with a map `g` that preserves `κ`-small and `κ'`-small colimits preserves
`κ'`-small colimits. -/
instance preservesCardinalSmallColimits_postcomp [D.Quasicategory] [D'.Quasicategory]
    [D.HasCardinalSmallColimits κ'] [D'.HasCardinalSmallColimits κ'] (g : D ⟶ D')
    [PreservesCardinalSmallColimits g κ] [PreservesCardinalSmallColimits g κ'] :
    PreservesCardinalSmallColimits (postcomp (κ := κ) S g) κ' :=
  (preservesCardinalSmallColimits_iff _).2 fun s ↦ by
    rw [postcomp_ι_assoc, ihom_map_evalAt, ← Category.assoc]
    infer_instance

end rexFunctors

namespace QCat

/-- Isomorphic functors of quasicategories preserve the same `κ`-small colimits. -/
lemma preservesCardinalSmallColimits_iff_of_iso {X Y : QCat.{u}} {F G : X ⟶ Y} (e : F ≅ G) :
    PreservesCardinalSmallColimits F.hom κ ↔ PreservesCardinalSmallColimits G.hom κ := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  simpa only [Equiv.apply_symm_apply] using
    preservesCardinalSmallColimits_iff_of_isEquivalence (κ := κ) α hα

namespace IsCategoricalEquivalence

/-- Let `f : X ⟶ Y` be a categorical equivalence, and let `P` and `Q` be corresponding properties of
the vertices of `X` and `Y`, where `Q` is replete. Then the restriction `f'` of `f` to the full
subcategories on `P` and `Q` is a categorical equivalence. -/
lemma of_comp_fullEnhancedSubcategory_ι_eq {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk f)) {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    {f' : (X.fullEnhancedSubcategory P : SSet) ⟶ Y.fullEnhancedSubcategory Q}
    (hf' : f' ≫ (Y.fullEnhancedSubcategory Q).ι = (X.fullEnhancedSubcategory P).ι ≫ f)
    (hPQ : ∀ x, P x ↔ Q (f.app _ x))
    (hQ : ∀ ⦃y₀ y₁ : Y _⦋0⦌⦄ (e : Edge y₀ y₁), e.IsEquivalence → Q y₀ → Q y₁) :
    IsCategoricalEquivalence
      (X := ⟨X.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨Y.fullEnhancedSubcategory Q, inferInstance⟩)
      (ObjectProperty.homMk f') := by
  obtain rfl : P = fun x ↦ Q (f.app _ x) := funext fun x ↦ propext (hPQ x)
  obtain rfl : f' = fullEnhancedSubcategory.map f fun _ h ↦ h := by
    rw [← cancel_mono (Subcomplex.ι _), hf', fullEnhancedSubcategory.map_ι]
  exact hf.fullEnhancedSubcategory_map Q hQ

variable {X Y : QCat.{u}} {g : X ⟶ Y}

/-- A functor preserves `κ`-small colimits when its composite with a categorical equivalence
does. -/
lemma preservesCardinalSmallColimits_comp_right_iff (hg : IsCategoricalEquivalence g)
    {A : SSet.{u}} {f : A ⟶ X.obj} :
    PreservesCardinalSmallColimits (f ≫ g.hom) κ ↔ PreservesCardinalSmallColimits f κ := by
  have h₀ : PreservesCardinalSmallColimits g.hom κ := hg.preservesCardinalSmallColimits
  refine ⟨fun h₁ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  have h₂ : PreservesCardinalSmallColimits e.inv.hom κ :=
    IsCategoricalEquivalence.preservesCardinalSmallColimits
      ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)
  -- The unit of the equivalence, restricted along `f`.
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e.unit
  have h₃ := preservesCardinalSmallColimits_iff_of_isEquivalence (κ := κ)
    (α.map ((pre f).app X.obj)) (hα.map _)
  rw [pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h₃
  have h₄ : PreservesCardinalSmallColimits (f ≫ e.hom.hom ≫ e.inv.hom) κ := by
    rw [← Category.assoc]
    infer_instance
  exact h₃.2 h₄

/-- A functor preserves `κ`-small colimits when its restriction along a categorical equivalence
does. -/
lemma preservesCardinalSmallColimits_comp_left_iff (hg : IsCategoricalEquivalence g)
    {Z : QCat.{u}} {h : Y ⟶ Z} :
    PreservesCardinalSmallColimits (g.hom ≫ h.hom) κ ↔
      PreservesCardinalSmallColimits h.hom κ := by
  have h₀ : PreservesCardinalSmallColimits g.hom κ := hg.preservesCardinalSmallColimits
  refine ⟨fun h₁ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  have h₂ : PreservesCardinalSmallColimits e.inv.hom κ :=
    IsCategoricalEquivalence.preservesCardinalSmallColimits
      ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)
  refine (preservesCardinalSmallColimits_iff_of_iso ((Bicategory.associator e.inv e.hom h).symm ≪≫
    Bicategory.whiskerRightIso e.counit h ≪≫ Bicategory.leftUnitor h)).1 ?_
  exact PreservesCardinalSmallColimits.comp e.inv.hom (e.hom.hom ≫ h.hom)

/-- **Invariance in the target.** Postcomposition with a categorical equivalence is a categorical
equivalence on functors that preserve `κ`-small colimits. -/
theorem rexFunctors_postcomp (hg : IsCategoricalEquivalence g) (S : SSet.{u})
    [PreservesCardinalSmallColimits g.hom κ] :
    IsCategoricalEquivalence (X := ⟨rexFunctors κ S X.obj, inferInstance⟩)
      (Y := ⟨rexFunctors κ S Y.obj, inferInstance⟩)
      (ObjectProperty.homMk (rexFunctors.postcomp S g.hom)) := by
  refine (hg.ihom_map S).of_comp_fullEnhancedSubcategory_ι_eq (rexFunctors.postcomp_ι _)
    (fun x ↦ ?_) fun _ _ e he ↦
    (preservesCardinalSmallColimits_iff_of_isEquivalence e he).1
  rw [ihomObj₀Equiv_ihom_map_app]
  exact hg.preservesCardinalSmallColimits_comp_right_iff.symm

/-- **Invariance in the source.** Restriction along a categorical equivalence is a categorical
equivalence on functors that preserve `κ`-small colimits. -/
theorem rexFunctors_restrict (hg : IsCategoricalEquivalence g) (D : SSet.{u}) [D.Quasicategory]
    [PreservesCardinalSmallColimits g.hom κ] :
    IsCategoricalEquivalence (X := ⟨rexFunctors κ Y.obj D, inferInstance⟩)
      (Y := ⟨rexFunctors κ X.obj D, inferInstance⟩)
      (ObjectProperty.homMk (rexFunctors.restrict D g.hom)) := by
  refine (hg.pre_app D).of_comp_fullEnhancedSubcategory_ι_eq (rexFunctors.restrict_ι _)
    (fun x ↦ ?_) fun _ _ e he ↦
    (preservesCardinalSmallColimits_iff_of_isEquivalence e he).1
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv Y.obj D).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (hg.preservesCardinalSmallColimits_comp_left_iff
    (h := (ObjectProperty.homMk f : Y ⟶ ⟨D, inferInstance⟩))).symm

end IsCategoricalEquivalence

end QCat

end SSet
