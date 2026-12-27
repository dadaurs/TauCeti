/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
public import TauCeti.Condensed.Light.Hypercover
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.Stable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumSheaves

/-!
# Hypersheaves on light profinite sets with values in a quasicategory

Let `C` be a quasicategory. A *light condensed object* of `C`, or hypersheaf on light profinite sets
with values in `C`, is a map `F` from the nerve of the opposite of the category of light profinite
sets to `C` such that

* `F` sends finite disjoint unions to products: `F(∐ i, S i)` is the product of the `F(S i)` for
  every finite family of light profinite sets;
* `F` satisfies descent for hypercovers: `F(S)` is the limit of the cosimplicial object
  `n ↦ F(X n)` for every hypercover `X ⟶ S` by light profinite sets.

Hypercovers are defined in `TauCeti.Condensed.Light.Hypercover`. They include the Čech nerves of
surjections, so a light condensed object satisfies descent for surjections
(`LightProfinite.condensedObjects.isLimit_cechNerve`).

The light condensed objects form a full subcategory `Cond(C)` of the quasicategory of functors. It
has the limits that `C` has, and it is stable if `C` is stable. For the quasicategory of spaces one
obtains light condensed anima, and for that of spectra light condensed spectra.

## Main definitions

* `LightProfinite.coverCones`: the cones in the nerve of the opposite category of light profinite
  sets that are given by finite disjoint unions and by hypercovers.
* `LightProfinite.condensedObjects C`: the quasicategory `Cond(C)` of light condensed objects.

## Main results

* `LightProfinite.condensedObjects.mem_iff`: the description of the objects of `Cond(C)`.
* `LightProfinite.condensedObjects.isLimit_cechNerve`: descent for surjections.
* `LightProfinite.condensedObjects.exists_isLimit`: `Cond(C)` has the limits that `C` has.
* `LightProfinite.condensedObjects.isStable`: `Cond(C)` is stable if `C` is stable.
* `LightProfinite.condensedObjects.exists_iso_spectrumObjects`: `Sp(Cond(C)) ≅ Cond(Sp(C))`.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Topos Theory*, Section 6.5.3.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory MonoidalClosed

namespace LightProfinite

/-- The cone over the cosimplicial object of the opposite category that underlies an augmented
simplicial light profinite set, with cone point the augmentation object. -/
@[expose, simps]
def augmentationCone (X : SimplicialObject.Augmented LightProfinite.{u}) :
    Cone (X.left.rightOp : SimplexCategory ⥤ LightProfinite.{u}ᵒᵖ) where
  pt := op X.right
  π := X.rightOp.hom

/-- A small category with its objects and morphisms lifted to the universes of the category of
light profinite sets. -/
abbrev Shape (J : Type) [SmallCategory J] : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} J)

/-- The projection from the universe lift of a small category to this category. -/
abbrev shapeDown (J : Type) [SmallCategory J] : Shape.{u} J ⥤ J :=
  (ULiftHomULiftCategory.equiv.{u, u + 1} J).inverse

instance (J : Type) [SmallCategory J] : Small.{0} (Σ n : ℕ, (nerve (Shape.{u} J)) _⦋n⦌) := by
  have (n : ℕ) : Small.{0} ((nerve (Shape.{u} J)) _⦋n⦌) :=
    small_of_injective (β := ComposableArrows J n) (f := fun s ↦ s ⋙ shapeDown J)
      fun s t h ↦ congrArg (· ⋙ (ULiftHomULiftCategory.equiv.{u, u + 1} J).functor) h
  infer_instance

/-- The cones given by finite disjoint unions of light profinite sets: regarded as a cone in the
opposite category, a finite disjoint union is a product. -/
inductive IsCoproductCone : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ),
    (slice q) _⦋0⦌ → Prop where
  | mk {I : Type} [Finite I] {S : I → LightProfinite.{u}} (c : Cofan S) (hc : IsColimit c) :
      IsCoproductCone _ (nerve.coneVertex ((Cofan.op c).whisker (shapeDown.{u} (Discrete I))))

/-- The cones given by hypercovers. -/
inductive IsHypercoverCone : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ),
    (slice q) _⦋0⦌ → Prop where
  | mk (X : SimplicialObject.Augmented LightProfinite.{u}) (hX : IsHypercover X) :
      IsHypercoverCone _
        (nerve.coneVertex ((augmentationCone X).whisker (shapeDown.{u} SimplexCategory)))

/-- The class of the cones in the nerve of the opposite of the category of light profinite sets that
are given by finite disjoint unions or by hypercovers. -/
@[expose] def coverCones : ConeClass (nerve LightProfinite.{u}ᵒᵖ) :=
  fun _ q ↦ {c | IsCoproductCone q c ∨ IsHypercoverCone q c}

/-- The quasicategory `Cond(C)` of light condensed objects of `C`, that is, of hypersheaves on light
profinite sets with values in `C`. -/
@[expose] noncomputable def condensedObjects (C : SSet.{u + 1}) :
    ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C).Subcomplex :=
  conePreserving coverCones C

namespace condensedObjects

variable {C J : SSet.{u + 1}}

/-- A functor from the opposite of the category of light profinite sets to `C` is a light condensed
object if and only if it sends finite disjoint unions to products and satisfies descent for
hypercovers. -/
theorem mem_iff (F : ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C) _⦋0⦌) :
    F ∈ (condensedObjects C).obj _ ↔
      (∀ ⦃I : Type⦄ [Finite I] ⦃S : I → LightProfinite.{u}⦄ (c : Cofan S), IsColimit c →
        slice.IsLimit _ ((slice.map (𝟙 _) (ihomObj₀Equiv _ C F) (Category.id_comp _)).app _
          (nerve.coneVertex ((Cofan.op c).whisker (shapeDown.{u} (Discrete I)))))) ∧
      ∀ X : SimplicialObject.Augmented LightProfinite.{u}, IsHypercover X →
        slice.IsLimit _ ((slice.map (𝟙 _) (ihomObj₀Equiv _ C F) (Category.id_comp _)).app _
          (nerve.coneVertex ((augmentationCone X).whisker (shapeDown.{u} SimplexCategory)))) := by
  rw [condensedObjects, conePreserving.mem_iff, preservesCones_iff]
  refine ⟨fun h ↦ ⟨fun I _ S c hc ↦ h _ _ (.inl (.mk c hc)), fun X hX ↦ h _ _ (.inr (.mk X hX))⟩,
    fun ⟨h₁, h₂⟩ J q c hc ↦ ?_⟩
  obtain ⟨c, hc⟩ | ⟨X, hX⟩ := hc
  · exact h₁ c hc
  · exact h₂ X hX

/-- **Descent for surjections**: for a surjection `T ⟶ S` of light profinite sets with Čech nerve
`n ↦ T ×[S] ⋯ ×[S] T`, a light condensed object `F` sends `S` to the limit of the cosimplicial
object `n ↦ F(T ×[S] ⋯ ×[S] T)`. -/
theorem isLimit_cechNerve {F : ((ihom (nerve LightProfinite.{u}ᵒᵖ)).obj C) _⦋0⦌}
    (hF : F ∈ (condensedObjects C).obj _) (f : Arrow LightProfinite.{u})
    (hf : Function.Surjective f.hom) :
    slice.IsLimit _ ((slice.map (𝟙 _) (ihomObj₀Equiv _ C F) (Category.id_comp _)).app _
      (nerve.coneVertex
        ((augmentationCone f.augmentedCechNerve).whisker (shapeDown.{u} SimplexCategory)))) :=
  ((mem_iff F).1 hF).2 _ (isHypercover_augmentedCechNerve f hf)

instance [Quasicategory C] : Quasicategory (condensedObjects C : SSet) :=
  inferInstanceAs (Quasicategory (conePreserving _ C : SSet))

/-- `Cond(C)` has the limits that `C` has. -/
theorem exists_isLimit [Quasicategory C] (hC : ∀ q : J ⟶ C, ∃ c, slice.IsLimit q c)
    (q : J ⟶ (condensedObjects C : SSet)) : ∃ c, slice.IsLimit q c :=
  conePreserving.exists_isLimit hC q

/-- **Light condensed objects of a stable quasicategory form a stable quasicategory.** -/
instance isStable [Quasicategory C] [C.IsStable] : (condensedObjects C : SSet).IsStable :=
  conePreserving.isStable

/-- **Light condensed objects of spectrum objects.** Let `C` be a quasicategory with a zero object
and limits of small diagrams. Then the spectrum objects of the quasicategory of light condensed
objects of `C` are the light condensed objects of `Sp(C)`: there is an isomorphism
`Sp(Cond(C)) ≅ Cond(Sp(C))` over the quasicategory of functors to diagrams on the staircase. -/
theorem exists_iso_spectrumObjects [Quasicategory C] [HasLimitsOfSize.{0, u + 1} C]
    (h₀ : C.HasZeroVertex) :
    ∃ e : (spectrumObjects (condensedObjects C : SSet) : SSet) ≅
        (condensedObjects (spectrumObjects C : SSet) : SSet),
      e.hom ≫ (condensedObjects _).ι ≫ (ihom _).map (spectrumObjects C).ι =
        (spectrumObjects _).ι ≫ (ihom _).map (condensedObjects C).ι ≫
          (ihomCompIhomIso _ staircase).hom.app C :=
  spectrumObjects.exists_iso_conePreserving h₀
    (fun q ↦ HasLimitsOfSize.exists_isLimit_of_small.{0, u + 1} q) fun J q h p ↦ by
      obtain ⟨_, ⟨c, hc⟩ | ⟨X, hX⟩⟩ := h
      · exact HasLimitsOfSize.exists_isLimit_of_small.{0, u + 1} p
      · exact HasLimitsOfSize.exists_isLimit_of_small.{0, u + 1} p

end condensedObjects

end LightProfinite
