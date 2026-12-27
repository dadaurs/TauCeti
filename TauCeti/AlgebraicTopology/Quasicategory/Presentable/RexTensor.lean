/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Tensor
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation

/-!
# The tensor product of small quasicategories with `κ`-small colimits

Let `κ` be an uncountable cardinal. We show that the quasicategory `RexCardinal κ` of small
quasicategories with `κ`-small colimits and of functors preserving them is the underlying
quasicategory of a symmetric monoidal quasicategory `RexTensor κ`. A morphism of `RexTensor κ` from
`A₁, …, Aₘ` to `B` is a functor `A₁ × ⋯ × Aₘ ⟶ B` which preserves `κ`-small colimits in each
variable, and the tensor product represents such functors.

## Main definitions

* `SSet.RexTensor κ` and `SSet.RexTensor.proj κ`: the symmetric monoidal quasicategory.

## Main results

* `SSet.RexTensor.symmetricMonoidal`.
* `SSet.RexTensor.underlyingIso`: the underlying quasicategory is `RexCardinal κ`.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3 and Corollary 4.8.1.4.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet

open QCat

namespace RexTensor

variable (κ : Cardinal.{w})

/-- The index type of a small set of shapes for `κ`-small colimits. -/
def ShapeIndex : Type w := (exists_isCardinalShapeFamily.{w, w} κ).choose

/-- A small set of shapes for `κ`-small colimits. -/
noncomputable def shape : ShapeIndex κ → SSet.{w} :=
  (exists_isCardinalShapeFamily.{w, w} κ).choose_spec.choose

lemma isCardinalShapeFamily_shape : IsCardinalShapeFamily κ (shape κ) :=
  (exists_isCardinalShapeFamily.{w, w} κ).choose_spec.choose_spec

/-- The small quasicategories with `κ`-small colimits, as a class of simplicial sets. -/
@[expose]
def objects (X : SSet.{w}) : Prop := ∃ h : X.Quasicategory, IsRexObject.{w, w} κ ⟨X, h⟩

instance : IsColimitClass (shape κ) (objects κ) where
  quasicategory hX := hX.choose
  hasColimitsOfShapes {X} hX := by
    obtain ⟨_, hX⟩ := hX
    exact ((isCardinalShapeFamily_shape κ).hasColimitsOfShapes_iff X).2 hX.hasCardinalSmallColimits

instance : MultilinearOperators.IsLinearPart (shape κ) (objects κ) (IsRexObject.{w, w} κ)
    (preservesCardinalSmallColimits.{w, w} κ) where
  of_prop {X} hX := ⟨X.property, hX⟩
  exists_prop hX := hX
  functor_iff f := ((isCardinalShapeFamily_shape κ).preservesColimitsOfShapes_iff f.hom).symm

/-- The lift of a simplicial set to its own universe. -/
private def uliftIso (X : SSet.{w}) : uliftFunctor.{w, w}.obj X ≅ X where
  hom := { app _ := ↾fun x ↦ x.down }
  inv := { app _ := ↾fun x ↦ ⟨x⟩ }

variable {κ}

/-- **Tensor products.** -/
theorem hasTensors (hκ : Cardinal.aleph0 < κ) : HasTensors (shape κ) (objects κ) where
  exists_isLocalEquivalence {J} _ A hA := by
    let X : ColimitSketch (shape κ) := .pi fun j ↦ .ofSSet _ (A j)
    let i : uliftFunctor.{w, w}.obj (piObj A) ≅ X.carrier := uliftIso (piObj A)
    let X' : ColimitSketch (shape κ) := ⟨uliftFunctor.{w, w}.obj (piObj A), fun k φ ↦
      X.rel k (φ ≫ i.hom)⟩
    have hK := isCardinalShapeFamily_shape κ
    have := hK.small
    obtain ⟨B, k, hk⟩ := exists_isColimitPresentation.{w, w} (shape κ) (piObj A) X'.rel
    have := hk.quasicategory
    have := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
    refine ⟨uliftFunctor.{w, w}.obj B, ⟨inferInstance, isRexObject_uliftFunctor.{w, w} hκ B⟩,
      i.inv ≫ uliftFunctor.{w, w}.map k, ?_⟩
    refine ColimitSketch.IsLocalEquivalence.comp (X := X) (Y := X')
      (.of_iso (X := X) (Y := X') i.symm (fun k φ hφ ↦ ?_) fun k φ hφ ↦ hφ)
        (hk.isLocalEquivalence (X := X'))
    refine (congrArg (X.rel k) ?_).mpr hφ
    exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) i.inv_hom_id).trans (Category.comp_id φ))

variable (κ)

end RexTensor

/-- The category of operators of the symmetric monoidal quasicategory of small quasicategories with
`κ`-small colimits. -/
noncomputable abbrev RexTensor (κ : Cardinal.{w}) : SSet.{w + 1} :=
  SimplicialNerve (MultilinearOperators (RexTensor.shape κ) (RexTensor.objects κ))

namespace RexTensor

variable {κ : Cardinal.{w}}

variable (κ) in
/-- The projection to the nerve of the category of finite pointed sets. -/
noncomputable abbrev proj : RexTensor κ ⟶ nerve FinPointed.{w + 1} :=
  MultilinearOperators.proj (shape κ) (objects κ)

/-- **The symmetric monoidal structure.** For an uncountable cardinal `κ`, the small quasicategories
with `κ`-small colimits form a symmetric monoidal quasicategory. -/
theorem symmetricMonoidal (hκ : Cardinal.aleph0 < κ) : SymmetricMonoidal (proj κ) :=
  have := hasTensors hκ
  MultilinearOperators.symmetricMonoidal _ _ (IsRexObject.{w, w} κ)
    (preservesCardinalSmallColimits.{w, w} κ)

variable (κ) in
/-- The underlying quasicategory of `RexTensor κ` is `RexCardinal κ`. -/
noncomputable def underlyingIso :
    RexCardinal.{w, w} κ ≅ fiber (proj κ) (FinPointed.mk 1).vertex :=
  MultilinearOperators.underlyingIso (shape κ) (objects κ) (IsRexObject.{w, w} κ)
    (preservesCardinalSmallColimits.{w, w} κ)

end RexTensor

end SSet

end
