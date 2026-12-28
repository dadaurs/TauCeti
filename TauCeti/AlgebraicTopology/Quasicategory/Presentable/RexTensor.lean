/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Tensor
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Existence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# The tensor product of essentially small quasicategories with `κ`-small colimits

Let `κ` be an uncountable cardinal. We show that the quasicategory `RexCardinal κ` of essentially
small quasicategories with `κ`-small colimits and of functors preserving them is the underlying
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

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet

open QCat

namespace RexTensor

variable (κ : Cardinal.{w})

/-- The index type of a small set of shapes for `κ`-small colimits. -/
def ShapeIndex : Type w := (exists_isCardinalShapeFamily.{w, u} κ).choose

/-- A small set of shapes for `κ`-small colimits. -/
noncomputable def shape : ShapeIndex.{w, u} κ → SSet.{max w u} :=
  (exists_isCardinalShapeFamily.{w, u} κ).choose_spec.choose

lemma isCardinalShapeFamily_shape : IsCardinalShapeFamily κ (shape.{w, u} κ) :=
  (exists_isCardinalShapeFamily.{w, u} κ).choose_spec.choose_spec

/-- The essentially small quasicategories with `κ`-small colimits, as a class of simplicial sets. -/
@[expose]
def objects (X : SSet.{max w u}) : Prop := ∃ h : X.Quasicategory, IsRexObject.{w} κ ⟨X, h⟩

instance : IsColimitClass (shape.{w, u} κ) (objects.{w, u} κ) where
  quasicategory hX := hX.choose
  hasColimitsOfShapes {X} hX := by
    obtain ⟨_, hX⟩ := hX
    exact ((isCardinalShapeFamily_shape.{w, u} κ).hasColimitsOfShapes_iff X).2
      hX.hasCardinalSmallColimits

instance : MultilinearOperators.IsLinearPart (shape.{w, u} κ) (objects.{w, u} κ)
    (IsRexObject.{w, max w u} κ) (preservesCardinalSmallColimits.{w, max w u} κ) where
  of_prop {X} hX := ⟨X.property, hX⟩
  exists_prop hX := hX
  functor_iff hX _ f :=
    have := hX.hasCardinalSmallColimits
    ((isCardinalShapeFamily_shape.{w, u} κ).preservesColimitsOfShapes_iff f.hom).symm

/-- The lift of a simplicial set to its own universe. -/
private def uliftIso (X : SSet.{max w u}) : uliftFunctor.{u, max w u}.obj X ≅ X where
  hom := { app _ := ↾fun x ↦ x.down }
  inv := { app _ := ↾fun x ↦ ⟨x⟩ }

/-- Universe lifts commute with products. -/
@[expose]
def uliftPiIso {J : Type} (L : J → SSet.{w}) :
    uliftFunctor.{u, w}.obj (piObj L) ≅ piObj fun j ↦ uliftFunctor.{u, w}.obj (L j) where
  hom := { app _ := ↾fun x j ↦ ⟨x.down j⟩ }
  inv := { app _ := ↾fun x ↦ ⟨fun j ↦ (x j).down⟩ }

variable {κ}

/-- **Tensor products.** The quasicategory that represents functors of several variables preserving
`κ`-small colimits is essentially small, since it does not change if the factors are replaced by
small models. -/
theorem hasTensors (hκ : Cardinal.aleph0 < κ) :
    HasTensors (shape.{w, u} κ) (objects.{w, u} κ) where
  exists_isLocalEquivalence {J} _ A hA := by
    choose hA' hA using hA
    have hK := isCardinalShapeFamily_shape.{w, u} κ
    have := hK.small
    obtain ⟨T, k, hT, hT', hk⟩ := ColimitSketch.exists_isLocalEquivalence_pi.{max w u, u}
      (shape.{w, u} κ) A (uliftIso (piObj A))
    choose L hL f hf _ using fun j ↦ (hA j).exists_small_model
    obtain ⟨T', k', hT₁, hT₁', hk'⟩ := ColimitSketch.exists_isLocalEquivalence_pi.{w, u}
      (shape.{w, u} κ) (fun j ↦ uliftFunctor.{u, w}.obj (L j)) (uliftPiIso L)
    have := (hK.hasColimitsOfShapes_iff _).1 hT₁'
    choose e _ using fun j ↦ (isCategoricalEquivalence_iff_exists_equivalence _).mp (hf j)
    obtain ⟨g, hg, -⟩ := ColimitSketch.exists_isCategoricalEquivalence_of_pi
      (f := fun j ↦ (e j).inv) (fun j ↦ (isCategoricalEquivalence_iff_exists_equivalence _).2
        ⟨(e j).symm, rfl⟩) (T := ⟨_, hT⟩) (T' := ⟨_, hT₁⟩) hT' hT₁' hk hk'
    exact ⟨_, ⟨hT, .of_isCategoricalEquivalence hg (isRexObject_uliftFunctor.{w, u} hκ T')⟩, k, hk⟩

variable (κ)

end RexTensor

/-- The category of operators of the symmetric monoidal quasicategory of essentially small
quasicategories with `κ`-small colimits. -/
noncomputable abbrev RexTensor (κ : Cardinal.{w}) : SSet.{max w u + 1} :=
  SimplicialNerve (MultilinearOperators (RexTensor.shape.{w, u} κ) (RexTensor.objects.{w, u} κ))

namespace RexTensor

variable {κ : Cardinal.{w}}

variable (κ) in
/-- The projection to the nerve of the category of finite pointed sets. -/
noncomputable abbrev proj : RexTensor.{w, u} κ ⟶ nerve FinPointed.{max w u + 1} :=
  MultilinearOperators.proj (shape.{w, u} κ) (objects.{w, u} κ)

/-- **The symmetric monoidal structure.** For an uncountable cardinal `κ`, the essentially
small quasicategories with `κ`-small colimits form a symmetric monoidal quasicategory. -/
theorem symmetricMonoidal (hκ : Cardinal.aleph0 < κ) : SymmetricMonoidal (proj.{w, u} κ) :=
  have := hasTensors.{w, u} hκ
  MultilinearOperators.symmetricMonoidal _ _ (IsRexObject.{w, max w u} κ)
    (preservesCardinalSmallColimits.{w, max w u} κ)

variable (κ) in
/-- The underlying quasicategory of `RexTensor κ` is `RexCardinal κ`. -/
@[expose]
noncomputable def underlyingIso :
    RexCardinal.{w, max w u} κ ≅ fiber (proj.{w, u} κ) (FinPointed.mk 1).vertex :=
  MultilinearOperators.underlyingIso (shape.{w, u} κ) (objects.{w, u} κ)
    (IsRexObject.{w, max w u} κ) (preservesCardinalSmallColimits.{w, max w u} κ)

end RexTensor

end SSet

end
