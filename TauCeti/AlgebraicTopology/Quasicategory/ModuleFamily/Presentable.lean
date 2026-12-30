/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeTensor
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Presentable
import TauCeti.CategoryTheory.Category.Pointed.Countable
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness

/-!
# Presentability of quasicategories of modules

Let `κ` be an uncountable regular cardinal and `C` a symmetric monoidal quasicategory which is
`κ`-accessible, has small colimits and whose tensor product preserves small colimits in each
variable. Let `A` be an algebra in `C`. We prove that the quasicategory of modules over `A` has
small colimits and is `κ`-accessible, and that its `κ`-compact objects are generated under
`κ`-small colimits by the free modules `A ⊗ c` on the `κ`-compact objects `c` of `C`.

## Main results

* `SSet.PreservesTensorColimits.hasFiberwiseRealizations_of_small`: realizations are small colimits.
* `SSet.moduleFamily.isCardinalAccessible_fiberModules`: presentability of the modules over a fixed
  algebra.

## References

* J. Lurie, *Higher Algebra*, Corollaries 4.2.3.5 and 4.2.3.7.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v

open CategoryTheory Limits Simplicial MonoidalCategory TauCeti MarkedFinPointed SSet.QCat Opposite

namespace SSet

variable {X : SSet.{max w v}} {q : X ⟶ nerve FinPointed.{max w v}}

/-- Realizations are small colimits. -/
lemma HasColimitsOfSize.hasColimitsOfShapes_simplicialShape {Y : SSet.{max w v}}
    [HasColimitsOfSize.{w, v} Y] :
    HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{max w v}) Y := fun _ f ↦ by
  let i : smallShape.{w, v} (SSet.uliftFunctor.{w}.obj (nerve SimplexCategoryᵒᵖ)) ≅
      simplicialShape.{max w v} := SSet.uliftFunctorCompIso.{0, w, v}.app _
  obtain ⟨φ, hφ, hφ'⟩ := hasColimitsOfShapes_smallShape_iff.{w, v}.2
    ‹HasColimitsOfSize.{w, v} Y› _ (i.hom ≫ f)
  refine ⟨join.map i.inv (𝟙 _) ≫ φ, ?_, (isColimitCocone_map_comp_iff i.inv φ).2 hφ'⟩
  rw [join.inl_map_assoc, hφ, i.inv_hom_id_assoc]

/-- Tensor products which preserve small colimits preserve realizations. -/
lemma PreservesTensorColimits.simplicialShape_of_small [SymmetricMonoidal q]
    (h : PreservesTensorColimits smallShape.{w, v} q) :
    PreservesTensorColimits (fun _ : PUnit.{1} ↦ simplicialShape.{max w v}) q := fun a ↦ by
  let i : smallShape.{w, v} (SSet.uliftFunctor.{w}.obj (nerve SimplexCategoryᵒᵖ)) ≅
      simplicialShape.{max w v} := SSet.uliftFunctorCompIso.{0, w, v}.app _
  obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := h a
  exact ⟨s, t, h₀, h₁, h₂, fun _ φ hφ ↦ (isColimitCocone_map_comp_iff i.hom _).1
    (ht _ _ ((isColimitCocone_map_comp_iff i.hom φ).2 hφ))⟩

/-- If the tensor product preserves small colimits in each variable, then there are fibrewise
realizations. -/
theorem PreservesTensorColimits.hasFiberwiseRealizations_of_small [SymmetricMonoidal q]
    (h : PreservesTensorColimits smallShape.{w, v} q)
    [HasColimitsOfSize.{w, v} (fiber q (FinPointed.mk 1).vertex : SSet)] :
    HasFiberwiseRealizations q :=
  h.simplicialShape_of_small.hasFiberwiseRealizations
    HasColimitsOfSize.hasColimitsOfShapes_simplicialShape.{w, v}

end SSet

namespace SSet.moduleFamily

section

variable {X : SSet.{max w v}} (q : X ⟶ nerve FinPointed.{max w v})

/-- The modules over a fixed algebra in a locally small symmetric monoidal quasicategory form a
locally small quasicategory. -/
theorem isLocallySmall_fiberModules [SymmetricMonoidal q]
    [IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet)]
    (A : (moduleFamily q (nullShape ⋙ linear.{max w v})) _⦋0⦌) :
    IsLocallySmall.{w} (fiber (toAlgebra q) A : SSet.{max w v}) := by
  have := SymmetricMonoidal.isLocallySmall.{w, v} q
  have := nerve.small_sigma_of_locallySmall.{w} MarkedFinPointed.{max w v}
  have := nerve.small_sigma_of_locallySmall.{w} FinPointed.{max w v}
  exact markedFamily.isLocallySmall_fiber_of_comp.{w, v} (toAlgebra q) 
    ((markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))) A

end

variable {X : SSet.{max (w + 1) v}} {q : X ⟶ nerve FinPointed.{max (w + 1) v}}
  {A : (moduleFamily q (nullShape ⋙ linear.{max (w + 1) v})) _⦋0⦌}
  (hA : (π q (nullShape ⋙ linear.{max (w + 1) v})).app _ A = (FinPointed.mk 1).vertex)
  {κ : Cardinal.{w}} (c : UnitalCleavage q)

/-- **Presentability of the modules over a fixed algebra.** Let `κ` be an uncountable regular
cardinal and `q` a symmetric monoidal quasicategory whose underlying quasicategory is
`κ`-accessible with small colimits, preserved by the tensor product in each variable. Then the
quasicategory of modules over an algebra `A` is `κ`-accessible and has small colimits, which the
underlying object preserves. There is a left adjoint `F` of the underlying object which preserves
`κ`-compact objects, and a property of the objects `F c`, for `c` a `κ`-compact object, which is
closed under `κ`-small colimits holds for all `κ`-compact objects. -/
theorem isCardinalAccessible_fiberModules [SymmetricMonoidal q] (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) (hK : PreservesTensorColimits smallShape.{w, max (w + 1) v} q)
    [HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet)]
    [IsCardinalAccessible (fiber q (FinPointed.mk 1).vertex : SSet) κ] :
    HasColimitsOfSize.{w, max (w + 1) v} (fiber (toAlgebra q) A : SSet) ∧
    PreservesColimitsOfSize.{w, max (w + 1) v} (underlying q A (moduleShape_modVertex_eq hA)) ∧
    IsCardinalAccessible (fiber (toAlgebra q) A : SSet) κ ∧
    ∃ F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat) ⟶ fiberModules q A,
      Nonempty (Bicategory.Adjunction F
        (ObjectProperty.homMk (underlying q A (moduleShape_modVertex_eq hA)))) ∧
      EquivalentFunctors (evalFiber q A (moduleShape_modVertex_eq hA) ≫ F.hom) (freeFiber A c) ∧
      (∀ c, IsCardinalCompact c κ → IsCardinalCompact (F.hom.app _ c) κ) ∧
      ∀ Q : (fiber (toAlgebra q) A : SSet) _⦋0⦌ → Prop,
        (∀ c, IsCardinalCompact c κ → Q (F.hom.app _ c)) →
        (∀ x y, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → Q y → Q x) →
        (∀ ⦃K : SSet.{max (w + 1) v}⦄, HasCardinalLT K.N κ →
          ∀ (p : K ⟶ (fiber (toAlgebra q) A : SSet)) (c : (coslice p) _⦋0⦌),
            (∀ k, Q (p.app _ k)) → coslice.IsColimit p c → Q ((coslice.π p).app _ c)) →
        ∀ x, IsCardinalCompact x κ → Q x := by
  have : IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsCardinalAccessible.isLocallySmall κ
  have : IsLocallySmall.{w} (fiberModules q A).obj :=
    isLocallySmall_fiberModules.{w, max (w + 1) v} q A
  obtain ⟨F, ⟨adj⟩, hF⟩ := exists_adjunction_underlying A (moduleShape_modVertex_eq hA) c
  let G : fiberModules q A ⟶ ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ :=
    ObjectProperty.homMk (underlying q A (moduleShape_modVertex_eq hA))
  have hT : PreservesColimitsOfSize.{w, max (w + 1) v}
      (F.hom ≫ G.hom) :=
    (preservesColimitsOfShapes_smallShape_iff _).1
      (preservesColimitsOfShapes_underlying hA hK c hF)
  have hU : IsBarrBeck G.hom := isBarrBeck_underlying A (moduleShape_modVertex_eq hA)
    hK.hasFiberwiseRealizations_of_small.{w, max (w + 1) v}
  obtain ⟨h₁, h₂, h₃⟩ := adj.isCardinalAccessible_of_isBarrBeck hκ hκ' hU
  exact ⟨adj.hasColimitsOfSize_of_isBarrBeck hU, adj.preservesColimitsOfSize_of_isBarrBeck hU, h₁,
    F, ⟨adj⟩, hF, h₂, h₃⟩

end SSet.moduleFamily
